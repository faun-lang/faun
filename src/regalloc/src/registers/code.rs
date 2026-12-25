use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint<R> {
    Any,
    Fixed(R),
    /// The first operand, which the result is written over.
    Tied,
    /// The second operand of a commutative instruction whose first is tied
    /// to its result. The allocator ties this one instead where it is read
    /// for the last time and the first is read again, so the result is
    /// written over the operand that dies rather than over a copy of the
    /// one that lives on. Otherwise it is [`Constraint::Any`].
    Commutes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperandSpec<R> {
    pub constraint: Constraint<R>,
    /// This set is independent of fixed and tied location constraints.
    pub allowed: RegSet,
}

/// `specs` lists the result first, if there is one, and then each operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst {
    pub operands: Range,
    pub result: Option<VReg>,
    pub specs: Range,
    pub scratch: RegSet,
    /// Registers overwritten by the instruction, including caller-saved registers for calls.
    pub clobbers: RegSet,
    /// The function it calls, whose own allocation says which of `clobbers`
    /// it writes.
    pub calls: Option<FunctionId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Terminator<R: 'static> {
    Jump {
        target: BlockId,
        args: Range,
    },
    Branch {
        condition: VReg,
        allowed: RegSet,
        then_target: BlockId,
        then_args: Range,
        else_target: BlockId,
        else_args: Range,
    },
    /// `registers` names one register for each of `values`, at the same
    /// position. A function the block `becomes` is entered in place of
    /// returning, with `values` as its arguments, once the frame is closed.
    Return {
        values: Range,
        registers: &'static [R],
        becomes: Option<FunctionId>,
    },
    Halt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block<R: 'static> {
    pub owner: FunctionId,
    pub params: Range,
    pub instructions: Range,
    pub terminator: Terminator<R>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Function {
    pub source: FunctionId,
    pub entry: BlockId,
}

#[derive(Clone, Debug)]
pub struct Code<R: 'static> {
    pub values: usize,
    pub operands: Vec<VReg>,
    pub instructions: Pool<InstId, Inst>,
    pub specs: Vec<OperandSpec<R>>,
    /// Each block's instructions, in order.
    pub order: Vec<InstId>,
    pub block_params: Vec<VReg>,
    pub block_param_specs: Vec<OperandSpec<R>>,
    pub blocks: Pool<BlockId, Block<R>>,
    pub functions: Vec<Function>,
    pub registers: Vec<R>,
    /// It must lie outside `registers`. The target's lowering must transfer a
    /// complete scalar bit pattern between any allocatable register, this
    /// scratch register, and a frame slot.
    pub copy_scratch: Option<R>,
    /// Blocks to allocate later, including direct calls even on targets
    /// where calls overwrite at most half the registers.
    pub deferred: Vec<bool>,
    /// This list is indexed by block and read at loop heads. A block past
    /// its end heads a loop expected to run few rounds.
    pub rounds: Vec<Rounds>,
}

/// How many rounds a loop is expected to run each time it is entered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounds {
    Few,
    Many,
}

impl<R: Register> Code<R> {
    /// Returns where a cycle among `copies` is broken.
    #[must_use]
    pub fn temporary(&self, copies: &[Move<R>]) -> Place<R> {
        parallel_copy::temporary(copies, self.copy_scratch)
    }

    /// The positions count the result first.
    #[must_use]
    pub fn spec(&self, inst: &Inst, at: usize) -> Option<OperandSpec<R>> {
        self.specs[inst.specs.range()].get(at).copied()
    }
}

#[must_use]
pub const fn successors<R: Copy>(terminator: Terminator<R>) -> [Option<BlockId>; 2] {
    match terminator {
        Terminator::Jump { target, .. } => [Some(target), None],
        Terminator::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        Terminator::Return { .. } | Terminator::Halt => [None, None],
    }
}

pub(super) fn edges<R: Copy>(terminator: Terminator<R>) -> impl Iterator<Item = (BlockId, Range)> {
    match terminator {
        Terminator::Jump { target, args } => [Some((target, args)), None],
        Terminator::Branch {
            then_target,
            then_args,
            else_target,
            else_args,
            ..
        } => [
            Some((then_target, then_args)),
            Some((else_target, else_args)),
        ],
        Terminator::Return { .. } | Terminator::Halt => [None, None],
    }
    .into_iter()
    .flatten()
}

pub(super) fn visit_terminator_values<R: Register>(
    code: &Code<R>,
    terminator: Terminator<R>,
    mut visit: impl FnMut(VReg),
) {
    match terminator {
        Terminator::Jump { args, .. } => {
            for &value in &code.operands[args.range()] {
                visit(value);
            }
        }
        Terminator::Branch {
            condition,
            then_args,
            else_args,
            ..
        } => {
            visit(condition);
            for &value in code.operands[then_args.range()]
                .iter()
                .chain(&code.operands[else_args.range()])
            {
                visit(value);
            }
        }
        Terminator::Return { values, .. } => {
            for &value in &code.operands[values.range()] {
                visit(value);
            }
        }
        Terminator::Halt => {}
    }
}

pub(super) fn function_count<R>(code: &Code<R>) -> usize {
    code.functions
        .iter()
        .map(|function| function.source.index())
        .max()
        .map_or(0, |last| last + 1)
}

#[expect(
    clippy::too_many_lines,
    reason = "validate register sets, fixed locations and ties together"
)]
pub(super) fn verify_register_sets<R: Register>(code: &Code<R>) -> Result<(), String> {
    let mut file = RegSet::EMPTY;
    for &reg in &code.registers {
        if reg.number() >= 64 || file.contains(reg) {
            return Err("register file has duplicate or out-of-range numbers".to_owned());
        }
        file.insert(reg);
    }
    if let Some(reg) = code.copy_scratch
        && (reg.number() >= 64 || file.contains(reg))
    {
        return Err("copy scratch must be outside the allocatable register file".to_owned());
    }
    let check = |spec: OperandSpec<R>| -> Result<(), String> {
        if !spec.allowed.intersects(file) {
            return Err("operand has no allowed allocatable register".to_owned());
        }
        if let Constraint::Fixed(reg) = spec.constraint
            && (reg.number() >= 64 || !file.contains(reg) || !spec.allowed.contains(reg))
        {
            return Err("fixed register is outside its allowed register set".to_owned());
        }
        Ok(())
    };
    for &spec in code.specs.iter().chain(&code.block_param_specs) {
        check(spec)?;
    }
    if code.block_param_specs.len() != code.block_params.len() {
        return Err("block parameters have the wrong specification count".to_owned());
    }
    for inst in &code.instructions {
        if code.specs.get(inst.specs.range()).is_none()
            || inst.specs.len() != inst.operands.len() + usize::from(inst.result.is_some())
        {
            return Err("instruction has the wrong specification count".to_owned());
        }
        for at in usize::from(inst.result.is_some())..inst.specs.len() {
            let spec = code.spec(inst, at).expect("operand spec");
            if spec.constraint == Constraint::Tied {
                let def = code.spec(inst, 0).ok_or("tie has no result")?;
                if inst.result.is_none() || !spec.allowed.intersection(def.allowed).intersects(file)
                {
                    return Err("tied operand and result have no common register".to_owned());
                }
                if let Constraint::Fixed(reg) = def.constraint
                    && !spec.allowed.contains(reg)
                {
                    return Err("tied operand excludes the fixed result register".to_owned());
                }
            }
        }
    }
    for block in &code.blocks {
        if let Terminator::Branch { allowed, .. } = block.terminator
            && !allowed.intersects(file)
        {
            return Err("branch has no allowed condition register".to_owned());
        }
    }
    Ok(())
}
