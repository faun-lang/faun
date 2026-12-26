//! The allocator's input, which a target builds.

use barb::index::{Pool, Range};

use super::{BlockId, InstId, VReg};
use crate::{FunctionId, RegSet, Register};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint<R> {
    Any,
    Fixed(R),
    /// The instruction overwrites this operand with its result, as x86's
    /// two-operand `add` does. Both must be in the same register.
    Tied,
    /// The second operand of a commutative instruction whose first operand is
    /// tied. The allocator may tie this one instead. In `v2 = v0 + v1`, where
    /// `v0` is read again later and `v1` isn't, writing `v2` over `v1` saves
    /// a copy of `v0`. If it isn't tied, this is the same as
    /// [`Constraint::Any`].
    Commutes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperandSpec<R> {
    pub constraint: Constraint<R>,
    /// The registers that the operand may use. A fixed or tied register must
    /// be one of them.
    pub allowed: RegSet,
}

/// `specs` starts with the result's, if there is a result, followed by one
/// for each operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst {
    pub operands: Range,
    pub result: Option<VReg>,
    pub specs: Range,
    /// Registers that the instruction may overwrite before it has read all of
    /// its operands, so no operand may be in one.
    pub scratch: RegSet,
    /// The registers that the instruction overwrites after reading its
    /// operands. For a call, these are the caller-saved registers.
    pub clobbers: RegSet,
    /// The function that the instruction calls, if it is a call. If that
    /// function is allocated first, the allocator removes the registers it
    /// doesn't use from `clobbers`.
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
    /// Each of `values` is returned in the register at the same position in
    /// `registers`. If `becomes` is set, this is a tail call: the block
    /// closes its frame and jumps to that function, with `values` as its
    /// arguments.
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
    /// The instructions of each block, in order.
    pub order: Vec<InstId>,
    pub block_params: Vec<VReg>,
    pub block_param_specs: Vec<OperandSpec<R>>,
    pub blocks: Pool<BlockId, Block<R>>,
    pub functions: Vec<Function>,
    pub registers: Vec<R>,
    /// A register that breaks cycles of moves. It must not be in `registers`.
    /// The target must be able to copy a whole value between it, any register
    /// in `registers`, and a stack slot.
    pub copy_scratch: R,
    /// Whether each block rarely runs or calls a function. If possible, the
    /// block after such a block starts with its values where another
    /// predecessor left them. Blocks past the end of the list are not
    /// deferred.
    pub deferred: Vec<bool>,
    /// How often the loop at each block is expected to repeat. This is only
    /// read for loop heads, and defaults to [`Rounds::Few`] past the end of
    /// the list.
    pub rounds: Vec<Rounds>,
}

/// How many times a loop is expected to repeat when it is entered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounds {
    Few,
    Many,
}

impl<R: Copy> Terminator<R> {
    pub(super) fn edges(self) -> impl Iterator<Item = Edge> {
        match self {
            Self::Jump { target, args } => [Some(Edge { target, args }), None],
            Self::Branch {
                then_target,
                then_args,
                else_target,
                else_args,
                ..
            } => [
                Some(Edge {
                    target: then_target,
                    args: then_args,
                }),
                Some(Edge {
                    target: else_target,
                    args: else_args,
                }),
            ],
            Self::Return { .. } | Self::Halt => [None, None],
        }
        .into_iter()
        .flatten()
    }

    /// The indices of its arguments or returned values in [`Code::operands`].
    /// A branch's condition isn't one of them.
    pub(super) fn operands(self) -> impl Iterator<Item = usize> {
        let [first, second] = match self {
            Self::Jump { args, .. } => [args, Range::EMPTY],
            Self::Branch {
                then_args,
                else_args,
                ..
            } => [then_args, else_args],
            Self::Return { values, .. } => [values, Range::EMPTY],
            Self::Halt => [Range::EMPTY; 2],
        };
        first.range().chain(second.range())
    }

    pub(super) const fn condition(self) -> Option<VReg> {
        match self {
            Self::Branch { condition, .. } => Some(condition),
            _ => None,
        }
    }
}

/// An edge to `target`, with the arguments for its parameters.
#[derive(Clone, Copy, Debug)]
pub(super) struct Edge {
    pub(super) target: BlockId,
    pub(super) args: Range,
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

impl<R: Register> Code<R> {
    pub(super) fn params(&self, block: BlockId) -> &[VReg] {
        &self.block_params[self.blocks[block].params.range()]
    }

    pub(super) fn param_specs(&self, block: BlockId) -> &[OperandSpec<R>] {
        &self.block_param_specs[self.blocks[block].params.range()]
    }

    /// Defer blocks containing a direct call to a function in the program.
    pub fn defer_calls(&mut self, is_call: impl Fn(InstId) -> bool) {
        self.deferred = self
            .blocks
            .iter()
            .map(|block| {
                self.order[block.instructions.range()]
                    .iter()
                    .copied()
                    .any(&is_call)
            })
            .collect();
    }

    /// The values that an edge passes, one for each parameter of its target.
    /// Keeps the results of each call in their registers until they are named.
    ///
    /// Only the first result of a call is the result of the call instruction.
    /// The instructions after it name the others. In `v1 = call; v2 =
    /// result 1; v3 = result 2`, nothing may be put in the registers of
    /// `v2` and `v3` before the instruction that names each.
    pub fn reserve_call_results(&mut self, is_call_result: impl Fn(InstId) -> bool) {
        let mut waiting = RegSet::EMPTY;
        for &id in self.order.iter().rev() {
            if !is_call_result(id) {
                waiting = RegSet::EMPTY;
                continue;
            }
            waiting |= self.fixed_registers(&self.instructions[id]);
            self.instructions[id].scratch |= waiting;
        }
    }

    pub(super) fn args(&self, args: Range) -> &[VReg] {
        &self.operands[args.range()]
    }

    pub(super) fn instructions_in(&self, block: BlockId) -> &[InstId] {
        &self.order[self.blocks[block].instructions.range()]
    }

    pub(super) fn reads(&self, inst: &Inst) -> &[VReg] {
        &self.operands[inst.operands.range()]
    }

    pub(super) fn result_spec(&self, inst: &Inst) -> Option<&OperandSpec<R>> {
        inst.result?;
        self.specs[inst.specs.range()].first()
    }

    /// The specifications of the operands of `inst`.
    pub(super) fn read_specs(&self, inst: &Inst) -> &[OperandSpec<R>] {
        &self.specs[inst.specs.range()][usize::from(inst.result.is_some())..]
    }

    /// The registers that an operand or the result of `inst` must be in.
    pub(super) fn fixed_registers(&self, inst: &Inst) -> RegSet {
        let mut fixed = RegSet::EMPTY;
        for spec in &self.specs[inst.specs.range()] {
            if let Constraint::Fixed(reg) = spec.constraint {
                fixed.insert(reg);
            }
        }
        fixed
    }

    pub(super) fn read_at_end(&self, block: BlockId) -> impl Iterator<Item = VReg> + '_ {
        let terminator = self.blocks[block].terminator;
        let args = terminator.operands().map(|at| self.operands[at]);
        terminator.condition().into_iter().chain(args)
    }

    /// The greatest function number plus one.
    pub(super) fn function_count(&self) -> usize {
        self.functions
            .iter()
            .map(|function| function.source.index())
            .max()
            .map_or(0, |last| last + 1)
    }

    /// Checks that the lists agree in length and that some register satisfies
    /// each operand.
    pub(super) fn verify(&self) -> Result<(), String> {
        let file = self.verify_file()?;
        if u32::try_from(self.values).is_err() {
            return Err("selected allocation has over 4G values".to_owned());
        }
        if self.block_param_specs.len() != self.block_params.len() {
            return Err("block parameters have the wrong specification count".to_owned());
        }
        for spec in self.specs.iter().chain(&self.block_param_specs) {
            if !spec.allowed.intersects(file) {
                return Err("operand has no allowed allocatable register".to_owned());
            }
            if let Constraint::Fixed(reg) = spec.constraint
                && (reg.number() >= 64 || !file.contains(reg) || !spec.allowed.contains(reg))
            {
                return Err("fixed register is outside its allowed register set".to_owned());
            }
        }
        for spec in &self.block_param_specs {
            if matches!(spec.constraint, Constraint::Tied | Constraint::Commutes) {
                return Err("block parameter has a tied constraint".to_owned());
            }
        }
        for inst in &self.instructions {
            self.verify_instruction(inst, file)?;
        }
        self.verify_edges()?;
        for block in &self.blocks {
            match block.terminator {
                Terminator::Branch { allowed, .. } if !allowed.intersects(file) => {
                    return Err("branch has no allowed condition register".to_owned());
                }
                Terminator::Return {
                    values, registers, ..
                } => verify_return(self.args(values), registers)?,
                _ => {}
            }
        }
        Ok(())
    }

    /// Checks that each edge passes one value for each parameter of its
    /// target and doesn't lead to a function's entry. If both sides of a
    /// branch lead to the same block, they must pass the same values.
    fn verify_edges(&self) -> Result<(), String> {
        let mut is_entry = vec![false; self.blocks.len()];
        for function in &self.functions {
            is_entry[function.entry.index()] = true;
        }
        for (id, block) in self.blocks.iter_enumerated() {
            let from = id.index();
            for Edge { target, args } in block.terminator.edges() {
                if args.len() != self.params(target).len() {
                    return Err(format!("b{from} passes a wrong number of values"));
                }
                if is_entry[target.index()] {
                    return Err(format!("b{from} leads to a function's entry"));
                }
            }
            if let Terminator::Branch {
                then_target,
                then_args,
                else_target,
                else_args,
                ..
            } = block.terminator
                && then_target == else_target
                && self.args(then_args) != self.args(else_args)
            {
                return Err(format!("b{from} passes a block different values"));
            }
        }
        Ok(())
    }

    /// Returns the set of allocatable registers.
    fn verify_file(&self) -> Result<RegSet, String> {
        let mut file = RegSet::EMPTY;
        for &reg in &self.registers {
            if reg.number() >= 64 || file.contains(reg) {
                return Err("register file has duplicate or out-of-range numbers".to_owned());
            }
            file.insert(reg);
        }
        let reg = self.copy_scratch;
        if reg.number() >= 64 || file.contains(reg) {
            return Err("copy scratch must be outside the allocatable register file".to_owned());
        }
        Ok(file)
    }

    fn verify_instruction(&self, inst: &Inst, file: RegSet) -> Result<(), String> {
        if self.specs.get(inst.specs.range()).is_none()
            || inst.specs.len() != inst.operands.len() + usize::from(inst.result.is_some())
        {
            return Err("instruction has the wrong specification count".to_owned());
        }
        let result = self.result_spec(inst);
        if result
            .is_some_and(|spec| matches!(spec.constraint, Constraint::Tied | Constraint::Commutes))
        {
            return Err("a result is tied to itself".to_owned());
        }
        for spec in self.read_specs(inst) {
            if spec.constraint != Constraint::Tied {
                continue;
            }
            let result = result.ok_or("tie has no result")?;
            if !(spec.allowed.intersection(result.allowed)).intersects(file) {
                return Err("tied operand and result have no common register".to_owned());
            }
            if let Constraint::Fixed(reg) = result.constraint
                && !spec.allowed.contains(reg)
            {
                return Err("tied operand excludes the fixed result register".to_owned());
            }
        }
        Ok(())
    }
}

fn verify_return<R: Register>(values: &[VReg], registers: &[R]) -> Result<(), String> {
    if values.len() > registers.len() {
        return Err("a return has more values than registers".to_owned());
    }
    // The allocator only tracks one register for each value.
    if (1..values.len()).any(|at| values[..at].contains(&values[at])) {
        return Err("a return has one value in two registers".to_owned());
    }
    Ok(())
}
