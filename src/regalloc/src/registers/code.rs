//! What a target gives the allocator.

use barb::index::{Pool, Range};

use super::{BlockId, InstId, VReg};
use crate::parallel_copy::{self, Move, MovePlan, PlanError};
use crate::{FunctionId, RegSet, Register};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint<R> {
    Any,
    Fixed(R),
    /// The register of the result, which is written over this operand.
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

    /// Where its operands are in [`Code::operands`].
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

/// A way out of a block, with what it passes to the parameters of `target`.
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
    /// Orders `copies`, which happen at once.
    pub(super) fn plan(&self, copies: &[Move<R>]) -> Result<MovePlan<R>, PlanError<R>> {
        let temporary = parallel_copy::temporary(copies, self.copy_scratch);
        parallel_copy::plan(copies, Some(temporary))
    }

    pub(super) fn params(&self, block: BlockId) -> &[VReg] {
        &self.block_params[self.blocks[block].params.range()]
    }

    pub(super) fn param_specs(&self, block: BlockId) -> &[OperandSpec<R>] {
        &self.block_param_specs[self.blocks[block].params.range()]
    }

    /// The values an edge passes, one for each parameter of its target.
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

    /// One for each value `inst` reads.
    pub(super) fn read_specs(&self, inst: &Inst) -> &[OperandSpec<R>] {
        &self.specs[inst.specs.range()][usize::from(inst.result.is_some())..]
    }

    pub(super) fn read_at_end(&self, block: BlockId) -> impl Iterator<Item = VReg> + '_ {
        let terminator = self.blocks[block].terminator;
        let args = terminator.operands().map(|at| self.operands[at]);
        terminator.condition().into_iter().chain(args)
    }

    /// One more than the greatest number of a function.
    pub(super) fn function_count(&self) -> usize {
        self.functions
            .iter()
            .map(|function| function.source.index())
            .max()
            .map_or(0, |last| last + 1)
    }

    /// Checks what the types leave open: that the lists agree in length, and
    /// that some register satisfies each operand.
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

    /// Edges pass a value for each parameter, two from one block to another
    /// pass the same values, and none leads to where a function is entered,
    /// whose parameters are where its callers put them.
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

    /// Returns the registers there are to assign.
    fn verify_file(&self) -> Result<RegSet, String> {
        let mut file = RegSet::EMPTY;
        for &reg in &self.registers {
            if reg.number() >= 64 || file.contains(reg) {
                return Err("register file has duplicate or out-of-range numbers".to_owned());
            }
            file.insert(reg);
        }
        if let Some(reg) = self.copy_scratch
            && (reg.number() >= 64 || file.contains(reg))
        {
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
    // A value is in one register at a time.
    if (1..values.len()).any(|at| values[..at].contains(&values[at])) {
        return Err("a return has one value in two registers".to_owned());
    }
    Ok(())
}
