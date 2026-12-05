//! Register allocation for selected `AArch64` code: the shared allocator of
//! [`faun_regalloc::registers`], over this target's registers, then
//! lowering what it says to machine instructions.

mod lower;

use super::{Immediate, Inst, OperandSpec, RESULT_REGISTERS, Selected};
use crate::machine::{Allocated, COPY, Reg};
use barb::index::Range;
use faun_regalloc as codegen;
use faun_regalloc::FunctionId;
use faun_regalloc::registers::{self, Code};

pub(super) use registers::{BlockPoints, InstPoints, Liveness, Point, place};

type Allocation = registers::Allocation<Reg>;
type Location = registers::Location<Reg>;
type Transition = registers::Transition<Reg>;

/// Every register a value may be held in: the general registers but x16
/// and x17, which moves and far addresses pass through, x18, which the
/// platform keeps, the frame pointer and the link register; and every
/// vector register.
fn allocatable_registers() -> Vec<Reg> {
    (0..16)
        .chain(19..29)
        .map(Reg::x)
        .chain((0..32).map(Reg::v))
        .collect()
}

pub(super) fn allocate(
    selected: &Selected,
    entry: FunctionId,
    favour: faun_core::targets::Favour,
) -> Result<Allocated, String> {
    let code = selected.code();
    let (liveness, allocation) = registers::allocate(&code)?;
    lower::lower(selected, &liveness, &allocation, (entry, favour))
}

impl Selected {
    /// What the allocator is handed: the same pools, with each instruction's
    /// constraints read off its opcode.
    fn code(&self) -> Code<Reg> {
        let mut specs = Vec::new();
        let instructions = self
            .instructions
            .iter()
            .map(|inst| allocator_inst(inst, &mut specs))
            .collect();
        let functions = self
            .functions
            .iter()
            .map(|function| registers::Function {
                source: function.source,
                entry: function.entry,
            })
            .collect();
        Code {
            values: self.widths.len(),
            operands: self.operands.clone(),
            instructions,
            specs,
            order: self.order.clone(),
            block_params: self.block_params.clone(),
            block_param_specs: self.block_param_specs.clone(),
            blocks: self.blocks.clone(),
            functions,
            registers: allocatable_registers(),
            copy_scratch: Some(COPY),
            rare: self.rare_blocks(),
        }
    }
}

/// One instruction as the allocator sees it, its constraints appended to
/// `specs`: its result's first, then each operand's.
fn allocator_inst(inst: &Inst, specs: &mut Vec<OperandSpec>) -> registers::Inst {
    let count = usize::from(inst.result.is_some()) + inst.operands.len();
    let start = specs.len();
    specs.extend((0..count).map(|at| {
        inst.operand_spec(at)
            .expect("a selected instruction names each operand's place")
    }));
    registers::Inst {
        operands: inst.operands,
        result: inst.result,
        specs: Range::of(start, count),
        scratch: call_result_scratch(inst),
        clobbers: inst.clobbers(),
    }
}

/// The registers a call's result and those after it are in, from just
/// after the call to where that result is named.
fn call_result_scratch(inst: &Inst) -> codegen::RegSet {
    match (inst.opcode, inst.immediate) {
        (super::Opcode::CallResult, Immediate::Integer(place)) => {
            let place = usize::try_from(place).unwrap_or(usize::MAX);
            codegen::RegSet::of(RESULT_REGISTERS.get(place..).unwrap_or_default())
        }
        _ => codegen::RegSet::EMPTY,
    }
}
