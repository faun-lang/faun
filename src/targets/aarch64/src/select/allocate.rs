//! Register allocation for selected `AArch64` code, using the shared
//! allocator of [`faun_regalloc::registers`].

mod lower;

pub(super) use lower::multiplier;

use super::{Inst, OperandSpec, Placed, Selected};
use crate::machine::{Allocated, COPY, Reg};
use barb::index::Range;
use faun_regalloc as codegen;
use faun_regalloc::FunctionId;
use faun_regalloc::layout;
use faun_regalloc::registers;

pub(super) use registers::{BlockPoints, InstPoints, Liveness, Point};

type Allocation = registers::Allocation<Reg>;

/// This excludes x16 and x17, which moves and far addresses pass through,
/// x18, which the platform reserves, and the frame pointer and link register.
fn allocatable_registers() -> Vec<Reg> {
    (0..16)
        .chain(19..29)
        .map(Reg::x)
        .chain((0..32).map(Reg::v))
        .collect()
}

pub(super) fn allocate(selected: &Selected, entry: FunctionId) -> Result<Allocated, String> {
    let code = selected.allocation_code(allocatable_registers(), COPY, allocator_inst);
    let (liveness, allocation) = registers::allocate(&code)?;
    let order = layout::order(&code);
    lower::lower(selected, &liveness, &allocation, &order, entry)
}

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
        scratch: codegen::RegSet::EMPTY,
        clobbers: inst.clobbers(),
        calls: inst.calls(),
    }
}
