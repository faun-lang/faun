use barb::index::{Pool, Range};

use super::states::Spot;
use super::tests::{Recorded, allocate_recording};
use super::*;
use crate::parallel_copy::Place;
use crate::{FunctionId, RegSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reg {
    G0,
    G1,
    F0,
    F1,
    Copy,
}

impl Register for Reg {
    fn number(self) -> u8 {
        match self {
            Self::G0 => 0,
            Self::G1 => 1,
            Self::F0 => 32,
            Self::F1 => 33,
            Self::Copy => 63,
        }
    }
}

const GP: RegSet = RegSet::numbered(0, 1);
const FP: RegSet = RegSet::numbered(32, 33);

fn spec(allowed: RegSet, constraint: Constraint<Reg>) -> OperandSpec<Reg> {
    OperandSpec {
        constraint,
        allowed,
    }
}

fn code(values: usize) -> Code<Reg> {
    Code {
        values,
        operands: Vec::new(),
        instructions: Pool::default(),
        specs: Vec::new(),
        order: Vec::new(),
        block_params: Vec::new(),
        block_param_specs: Vec::new(),
        blocks: Pool::default(),
        functions: vec![Function {
            source: FunctionId::at(0),
            entry: BlockId::at(0),
        }],
        registers: vec![Reg::G0, Reg::G1, Reg::F0, Reg::F1],
        copy_scratch: Reg::Copy,
        deferred: Vec::new(),
        rounds: Vec::new(),
    }
}

fn inst(
    code: &mut Code<Reg>,
    result: Option<usize>,
    uses: &[usize],
    specs: &[OperandSpec<Reg>],
    clobbers: RegSet,
) -> InstId {
    let operands = Range::of(code.operands.len(), uses.len());
    code.operands.extend(uses.iter().copied().map(VReg::at));
    let spec_range = Range::of(code.specs.len(), specs.len());
    code.specs.extend_from_slice(specs);
    let id = code.instructions.push(Inst {
        operands,
        result: result.map(VReg::at),
        specs: spec_range,
        scratch: RegSet::EMPTY,
        clobbers,
        calls: None,
    });
    code.order.push(id);
    id
}

fn block(
    code: &mut Code<Reg>,
    params: &[(usize, RegSet)],
    start: usize,
    end: usize,
    terminator: Terminator<Reg>,
) {
    let range = Range::of(code.block_params.len(), params.len());
    for &(value, allowed) in params {
        code.block_params.push(VReg::at(value));
        code.block_param_specs.push(spec(allowed, Constraint::Any));
    }
    code.blocks.push(Block {
        owner: FunctionId::at(0),
        params: range,
        instructions: Range::of(start, end - start),
        terminator,
    });
}

fn halt(code: &mut Code<Reg>) {
    block(code, &[], 0, code.order.len(), Terminator::Halt);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one tied read/write fixture and its locations"
)]
fn tied_cross_bank_input_survives_overwrite() {
    let mut code = code(3);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    let float = inst(
        &mut code,
        Some(2),
        &[0, 1],
        &[
            spec(FP, Constraint::Any),
            spec(FP, Constraint::Tied),
            spec(FP, Constraint::Any),
        ],
        RegSet::EMPTY,
    );
    let integer = inst(
        &mut code,
        None,
        &[0, 2],
        &[spec(GP, Constraint::Any); 2],
        RegSet::EMPTY,
    );
    halt(&mut code);
    let Recorded {
        liveness: live,
        allocation,
        states,
    } = allocate_recording(&code).unwrap();
    assert!(
        allocation.operands[code.instructions[float].operands.range()]
            .iter()
            .all(|location| matches!(location, Place::Register(reg) if FP.contains(*reg)))
    );
    assert!(
        allocation.operands[code.instructions[integer].operands.range()]
            .iter()
            .all(|location| matches!(location, Place::Register(reg) if GP.contains(*reg)))
    );
    let points = &live.blocks[0].instructions[2];
    assert_eq!(
        allocation.results[float.index()],
        Some(allocation.operands[code.instructions[float].operands.range()][0])
    );
    assert_ne!(
        states.location(&live, points.late, VReg::at(0)),
        states.location(&live, points.late, VReg::at(2))
    );
}

#[test]
fn repeated_operand_gets_copy_per_bank() {
    let mut code = code(2);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    let uses = inst(
        &mut code,
        None,
        &[0, 0, 1],
        &[
            spec(GP, Constraint::Any),
            spec(FP, Constraint::Any),
            spec(GP, Constraint::Any),
        ],
        RegSet::EMPTY,
    );
    halt(&mut code);
    let (_, allocation) = allocate(&code).unwrap();
    let places = &allocation.operands[code.instructions[uses].operands.range()];
    assert_ne!(places[0], places[1]);
    assert_ne!(places[0], places[2]);
    assert!(matches!(places[1], Place::Register(reg) if FP.contains(reg)));
}

#[test]
fn fixed_duplicate_copies_are_not_shared() {
    let mut code = code(2);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        None,
        &[0, 0, 1],
        &[
            spec(GP, Constraint::Fixed(Reg::G0)),
            spec(GP, Constraint::Fixed(Reg::G1)),
            spec(GP, Constraint::Any),
        ],
        RegSet::EMPTY,
    );
    halt(&mut code);
    assert!(allocate(&code).unwrap_err().contains("more registers"));
}

fn written_from(allocation: &Allocation<Reg>) -> Vec<Reg> {
    allocation
        .stores
        .all()
        .iter()
        .map(|store| store.register)
        .chain(allocation.transitions().iter().filter_map(|transition| {
            match (transition.from, transition.to) {
                (Place::Register(reg), Place::Frame(_)) => Some(reg),
                _ => None,
            }
        }))
        .collect()
}

#[test]
fn call_clobber_spills_and_reloads_floats() {
    let mut code = code(5);
    for at in 0..5 {
        inst(
            &mut code,
            Some(at),
            &[],
            &[spec(FP, Constraint::Any)],
            RegSet::EMPTY,
        );
    }
    inst(&mut code, None, &[], &[], FP);
    for at in 0..5 {
        inst(
            &mut code,
            None,
            &[at],
            &[spec(FP, Constraint::Any)],
            RegSet::EMPTY,
        );
    }
    halt(&mut code);
    let Recorded {
        liveness: live,
        allocation,
        states,
    } = allocate_recording(&code).unwrap();
    let written = written_from(&allocation);
    assert_eq!(written.len(), 5);
    assert!(written.iter().all(|&reg| FP.contains(reg)));
    let after_call = live.blocks[0].instructions[5].late;
    for at in 0..5 {
        assert!(matches!(
            states.location(&live, after_call, VReg::at(at)),
            Some(Spot::Memory)
        ));
    }
    assert!(allocation.transitions().iter().any(
        |t| matches!((t.from, t.to), (Place::Frame(_), Place::Register(reg)) if FP.contains(reg))
    ));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one cyclic CFG and its bank-constrained edges"
)]
fn back_edge_and_condition_cross_banks() {
    let mut code = code(4);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    code.operands
        .extend([VReg::at(0), VReg::at(1), VReg::at(3), VReg::at(2)]);
    block(
        &mut code,
        &[],
        0,
        2,
        Terminator::Jump {
            target: BlockId::at(1),
            args: Range::of(0, 2),
        },
    );
    block(
        &mut code,
        &[(2, GP), (3, FP)],
        2,
        2,
        Terminator::Branch {
            condition: VReg::at(3),
            allowed: GP,
            then_target: BlockId::at(1),
            then_args: Range::of(2, 2),
            else_target: BlockId::at(2),
            else_args: Range::EMPTY,
        },
    );
    block(&mut code, &[], 2, 2, Terminator::Halt);
    let Recorded {
        liveness: live,
        allocation,
        states,
    } = allocate_recording(&code).unwrap();
    assert!(
        matches!(states.location(&live, live.blocks[1].terminator, VReg::at(3)), Some(Spot::Register(reg)) if GP.contains(reg))
    );
    assert!(
        allocation
            .edge_moves
            .iter()
            .any(|edge| edge.from == BlockId::at(1)
                && edge.target == BlockId::at(1)
                && !edge.moves.is_empty())
    );
}

#[test]
fn rejects_unsatisfiable_masks_and_ties() {
    for specs in [
        (
            spec(GP, Constraint::Any),
            spec(RegSet::EMPTY, Constraint::Any),
        ),
        (
            spec(GP, Constraint::Any),
            spec(FP, Constraint::Fixed(Reg::G0)),
        ),
        (
            spec(GP, Constraint::Fixed(Reg::G0)),
            spec(FP, Constraint::Tied),
        ),
        (
            spec(GP, Constraint::Any),
            spec(RegSet::numbered(63, 63), Constraint::Any),
        ),
    ] {
        let mut code = code(2);
        inst(
            &mut code,
            Some(0),
            &[],
            &[spec(GP, Constraint::Any)],
            RegSet::EMPTY,
        );
        inst(
            &mut code,
            Some(1),
            &[0],
            &<[OperandSpec<Reg>; 2]>::from(specs),
            RegSet::EMPTY,
        );
        halt(&mut code);
        assert!(allocate(&code).is_err());
    }
}

#[test]
fn tied_chain_takes_consumer_bank() {
    let mut code = code(3);
    let both = GP.union(FP);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(both, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[0],
        &[spec(both, Constraint::Any), spec(both, Constraint::Tied)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(2),
        &[1],
        &[spec(FP, Constraint::Any), spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    halt(&mut code);
    let Recorded {
        liveness: live,
        states,
        ..
    } = allocate_recording(&code).unwrap();
    for (at, value) in [0, 1, 2].into_iter().enumerate() {
        assert!(
            matches!(states.location(&live, live.blocks[0].instructions[at].late, VReg::at(value)), Some(Spot::Register(reg)) if FP.contains(reg))
        );
    }
}

/// `v0` can be in either bank and is passed to a parameter that float
/// instructions read. It should be loaded into a float register, unless an
/// integer instruction also reads it.
#[expect(
    clippy::too_many_lines,
    reason = "one two-block fixture, its jump argument and its location"
)]
fn passed_to_a_float_parameter(read_as_integer: bool) -> Option<Spot<Reg>> {
    let mut code = code(2);
    let both = GP.union(FP);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(both, Constraint::Any)],
        RegSet::EMPTY,
    );
    if read_as_integer {
        inst(
            &mut code,
            None,
            &[0],
            &[spec(GP, Constraint::Any)],
            RegSet::EMPTY,
        );
    }
    let args = Range::of(code.operands.len(), 1);
    code.operands.push(VReg::at(0));
    let end = code.order.len();
    block(
        &mut code,
        &[],
        0,
        end,
        Terminator::Jump {
            target: BlockId::at(1),
            args,
        },
    );
    inst(
        &mut code,
        None,
        &[1],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    let last = code.order.len();
    block(&mut code, &[(1, both)], end, last, Terminator::Halt);
    let Recorded {
        liveness: live,
        states,
        ..
    } = allocate_recording(&code).unwrap();
    states.location(&live, live.blocks[0].instructions[0].late, VReg::at(0))
}

#[test]
fn an_argument_takes_its_parameter_bank() {
    assert!(matches!(
        passed_to_a_float_parameter(false),
        Some(Spot::Register(reg)) if FP.contains(reg)
    ));
    assert!(matches!(
        passed_to_a_float_parameter(true),
        Some(Spot::Register(reg)) if GP.contains(reg)
    ));
}

/// Defines a value in `made`, reads it once in each bank of `reads`, and
/// returns where it was defined.
fn made_and_read(made: RegSet, reads: &[RegSet]) -> Option<Spot<Reg>> {
    let mut code = code(1);
    let made = [spec(made, Constraint::Any)];
    inst(&mut code, Some(0), &[], &made, RegSet::EMPTY);
    for &bank in reads {
        let read = [spec(bank, Constraint::Any)];
        inst(&mut code, None, &[0], &read, RegSet::EMPTY);
    }
    halt(&mut code);
    let Recorded {
        liveness: live,
        states,
        ..
    } = allocate_recording(&code).unwrap();
    states.location(&live, live.blocks[0].instructions[0].late, VReg::at(0))
}

/// A value that fits both banks is kept in the bank of the first read that
/// only allows one. A float comparison reads its operand as a float first and
/// rarely as bits. If the operand were kept in an integer register, every
/// comparison would copy it.
#[test]
fn a_value_is_made_in_the_bank_its_first_read_takes() {
    let both = GP.union(FP);
    for (made, reads, kept) in [
        (both, &[FP, GP][..], FP),
        (both, &[GP, FP], GP),
        (both, &[both, FP, GP, GP], FP),
        (GP, &[FP, GP], GP),
        (FP, &[GP, FP], FP),
    ] {
        let place = made_and_read(made, reads);
        assert!(
            matches!(place, Some(Spot::Register(reg)) if kept.contains(reg)),
            "{made:?} {reads:?}: {place:?}"
        );
    }
}

/// The loop needs both general registers for its own values. If the outer
/// value stayed in one of them, it would be moved out and back on every
/// iteration.
#[test]
#[expect(clippy::too_many_lines, reason = "one loop and its banks")]
fn loop_head_spills_unread_mixed_bank_value() {
    let mut code = code(3);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP.union(FP), Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    block(
        &mut code,
        &[],
        0,
        2,
        Terminator::Jump {
            target: BlockId::at(1),
            args: Range::EMPTY,
        },
    );
    inst(
        &mut code,
        Some(2),
        &[1],
        &[spec(GP, Constraint::Any), spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    block(
        &mut code,
        &[],
        2,
        3,
        Terminator::Branch {
            condition: VReg::at(2),
            allowed: GP,
            then_target: BlockId::at(1),
            then_args: Range::EMPTY,
            else_target: BlockId::at(2),
            else_args: Range::EMPTY,
        },
    );
    inst(
        &mut code,
        None,
        &[0, 1],
        &[spec(GP.union(FP), Constraint::Any); 2],
        RegSet::EMPTY,
    );
    block(&mut code, &[], 3, 4, Terminator::Halt);
    let Recorded {
        liveness: live,
        states,
        ..
    } = allocate_recording(&code).unwrap();
    let head = states.location(&live, live.blocks[1].entry, VReg::at(0));
    assert!(
        !matches!(head, Some(Spot::Register(reg)) if GP.contains(reg)),
        "{head:?}"
    );
    assert_eq!(
        head,
        states.location(&live, live.blocks[1].terminator, VReg::at(0))
    );
}

fn jump(target: usize, args: Range) -> Terminator<Reg> {
    Terminator::Jump {
        target: BlockId::at(target),
        args,
    }
}

fn branch(condition: usize, allowed: RegSet, targets: [(usize, Range); 2]) -> Terminator<Reg> {
    let [(then_target, then_args), (else_target, else_args)] = targets;
    Terminator::Branch {
        condition: VReg::at(condition),
        allowed,
        then_target: BlockId::at(then_target),
        then_args,
        else_target: BlockId::at(else_target),
        else_args,
    }
}

/// `v0` is live across a call in block 2, which rarely runs and is inside a
/// loop. It is read after the loop, and with `read_in_loop` also late in
/// block 3. Block 3 follows both block 2 and the arm that usually runs.
fn loop_calling_on_rare_arm(bank: RegSet, read_in_loop: bool) -> Code<Reg> {
    let mut code = code(2);
    let to = |target| (target, Range::EMPTY);
    let read = [spec(bank, Constraint::Any); 2];
    for value in 0..2 {
        inst(&mut code, Some(value), &[], &read[..1], RegSet::EMPTY);
    }
    block(&mut code, &[], 0, 2, jump(1, Range::EMPTY));
    block(&mut code, &[], 2, 2, branch(1, bank, [to(2), to(4)]));
    inst(&mut code, None, &[], &[], GP.union(FP));
    block(&mut code, &[], 2, 3, jump(3, Range::EMPTY));
    if read_in_loop {
        for _ in 0..scan::SOON {
            inst(&mut code, None, &[], &[], RegSet::EMPTY);
        }
        inst(&mut code, None, &[0], &read[..1], RegSet::EMPTY);
    }
    let joined = code.order.len();
    block(&mut code, &[], 3, joined, branch(1, bank, [to(1), to(5)]));
    block(&mut code, &[], joined, joined, jump(3, Range::EMPTY));
    inst(&mut code, None, &[0, 1], &read, RegSet::EMPTY);
    block(&mut code, &[], joined, joined + 1, Terminator::Halt);
    code.deferred = vec![false, false, true, false, false, false];
    code
}

/// Returns where `value` is at the start of `block`.
fn at_entry(code: &Code<Reg>, block: usize, value: usize) -> Option<Spot<Reg>> {
    let Recorded {
        liveness, states, ..
    } = allocate_recording(code).unwrap();
    states.location(&liveness, liveness.blocks[block].entry, VReg::at(value))
}

#[test]
fn loop_keeps_register_past_rare_spill() {
    let kept = at_entry(&loop_calling_on_rare_arm(GP.union(FP), true), 3, 0);
    assert!(matches!(kept, Some(Spot::Register(_))), "{kept:?}");
}

#[test]
fn rare_spill_stays_in_memory_without_a_spare_register() {
    let left = at_entry(&loop_calling_on_rare_arm(GP, true), 3, 0);
    assert!(matches!(left, Some(Spot::Memory)), "{left:?}");
}

/// The loop overwrites every register. A value that it reads should still
/// start in one.
#[test]
fn value_unread_in_a_loop_overwriting_its_register_starts_in_memory() {
    let head = |read_in_loop| {
        let code = loop_calling_on_rare_arm(GP.union(FP), read_in_loop);
        at_entry(&code, 1, 0)
    };
    assert!(matches!(head(false), Some(Spot::Memory)));
    assert!(matches!(head(true), Some(Spot::Register(_))));
}

/// Loop head 1 has the parameter `v2`. Block 2 passes on a new value defined
/// in `made`. Block 3 passes on `v2`, or with `both_make` another new value.
/// They join in block 4, which jumps back to the head.
fn loop_joining_what_goes_round(made: Reg, both_make: bool) -> Code<Reg> {
    let mut code = code(6);
    inst(
        &mut code,
        Some(0),
        &[],
        &[spec(GP, Constraint::Any)],
        RegSet::EMPTY,
    );
    inst(
        &mut code,
        Some(1),
        &[],
        &[spec(FP, Constraint::Any)],
        RegSet::EMPTY,
    );
    let pass = |code: &mut Code<Reg>, value| {
        code.operands.push(VReg::at(value));
        Range::of(code.operands.len() - 1, 1)
    };
    let started = pass(&mut code, 0);
    block(&mut code, &[], 0, 2, jump(1, started));
    let arms = [(2, Range::EMPTY), (3, Range::EMPTY)];
    block(&mut code, &[(2, GP)], 2, 2, branch(1, FP, arms));
    for (value, makes) in [(3, true), (4, both_make)] {
        let start = code.order.len();
        if makes {
            let result = [spec(GP, Constraint::Fixed(made))];
            inst(&mut code, Some(value), &[], &result, RegSet::EMPTY);
        }
        let passed = pass(&mut code, if makes { value } else { 2 });
        let end = code.order.len();
        block(&mut code, &[], start, end, jump(4, passed));
    }
    let end = code.order.len();
    let again = pass(&mut code, 5);
    let targets = [(1, again), (5, Range::EMPTY)];
    block(&mut code, &[(5, GP)], end, end, branch(1, FP, targets));
    block(&mut code, &[], end, end, Terminator::Halt);
    code
}

#[test]
fn what_goes_round_a_loop_joins_in_the_register_an_edge_has_it_in() {
    for made in [Reg::G0, Reg::G1] {
        let passed = loop_joining_what_goes_round(made, false);
        assert_eq!(at_entry(&passed, 4, 5), at_entry(&passed, 1, 2));
        let made_anew = loop_joining_what_goes_round(made, true);
        assert_eq!(at_entry(&made_anew, 4, 5), Some(Spot::Register(made)));
    }
}

/// `v0` is defined in `G0`. The loop in block 1 reads it in each bank of
/// `reads`, and the code after the loop in each bank of `after`. With
/// `calls`, the loop overwrites every float register.
fn loop_reading_an_integer(reads: &[RegSet], after: &[RegSet], calls: bool) -> Code<Reg> {
    let mut code = code(2);
    let made = [spec(GP, Constraint::Fixed(Reg::G0))];
    inst(&mut code, Some(0), &[], &made, RegSet::EMPTY);
    let condition = [spec(GP, Constraint::Any)];
    inst(&mut code, Some(1), &[], &condition, RegSet::EMPTY);
    block(&mut code, &[], 0, 2, jump(1, Range::EMPTY));
    for &bank in reads {
        let read = [spec(bank, Constraint::Any)];
        inst(&mut code, None, &[0], &read, RegSet::EMPTY);
    }
    if calls {
        inst(&mut code, None, &[], &[], FP);
    }
    let end = code.order.len();
    let targets = [(1, Range::EMPTY), (2, Range::EMPTY)];
    block(&mut code, &[], 2, end, branch(1, GP, targets));
    for &bank in after {
        let read = [spec(bank, Constraint::Any)];
        inst(&mut code, None, &[0], &read, RegSet::EMPTY);
    }
    let last = code.order.len();
    block(&mut code, &[], end, last, Terminator::Halt);
    code
}

/// The value would otherwise be copied to the other bank and back on every
/// iteration.
#[test]
fn a_loop_starts_with_a_value_in_the_bank_that_reads_it() {
    let bank = |reads: &[RegSet], after: &[RegSet], calls| {
        let kept = at_entry(&loop_reading_an_integer(reads, after, calls), 1, 0);
        let Some(Spot::Register(reg)) = kept else {
            panic!("{kept:?}");
        };
        if FP.contains(reg) { FP } else { GP }
    };
    assert_eq!(bank(&[FP, FP], &[], false), FP);
    assert_eq!(bank(&[FP], &[GP], false), FP, "read in the other after it");
    assert_eq!(bank(&[FP, GP], &[], false), GP, "read in both");
    assert_eq!(
        bank(&[FP], &[], true),
        GP,
        "no float register lasts a round"
    );
}
