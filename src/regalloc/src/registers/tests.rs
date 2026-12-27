use barb::index::{Pool, Range};

use super::called::Called;
use super::distance::{self, Distances};
use super::order::Ordering;
use super::preferences::{Preferences, find_hazards};
use super::spills::Write;
use super::states::{Spot, States};
use super::*;
use crate::parallel_copy::Place;
use crate::{FrameSlot, FunctionId, RegSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Two {
    A,
    B,
    Scratch,
}

impl Register for Two {
    fn number(self) -> u8 {
        match self {
            Self::A => 0,
            Self::B => 1,
            Self::Scratch => 2,
        }
    }
}

const ANY: OperandSpec<Two> = OperandSpec {
    constraint: Constraint::Any,
    allowed: RegSet::ALL,
};

#[test]
fn last_use_of_repeated_operand_frees_register_for_result() {
    let mut code = defines_then_reads(0, &[]);
    code.blocks = Pool::default();
    code.values = 3;
    code.registers = vec![Two::A];
    let x = VReg::at(0);
    append(&mut code, &[], Some(x));
    append(&mut code, &[x, x], Some(VReg::at(1)));
    append(&mut code, &[], Some(VReg::at(2)));
    close(&mut code, 0, Terminator::Halt);
    let (_, allocation) = allocate(&code).unwrap();
    assert!(allocation.transitions().is_empty());
    assert_eq!(allocation.results, vec![Some(Place::Register(Two::A)); 3]);
}

pub(super) fn under_pressure(count: usize) -> Code<Two> {
    let reads: Vec<_> = (0..count).rev().collect();
    defines_then_reads(count, &reads)
}

#[expect(
    clippy::too_many_lines,
    reason = "one straight-line function built by hand"
)]
pub(super) fn defines_then_reads(count: usize, reads: &[usize]) -> Code<Two> {
    let mut code = Code {
        values: count,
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
        registers: vec![Two::A, Two::B],
        copy_scratch: Two::Scratch,
        deferred: Vec::new(),
        rounds: Vec::new(),
    };
    let push_instruction = |code: &mut Code<Two>, operands: &[VReg], result: Option<VReg>| {
        let start = code.operands.len();
        code.operands.extend_from_slice(operands);
        let specs = code.specs.len();
        let count = usize::from(result.is_some()) + operands.len();
        code.specs.extend((0..count).map(|_| ANY));
        let id = code.instructions.push(Inst {
            operands: Range::of(start, operands.len()),
            result,
            specs: Range::of(specs, count),
            scratch: RegSet::EMPTY,
            clobbers: RegSet::EMPTY,
            calls: None,
        });
        code.order.push(id);
    };
    for at in 0..count {
        push_instruction(&mut code, &[], Some(VReg::at(at)));
    }
    for &at in reads {
        push_instruction(&mut code, &[VReg::at(at)], None);
    }
    code.blocks.push(Block {
        owner: FunctionId::at(0),
        params: Range::EMPTY,
        instructions: Range::of(0, code.order.len()),
        terminator: Terminator::Halt,
    });
    code
}

/// Block 0 passes `v0` to the parameter `v1` of block 1. It ends with a jump,
/// or with a branch whose sides both lead to block 1.
fn passes_v0(branches: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 3;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(2)));
    let args = Range::of(code.operands.len(), 1);
    code.operands.push(VReg::at(0));
    let target = BlockId::at(1);
    let terminator = if branches {
        Terminator::Branch {
            condition: VReg::at(2),
            allowed: RegSet::ALL,
            then_target: target,
            then_args: args,
            else_target: target,
            else_args: args,
        }
    } else {
        Terminator::Jump { target, args }
    };
    close(&mut code, 0, terminator);
    let start = code.order.len();
    append(&mut code, &[VReg::at(1)], None);
    close(&mut code, start, Terminator::Halt);
    code.block_params.push(VReg::at(1));
    code.block_param_specs.push(ANY);
    code.blocks[target].params = Range::of(0, 1);
    code
}

#[test]
fn edges_pass_a_value_for_each_parameter() {
    let mut code = passes_v0(false);
    allocate(&code).unwrap();
    code.blocks[BlockId::at(0)].terminator = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    let error = allocate(&code).unwrap_err();
    assert!(error.contains("wrong number of values"), "{error}");
}

/// Edge moves are looked up by the two blocks, so both edges must need the
/// same ones.
#[test]
fn edges_between_two_blocks_pass_the_same_values() {
    let mut code = passes_v0(true);
    allocate(&code).unwrap();
    let other = Range::of(code.operands.len(), 1);
    code.operands.push(VReg::at(2));
    if let Terminator::Branch { else_args, .. } = &mut code.blocks[BlockId::at(0)].terminator {
        *else_args = other;
    }
    let error = allocate(&code).unwrap_err();
    assert!(error.contains("different values"), "{error}");
}

#[test]
fn no_edge_leads_to_a_functions_entry() {
    let mut code = defines_then_reads(1, &[0]);
    code.blocks[BlockId::at(0)].terminator = Terminator::Jump {
        target: BlockId::at(0),
        args: Range::EMPTY,
    };
    let error = allocate(&code).unwrap_err();
    assert!(error.contains("function's entry"), "{error}");
}

#[test]
fn values_are_written_before_they_are_read() {
    let mut code = defines_then_reads(1, &[0]);
    code.order.reverse();
    let error = allocate(&code).unwrap_err();
    assert!(error.contains("v0 is read before"), "{error}");
}

#[test]
fn a_return_has_each_value_once() {
    let returning = |values: [usize; 2]| {
        let mut code = defines_then_reads(2, &[]);
        let start = code.operands.len();
        code.operands.extend(values.map(VReg::at));
        code.blocks[BlockId::at(0)].terminator = Terminator::Return {
            values: Range::of(start, 2),
            registers: &[Two::A, Two::B],
            becomes: None,
        };
        allocate(&code).map(|_| ())
    };
    returning([1, 0]).unwrap();
    let error = returning([0, 0]).unwrap_err();
    assert!(error.contains("one value in two registers"), "{error}");
}

/// `A` is a scratch register of the instruction and `v0` is read again later.
/// The result must be in `B`.
#[test]
fn value_copied_for_a_tie_leaves_a_scratch_register() {
    let mut code = defines_then_reads(1, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
    code.specs.last_mut().unwrap().constraint = Constraint::Tied;
    let tied = *code.order.last().unwrap();
    code.instructions[tied].scratch = RegSet::just(Two::A);
    append(&mut code, &[VReg::at(1)], None);
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, 0, Terminator::Halt);
    let (_, allocation) = allocate(&code).unwrap();
    assert_eq!(
        allocation.results[tied.index()],
        Some(Place::Register(Two::B))
    );
}

#[test]
fn every_instruction_needs_a_block() {
    let mut code = defines_then_reads(1, &[0]);
    code.blocks[BlockId::at(0)].instructions = Range::of(0, 1);
    assert!(
        allocate(&code)
            .unwrap_err()
            .contains("i1 belongs to no block")
    );
}

#[test]
fn only_a_last_read_passes_the_results_clobbers_back() {
    for read_again in [false, true] {
        let mut code = defines_then_reads(1, &[]);
        code.values = 2;
        let x = VReg::at(0);
        let y = VReg::at(1);
        append(&mut code, &[x], Some(y));
        code.specs.last_mut().unwrap().constraint = Constraint::Tied;
        if read_again {
            append(&mut code, &[x], None);
        }
        append(&mut code, &[], None);
        code.instructions[*code.order.last().unwrap()].clobbers = RegSet::just(Two::A);
        append(&mut code, &[y], None);
        code.specs.last_mut().unwrap().constraint = Constraint::Fixed(Two::B);
        code.blocks[BlockId::at(0)].instructions = Range::of(0, code.order.len());

        let flow = Flow::new(&code);
        let live = Liveness::build(&code, &flow).unwrap();
        let input = Input {
            code: &code,
            flow: &flow,
            liveness: &live,
        };
        let hints = Preferences::new(&code);
        assert_eq!(hints.registers[x.index()], Some(Two::B));
        let mut hazards = [RegSet::EMPTY; 2];
        let owner = FunctionId::at(0);
        find_hazards(input, &mut Called::new(&code), owner, &mut hazards);
        assert_eq!(hazards[x.index()].contains(Two::A), !read_again);
    }
}

#[test]
fn live_out_stops_at_the_definition() {
    let mut code = defines_then_reads(1, &[0]);
    let define = BlockId::at(0);
    let read = code.blocks.push(Block {
        instructions: Range::of(1, 1),
        ..code.blocks[define]
    });
    code.blocks[define].instructions = Range::of(0, 1);
    code.blocks[define].terminator = Terminator::Jump {
        target: read,
        args: Range::EMPTY,
    };

    let out = Flow::new(&code).live_out(&code);
    assert_eq!(out[define.index()], [VReg::at(0)]);
    assert!(out[read.index()].is_empty());
}

#[test]
fn repeated_reads_propagate_once_in_value_order() {
    let mut code = defines_then_reads(3, &[2, 0, 2, 1]);
    let entry = BlockId::at(0);
    let read = code.blocks.push(Block {
        instructions: Range::of(3, 4),
        ..code.blocks[entry]
    });
    let middle = code.blocks.push(Block {
        instructions: Range::EMPTY,
        terminator: Terminator::Jump {
            target: read,
            args: Range::EMPTY,
        },
        ..code.blocks[entry]
    });
    code.blocks[entry].instructions = Range::of(0, 3);
    code.blocks[entry].terminator = Terminator::Jump {
        target: middle,
        args: Range::EMPTY,
    };

    let out = Flow::new(&code).live_out(&code);
    let expected = [VReg::at(0), VReg::at(1), VReg::at(2)];
    assert_eq!(out[entry.index()], expected);
    assert_eq!(out[middle.index()], expected);
    assert!(out[read.index()].is_empty());
}

#[test]
fn unreachable_self_loop_propagates_liveness() {
    let mut code = defines_then_reads(1, &[0]);
    let entry = BlockId::at(0);
    code.blocks[entry].instructions = Range::EMPTY;
    let define = BlockId::at(1);
    let read = BlockId::at(2);
    code.blocks.push(Block {
        instructions: Range::of(0, 1),
        terminator: Terminator::Jump {
            target: read,
            args: Range::EMPTY,
        },
        ..code.blocks[entry]
    });
    code.blocks.push(Block {
        instructions: Range::of(1, 1),
        terminator: Terminator::Jump {
            target: read,
            args: Range::EMPTY,
        },
        ..code.blocks[entry]
    });

    let out = Flow::new(&code).live_out(&code);
    assert!(out[entry.index()].is_empty());
    assert_eq!(out[define.index()], [VReg::at(0)]);
    assert_eq!(out[read.index()], [VReg::at(0)]);
}

fn spilled(liveness: &Liveness, states: &States<Two>, value: usize) -> bool {
    (0..liveness.points()).any(|at| {
        matches!(
            states.location(liveness, Point(u32::try_from(at).unwrap()), VReg::at(value)),
            Some(Spot::Memory)
        )
    })
}

#[test]
fn spills_only_under_register_pressure() {
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&under_pressure(5)).unwrap();
    assert!((0..5).any(|value| spilled(&liveness, &states, value)));
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&under_pressure(2)).unwrap();
    assert!(!(0..2).any(|value| spilled(&liveness, &states, value)));
}

#[test]
fn spills_value_read_furthest_ahead() {
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&defines_then_reads(3, &[1, 2, 0])).unwrap();
    let spilled = |value: usize| spilled(&liveness, &states, value);
    assert!(spilled(0));
    assert!(!spilled(1));
}

#[test]
fn single_spill_stores_at_eviction() {
    let code = defines_then_reads(3, &[1, 2, 0]);
    let Recorded {
        liveness,
        allocation,
        states,
    } = allocate_recording(&code).unwrap();
    assert!(spilled(&liveness, &states, 0));
    assert!(
        allocation.stores.all().is_empty(),
        "{:?}",
        allocation.stores.all()
    );
    let written = allocation
        .transitions()
        .iter()
        .filter(|transition| {
            transition.value == VReg::at(0)
                && matches!(transition.from, Place::Register(_))
                && matches!(transition.to, Place::Frame(_))
        })
        .count();
    assert_eq!(written, 1, "{:?}", allocation.transitions());
}

fn append(code: &mut Code<Two>, operands: &[VReg], result: Option<VReg>) {
    let start = code.operands.len();
    code.operands.extend_from_slice(operands);
    let specs = code.specs.len();
    let count = usize::from(result.is_some()) + operands.len();
    code.specs.extend((0..count).map(|_| ANY));
    let id = code.instructions.push(Inst {
        operands: Range::of(start, operands.len()),
        result,
        specs: Range::of(specs, count),
        scratch: RegSet::EMPTY,
        clobbers: RegSet::EMPTY,
        calls: None,
    });
    code.order.push(id);
}

fn close(code: &mut Code<Two>, from: usize, terminator: Terminator<Two>) {
    code.blocks.push(Block {
        owner: FunctionId::at(0),
        params: Range::EMPTY,
        instructions: Range::of(from, code.order.len() - from),
        terminator,
    });
}

/// Two groups of instructions each define three values and read them back, so
/// each group spills its first value. With `again`, the first group's value
/// is read again at the end.
fn two_rounds(again: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 6;
    code.blocks = Pool::default();
    for round in [0, 3] {
        for at in round..round + 3 {
            append(&mut code, &[], Some(VReg::at(at)));
        }
        for at in (round..round + 3).rev() {
            append(&mut code, &[VReg::at(at)], None);
        }
    }
    if again {
        append(&mut code, &[VReg::at(0)], None);
    }
    close(&mut code, 0, Terminator::Halt);
    code
}

#[test]
fn many_disjoint_spills_need_only_one_slot() {
    let mut code = defines_then_reads(0, &[]);
    code.blocks = Pool::default();
    code.values = 3 * 257;
    for first in (0..code.values).step_by(3) {
        let group = first..first + 3;
        for at in group.clone() {
            append(&mut code, &[], Some(VReg::at(at)));
        }
        for at in group.rev() {
            append(&mut code, &[VReg::at(at)], None);
        }
    }
    close(&mut code, 0, Terminator::Halt);
    let (_, allocation) = allocate(&code).unwrap();
    // One spill slot and the slot reserved for breaking cycles.
    assert_eq!(allocation.slots(FunctionId::at(0)), 2);
}

#[test]
fn values_spilled_apart_share_a_slot() {
    // The count includes slot zero, which is for breaking cycles.
    for (again, slots) in [(false, 2), (true, 3)] {
        let (_, allocation) = allocate(&two_rounds(again)).unwrap();
        assert_eq!(allocation.slots(FunctionId::at(0)), slots, "{again}");
    }
}

/// `v0` is read once, at the end. `v3` is read after each of two groups that
/// need every register.
fn read_late_and_often() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 8;
    code.blocks = Pool::default();
    for at in 0..3 {
        append(&mut code, &[], Some(VReg::at(at)));
    }
    append(&mut code, &[VReg::at(2)], None);
    append(&mut code, &[VReg::at(1)], None);
    append(&mut code, &[], Some(VReg::at(3)));
    for round in [4, 6] {
        append(&mut code, &[], Some(VReg::at(round)));
        append(&mut code, &[], Some(VReg::at(round + 1)));
        append(&mut code, &[VReg::at(round + 1)], None);
        append(&mut code, &[VReg::at(round)], None);
        append(&mut code, &[VReg::at(3)], None);
    }
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, 0, Terminator::Halt);
    code
}

#[test]
fn slot_used_most_is_numbered_first() {
    let (_, allocation) = allocate(&read_late_and_often()).unwrap();
    let slot = |value: usize| {
        let transitions = allocation.transitions().iter();
        let mut moved = transitions.filter(|transition| transition.value == VReg::at(value));
        moved.find_map(|transition| match (transition.from, transition.to) {
            (Place::Frame(slot), _) | (_, Place::Frame(slot)) => Some(slot),
            _ => None,
        })
    };
    assert_eq!(
        [slot(3), slot(0)],
        [1, 2].map(|at| Some(FrameSlot::at(at))),
        "{:?}",
        allocation.transitions()
    );
}

fn value_live_across_loop() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    let jump = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump);
    let body = code.order.len();
    append(&mut code, &[VReg::at(1)], Some(VReg::at(2)));
    append(&mut code, &[VReg::at(2), VReg::at(1)], Some(VReg::at(3)));
    let loop_back = Terminator::Branch {
        condition: VReg::at(3),
        allowed: RegSet::ALL,
        then_target: BlockId::at(1),
        then_args: Range::EMPTY,
        else_target: BlockId::at(2),
        else_args: Range::EMPTY,
    };
    close(&mut code, body, loop_back);
    let after = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, after, Terminator::Halt);
    code
}

#[test]
fn repeated_operands_advance_to_the_next_instruction() {
    let mut code = defines_then_reads(1, &[]);
    let value = VReg::at(0);
    code.blocks = Pool::default();
    append(&mut code, &[value, value], None);
    append(&mut code, &[value], None);
    close(&mut code, 0, Terminator::Halt);

    let flow = Flow::new(&code);
    let live = Liveness::build(&code, &flow).unwrap();
    let mut distances = Distances::new(&code, &live, &flow);
    let block = &live.blocks[0];
    distances.enter(&code, &live, block);
    let first = &block.instructions[1];
    assert_eq!(distances.next(first.early, value), 0);
    distances.consumed(&[value, value]);
    assert_eq!(distances.next(first.late, value), 1);
    assert!(distances.needed(value));
    distances.consumed(&[value]);
    assert_eq!(distances.next(block.terminator, value), distance::NEVER);
    assert!(!distances.needed(value));
}

#[test]
fn next_read_at_loop_end_distinguishes_back_edge_from_exit() {
    let code = value_live_across_loop();
    let flow = Flow::new(&code);
    let liveness = Liveness::build(&code, &flow).unwrap();
    let mut distances = Distances::new(&code, &liveness, &flow);
    let body = &liveness.blocks[1];
    distances.enter(&code, &liveness, body);
    for points in &body.instructions {
        distances.consumed(&code.operands[code.instructions[points.instruction].operands.range()]);
    }
    let next = |value| distances.next(body.terminator, value);
    // Both successors read a value in their first instruction.
    assert_eq!(next(VReg::at(1)), 2);
    assert_eq!(next(VReg::at(0)), distance::LOOP_EXIT_COST + 2);
    assert_eq!(next(VReg::at(3)), 0);
}

/// With `v0` in memory, the loop's own values get both registers, so the loop
/// reloads nothing.
#[test]
fn loop_head_spills_values_unread_in_loop() {
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&value_live_across_loop()).unwrap();
    let head = liveness.blocks[1].entry;
    assert!(matches!(
        states.location(&liveness, head, VReg::at(0)),
        Some(Spot::Memory)
    ));
    assert!(matches!(
        states.location(&liveness, head, VReg::at(1)),
        Some(Spot::Register(_))
    ));
}

/// A call leaves `v0` and `v1` in memory. `v0` is read again before a loop
/// that only reads `v1` and its own values.
fn loop_reading_from_memory() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    call(&mut code);
    append(&mut code, &[VReg::at(0)], None);
    let jump = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump);
    let body = code.order.len();
    append(&mut code, &[VReg::at(1)], Some(VReg::at(2)));
    append(&mut code, &[VReg::at(2), VReg::at(1)], Some(VReg::at(3)));
    let loop_back = Terminator::Branch {
        condition: VReg::at(3),
        allowed: RegSet::ALL,
        then_target: BlockId::at(1),
        then_args: Range::EMPTY,
        else_target: BlockId::at(2),
        else_args: Range::EMPTY,
    };
    close(&mut code, body, loop_back);
    let after = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, after, Terminator::Halt);
    code
}

/// `v1` is in memory and the loop reads it, so it needs a register. `v0`
/// should be spilled at the loop's head, so that it isn't spilled on every
/// iteration.
#[test]
fn value_read_in_loop_from_memory_needs_room() {
    let Recorded {
        liveness,
        allocation,
        states,
    } = allocate_recording(&loop_reading_from_memory()).unwrap();
    let head = liveness.blocks[1].entry;
    assert!(matches!(
        states.location(&liveness, head, VReg::at(0)),
        Some(Spot::Memory)
    ));
    let reloaded_in_loop = allocation.transitions().iter().any(|transition| {
        transition.value == VReg::at(0) && liveness.block_at(transition.at).index() == 1
    });
    assert!(!reloaded_in_loop, "{:?}", allocation.transitions());
}

/// A call leaves `v0` in memory. The loop in block 1 reads it first on every
/// iteration and has a register to spare.
fn loop_reading_spilled(rounds: Rounds) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    call(&mut code);
    let jump = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump);
    let body = code.order.len();
    append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
    let loop_back = Terminator::Branch {
        condition: VReg::at(1),
        allowed: RegSet::ALL,
        then_target: BlockId::at(1),
        then_args: Range::EMPTY,
        else_target: BlockId::at(2),
        else_args: Range::EMPTY,
    };
    close(&mut code, body, loop_back);
    let after = code.order.len();
    close(&mut code, after, Terminator::Halt);
    code.rounds = vec![Rounds::Few, rounds, Rounds::Few];
    code
}

#[test]
fn loop_of_many_rounds_loads_on_entry() {
    for (rounds, loaded) in [(Rounds::Many, true), (Rounds::Few, false)] {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&loop_reading_spilled(rounds)).unwrap();
        let head = liveness.blocks[1].entry;
        let at_head = states.location(&liveness, head, VReg::at(0));
        assert_eq!(
            matches!(at_head, Some(Spot::Register(_))),
            loaded,
            "{rounds:?}"
        );
    }
}

/// Block 2 follows block 1 and block 3, which has a higher number. It passes
/// `v0` to a call that overwrites `B`.
fn join_before_its_arm(read_again: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(1)));
    append(&mut code, &[], Some(VReg::at(0)));
    close(&mut code, 0, branch_on_v1(1, 3));
    let start = code.order.len();
    close(&mut code, start, jump(2));
    append(&mut code, &[VReg::at(0)], None);
    let id = *code.order.last().expect("the call");
    code.instructions[id].clobbers = RegSet::just(Two::B);
    if read_again {
        append(&mut code, &[VReg::at(0)], None);
    }
    close(&mut code, start, Terminator::Halt);
    let start = code.order.len();
    close(&mut code, start, jump(2));
    code
}

/// Block 2 keeps `v0` where block 1 leaves it, even if `v0` is read again
/// after the call.
#[test]
fn join_keeps_a_value_read_by_its_call() {
    for read_again in [false, true] {
        let code = join_before_its_arm(read_again);
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&code).unwrap();
        let left = states.location(&liveness, liveness.blocks[1].terminator, VReg::at(0));
        let joined = states.location(&liveness, liveness.blocks[2].entry, VReg::at(0));
        assert_eq!(joined, left, "read again {read_again}");
    }
}

/// The entry has the parameter `v0`. It is returned in `B`, or if `returned`
/// is false, read by an instruction that allows any register.
fn parameter_returned(returned: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 1;
    code.blocks = Pool::default();
    code.block_params.push(VReg::at(0));
    code.block_param_specs.push(ANY);
    let terminator = if returned {
        code.operands.push(VReg::at(0));
        Terminator::Return {
            values: Range::of(code.operands.len() - 1, 1),
            registers: &[Two::B],
            becomes: None,
        }
    } else {
        append(&mut code, &[VReg::at(0)], None);
        Terminator::Halt
    };
    close(&mut code, 0, terminator);
    code.blocks[BlockId::at(0)].params = Range::of(0, 1);
    code
}

#[test]
fn parameter_starts_in_the_register_it_is_returned_in() {
    for (returned, expected) in [(true, Two::B), (false, Two::A)] {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&parameter_returned(returned)).unwrap();
        let entry = liveness.blocks[0].entry;
        let location = states.location(&liveness, entry, VReg::at(0));
        assert_eq!(location, Some(Spot::Register(expected)), "{returned}");
    }
}

/// `v0` is defined before a loop and read at the end of the block after it.
/// That block first defines and reads two other values, which leaves no
/// register for `v0`. `exit` is where the block is laid out.
fn spilled_after_loop(exit: Exit) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    let (after, end) = match exit {
        Exit::WithinLoop => (2, 3),
        Exit::PastLoop => (3, 2),
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump(1));
    let head = code.order.len();
    close(&mut code, head, branch_on_v1(after, end));
    for block in [2, 3] {
        let start = code.order.len();
        if block == after {
            append(&mut code, &[], Some(VReg::at(2)));
            append(&mut code, &[], Some(VReg::at(3)));
            append(&mut code, &[VReg::at(2)], None);
            append(&mut code, &[VReg::at(3)], None);
            append(&mut code, &[VReg::at(0)], None);
            close(&mut code, start, Terminator::Halt);
        } else {
            append(&mut code, &[VReg::at(1)], None);
            close(&mut code, start, jump(1));
        }
    }
    code
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exit {
    WithinLoop,
    PastLoop,
}

#[test]
fn value_spilled_after_a_loop_is_stored_where_spilled() {
    for exit in [Exit::WithinLoop, Exit::PastLoop] {
        let Recorded {
            liveness,
            allocation,
            states,
        } = allocate_recording(&spilled_after_loop(exit)).unwrap();
        assert!(spilled(&liveness, &states, 0), "{exit:?}");
        assert!(allocation.stores.all().is_empty(), "{exit:?}");
    }
}

/// `v0` is read after a loop and in it, but the loop has no register for it.
#[test]
fn value_spilled_in_a_loop_is_stored_where_defined() {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    let jump = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump);
    let body = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    append(&mut code, &[], Some(VReg::at(2)));
    append(&mut code, &[], Some(VReg::at(3)));
    append(&mut code, &[VReg::at(2)], None);
    append(&mut code, &[VReg::at(3)], None);
    close(&mut code, body, branch_on_v1(1, 2));
    let after = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, after, Terminator::Halt);
    let Recorded {
        liveness,
        allocation,
        ..
    } = allocate_recording(&code).unwrap();
    let defined = liveness.blocks[0].instructions[0].late;
    assert!(
        allocation
            .stores
            .all()
            .iter()
            .any(|store| store.at == defined)
    );
}

fn call(code: &mut Code<Two>) {
    append(code, &[], None);
    let id = *code.order.last().expect("the call");
    code.instructions[id].clobbers = RegSet::of(&[Two::A, Two::B]);
}

/// `v0` is live across a call of a second function. That function defines and
/// reads `values` values that are live at once, and with `calls_back` it
/// calls the first function.
fn call_of_another(values: usize, calls_back: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 1 + values;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    call(&mut code);
    let id = *code.order.last().unwrap();
    code.instructions[id].calls = Some(FunctionId::at(1));
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, 0, Terminator::Halt);
    let start = code.order.len();
    for at in 1..=values {
        append(&mut code, &[], Some(VReg::at(at)));
    }
    for at in 1..=values {
        append(&mut code, &[VReg::at(at)], None);
    }
    if calls_back {
        call(&mut code);
        let id = *code.order.last().unwrap();
        code.instructions[id].calls = Some(FunctionId::at(0));
    }
    close(&mut code, start, Terminator::Halt);
    code.blocks[BlockId::at(1)].owner = FunctionId::at(1);
    code.functions.push(Function {
        source: FunctionId::at(1),
        entry: BlockId::at(1),
    });
    code
}

#[test]
fn value_waits_in_a_register_its_callee_never_writes() {
    for (values, calls_back, waits) in [(1, false, true), (2, false, false), (1, true, false)] {
        let code = call_of_another(values, calls_back);
        let (_, allocation) = allocate(&code).unwrap();
        assert_eq!(
            allocation.slots(FunctionId::at(0)) == 0,
            waits,
            "{values} {calls_back}"
        );
    }
}

/// The second function runs out of registers and the first spills
/// across the call. The callee is allocated first but emitted last.
#[test]
fn spill_moves_follow_layout_when_the_callee_comes_last() {
    let (live, allocation) = allocate(&call_of_another(3, false)).unwrap();
    let moves = allocation.transitions();
    assert!(moves.is_sorted_by_key(|item| item.at.index()));
    for block in &live.blocks {
        assert!(
            moves
                .iter()
                .any(|item| live.block_at(item.at) == block.block)
        );
    }
}

/// `v0` and `v1` are live across two branches in a row. One arm of each
/// contains a call, in blocks 1 and 4. With `crowded`, block 4 defines and
/// reads `v2` instead of calling.
fn two_calls_on_arms(rare: &[usize], crowded: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 3;
    code.blocks = Pool::default();
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    close(&mut code, 0, branch_on_v1(1, 2));
    for (calling, join) in [(1, 3), (4, 5)] {
        let start = code.order.len();
        if crowded && calling == 4 {
            append(&mut code, &[], Some(VReg::at(2)));
            append(&mut code, &[VReg::at(2)], None);
        } else {
            call(&mut code);
        }
        close(&mut code, start, jump(join));
        if calling == 1 {
            let start = code.order.len();
            close(&mut code, start, jump(join));
            close(&mut code, start, branch_on_v1(4, 5));
        }
    }
    let end = code.order.len();
    append(&mut code, &[VReg::at(0), VReg::at(1)], None);
    close(&mut code, end, Terminator::Halt);
    code.deferred = (0..code.blocks.len())
        .map(|block| rare.contains(&block))
        .collect();
    code
}

/// The blocks that store `value` before it is spilled.
fn blocks_storing(recorded: &Recorded<Two>, value: usize) -> Vec<usize> {
    (recorded.allocation.stores.all().iter())
        .filter(|store| store.value == VReg::at(value))
        .map(|store| recorded.liveness.block_at(store.at).index())
        .collect()
}

#[test]
fn value_spilled_on_some_paths_is_stored_on_those() {
    for (rare, crowded) in [
        (&[][..], false),
        (&[1, 4], false),
        (&[][..], true),
        (&[1], true),
    ] {
        let recorded = allocate_recording(&two_calls_on_arms(rare, crowded)).unwrap();
        let stored = (0..2).map(|value| blocks_storing(&recorded, value));
        assert!(
            stored.clone().any(|blocks| blocks == [1, 4]),
            "{rare:?} {crowded}"
        );
        assert!(
            stored.clone().all(|blocks| !blocks.contains(&0)),
            "{rare:?} {crowded}"
        );
    }
}

/// A branch skips block 1 or goes through it. Block 1 enters a loop that has
/// no register for `v0`.
#[test]
fn value_spilled_in_a_loop_on_one_arm_is_stored_before_the_loop() {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    close(&mut code, 0, branch_on_v1(1, 3));
    let before = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, before, jump(2));
    let body = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    append(&mut code, &[], Some(VReg::at(2)));
    append(&mut code, &[], Some(VReg::at(3)));
    append(&mut code, &[VReg::at(2)], None);
    append(&mut code, &[VReg::at(3)], None);
    close(&mut code, body, branch_on_v1(2, 3));
    let after = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, after, Terminator::Halt);
    let recorded = allocate_recording(&code).unwrap();
    assert_eq!(blocks_storing(&recorded, 0), [1]);
}

/// `v0` and `v1` are live across a branch with a call on each arm.
fn calls_on_both_arms() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    let jump = Terminator::Jump {
        target: BlockId::at(3),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    close(&mut code, 0, branch_on_v1(1, 2));
    for _ in 0..2 {
        let start = code.order.len();
        call(&mut code);
        close(&mut code, start, jump);
    }
    let end = code.order.len();
    append(&mut code, &[VReg::at(0), VReg::at(1)], None);
    close(&mut code, end, Terminator::Halt);
    code
}

#[test]
fn value_spilled_on_every_path_is_stored_where_defined() {
    let recorded = allocate_recording(&calls_on_both_arms()).unwrap();
    for value in 0..2 {
        assert_eq!(blocks_storing(&recorded, value), [0]);
    }
}

/// Allocates `code`, changes its stores and edge moves with `spoil`, and
/// returns the checker's result.
fn checked_without(
    code: &Code<Two>,
    spoil: impl FnOnce(&mut Vec<Write<Two>>, &mut Vec<EdgeMoves<Two>>),
) -> Result<(), String> {
    let flow = Flow::new(code);
    let liveness = Liveness::build(code, &flow)?;
    let input = Input {
        code,
        flow: &flow,
        liveness: &liveness,
    };
    let scanned = scan::scan(input)?;
    let mut stores = spills::place_stores(input, &scanned);
    let shared = slots::share(input, &scanned.spilled);
    let mut edges = edges::plan(input, &scanned.states, &stores, &shared.slots)?;
    spoil(&mut stores.writes, &mut edges);
    let Ordered {
        slots,
        edges,
        frames,
    } = shared.put_in_order(input, &scanned, &stores, edges);
    let allocation = allocation::assemble(input, &scanned, &stores, &slots, edges, frames);
    verify::verify(input, &scanned, &slots, &allocation)
}

#[test]
fn checker_rejects_a_value_that_nothing_put_in_its_place() {
    let code = two_calls_on_arms(&[], true);
    checked_without(&code, |_, _| {}).unwrap();
    let error = checked_without(&code, |writes, _| {
        assert!(!writes.is_empty());
        writes.clear();
    })
    .unwrap_err();
    assert!(error.contains("rather than"), "{error}");
    let error = checked_without(&code, |_, edges| {
        assert!(edges.iter().any(|edge| !edge.moves.is_empty()));
        for edge in edges {
            edge.moves.clear();
        }
    })
    .unwrap_err();
    assert!(error.contains("rather than"), "{error}");
}

/// Block 2 follows the loop of blocks 1 and 3, and calls a function that
/// overwrites both registers. The loop has a register for `v0`.
#[test]
fn block_numbered_within_a_loop_is_not_part_of_it() {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    let jump = Terminator::Jump {
        target: BlockId::at(1),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    close(&mut code, 0, jump);
    let start = code.order.len();
    close(&mut code, start, branch_on_v1(3, 2));
    call(&mut code);
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, start, Terminator::Halt);
    let end = code.order.len();
    close(&mut code, end, jump);
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&code).unwrap();
    let head = states.entering(&liveness, BlockId::at(1));
    assert!(matches!(head.spot(VReg::at(0)), Some(Spot::Register(_))));
}

/// `v0` arrives in `A` and becomes the parameter `v1` of the loop in block 1.
/// The loop reads `v2` in `A`. It reads `v1` after that if `is_live_across`,
/// and before it otherwise.
fn loop_reading_in_a(is_live_across: bool) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 4;
    code.blocks = Pool::default();
    let [v0, v1, v2, v3] = [0, 1, 2, 3].map(VReg::at);
    append(&mut code, &[], Some(v0));
    code.specs.last_mut().unwrap().constraint = Constraint::Fixed(Two::A);
    let pass = |code: &mut Code<Two>, value| {
        code.operands.push(value);
        Range::of(code.operands.len() - 1, 1)
    };
    let args = pass(&mut code, v0);
    let head = BlockId::at(1);
    close(&mut code, 0, Terminator::Jump { target: head, args });
    let start = code.order.len();
    let (before, after): (&[_], &[_]) = if is_live_across {
        (&[], &[v1])
    } else {
        (&[v1], &[])
    };
    append(&mut code, before, Some(v2));
    append(&mut code, &[v2], None);
    code.specs.last_mut().unwrap().constraint = Constraint::Fixed(Two::A);
    append(&mut code, after, Some(v3));
    let again = pass(&mut code, v3);
    let repeat = Terminator::Branch {
        condition: v3,
        allowed: RegSet::ALL,
        then_target: head,
        then_args: again,
        else_target: BlockId::at(2),
        else_args: Range::EMPTY,
    };
    close(&mut code, start, repeat);
    let end = code.order.len();
    close(&mut code, end, Terminator::Halt);
    code.block_params.push(v1);
    code.block_param_specs.push(ANY);
    code.blocks[head].params = Range::of(0, 1);
    code
}

#[test]
fn loop_parameter_leaves_a_register_that_another_value_is_read_in() {
    for (is_live_across, reg) in [(true, Two::B), (false, Two::A)] {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&loop_reading_in_a(is_live_across)).unwrap();
        let head = states.entering(&liveness, BlockId::at(1));
        assert_eq!(
            head.spot(VReg::at(1)),
            Some(Spot::Register(reg)),
            "{is_live_across}"
        );
    }
}

/// `v0 = call; v1 = result; v2 = result`, once with the results right after
/// the call and once with another instruction between them. `v1` is in `A` and
/// `v2` in `B`, so `B` must stay free while `v1` is named, but only if `v2`
/// comes from the same call.
#[test]
fn call_results_wait_in_their_registers() {
    for is_split in [false, true] {
        let mut code = defines_then_reads(1, &[]);
        let mut results = Vec::new();
        for (at, reg) in [Two::A, Two::B].into_iter().enumerate() {
            if is_split {
                append(&mut code, &[], None);
            }
            append(&mut code, &[], Some(VReg::at(at + 1)));
            code.specs.last_mut().unwrap().constraint = Constraint::Fixed(reg);
            results.push(*code.order.last().unwrap());
        }
        code.reserve_call_results(|id| results.contains(&id));
        let first = if is_split {
            RegSet::just(Two::A)
        } else {
            RegSet::of(&[Two::A, Two::B])
        };
        assert_eq!(code.instructions[results[0]].scratch, first);
        assert_eq!(code.instructions[results[1]].scratch, RegSet::just(Two::B));
    }
}

/// One instruction reads `v0` in any register and `v1` in `A`, so `v0` is
/// defined in `B`.
#[test]
fn operand_avoids_the_fixed_register_of_another() {
    let mut code = defines_then_reads(2, &[]);
    append(&mut code, &[VReg::at(0), VReg::at(1)], None);
    code.specs.last_mut().unwrap().constraint = Constraint::Fixed(Two::A);
    code.blocks[BlockId::at(0)].instructions = Range::of(0, code.order.len());
    let (_, allocation) = allocate(&code).unwrap();
    assert_eq!(allocation.results[0], Some(Place::Register(Two::B)));
    assert!(allocation.transitions().is_empty());
}

fn exit_laid_out_first() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 3;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(1)));
    append(&mut code, &[], Some(VReg::at(0)));
    let into = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    close(&mut code, 0, into(2));
    let out = code.order.len();
    append(&mut code, &[VReg::at(1), VReg::at(0)], None);
    close(&mut code, out, Terminator::Halt);
    let head = code.order.len();
    append(&mut code, &[VReg::at(1)], Some(VReg::at(2)));
    close(&mut code, head, into(3));
    let loop_back = Terminator::Branch {
        condition: VReg::at(2),
        allowed: RegSet::ALL,
        then_target: BlockId::at(2),
        then_args: Range::EMPTY,
        else_target: BlockId::at(1),
        else_args: Range::EMPTY,
    };
    let end = code.order.len();
    close(&mut code, end, loop_back);
    code
}

/// The exit starts with each value where the block before it leaves it, so
/// the edge out of the loop has no moves.
#[test]
fn exit_before_loop_allocated_after_predecessor() {
    let code = exit_laid_out_first();
    let flow = Flow::new(&code);
    let mut order = Ordering::new(&flow);
    let order = order.blocks(FunctionId::at(0), &[false; 4]);
    assert_eq!(order, [0, 2, 3, 1].map(BlockId::at));
    let Recorded { allocation, .. } = allocate_recording(&code).unwrap();
    let out = allocation
        .edge_moves
        .iter()
        .find(|edge| edge.target == BlockId::at(1))
        .expect("the exit");
    assert!(out.moves.is_empty(), "{:?}", out.moves);
}

#[test]
fn scheduling_distinct_functions_reuses_the_wait_list() {
    let mut code = defines_then_reads(0, &[]);
    code.blocks = Pool::default();
    code.functions.clear();
    // The functions' blocks are interleaved. Both exits precede their
    // predecessors in layout order, and the second function is scanned first.
    for at in 0..6 {
        let owner = FunctionId::at(at % 2);
        if at < 2 {
            code.functions.push(Function {
                source: owner,
                entry: BlockId::at(at),
            });
        }
        let terminator = match at {
            2 | 3 => Terminator::Halt,
            _ => Terminator::Jump {
                target: BlockId::at(if at < 2 { at + 4 } else { at - 2 }),
                args: Range::EMPTY,
            },
        };
        close(&mut code, 0, terminator);
        code.blocks[BlockId::at(at)].owner = owner;
    }
    let flow = Flow::new(&code);
    let mut order = Ordering::new(&flow);
    for at in [1, 0] {
        let blocks = order.blocks(FunctionId::at(at), &[false; 6]);
        assert_eq!(blocks, [at, at + 4, at + 2].map(BlockId::at));
    }
}

fn rare_arm_first(shape: Shape) -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    close(&mut code, 0, jump(1));
    let head = code.order.len();
    close(&mut code, head, branch_on_v1(2, 4));
    let rare = code.order.len();
    close(&mut code, rare, jump(3));
    let join = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    let exit = if shape == Shape::Loop {
        branch_on_v1(1, 5)
    } else {
        jump(5)
    };
    close(&mut code, join, exit);
    let often = code.order.len();
    close(&mut code, often, jump(3));
    let end = code.order.len();
    append(&mut code, &[VReg::at(0), VReg::at(1)], None);
    close(&mut code, end, Terminator::Halt);
    code.deferred = vec![false, false, true, false, false, false];
    code
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Straight,
    Loop,
}

fn branch_on_v1(then_target: usize, else_target: usize) -> Terminator<Two> {
    Terminator::Branch {
        condition: VReg::at(1),
        allowed: RegSet::ALL,
        then_target: BlockId::at(then_target),
        then_args: Range::EMPTY,
        else_target: BlockId::at(else_target),
        else_args: Range::EMPTY,
    }
}

/// The join's first allocated predecessor rarely runs. The join waits for the
/// other predecessor, even though that one has a higher number.
#[test]
fn join_allocated_after_frequent_predecessor() {
    for shape in [Shape::Straight, Shape::Loop] {
        let code = rare_arm_first(shape);
        let flow = Flow::new(&code);
        let mut order = Ordering::new(&flow);
        let order = order.blocks(FunctionId::at(0), &code.deferred);
        assert_eq!(order, [0, 1, 2, 4, 3, 5].map(BlockId::at), "{shape:?}");
        let mut order = Ordering::new(&flow);
        let order = order.blocks(FunctionId::at(0), &[false; 6]);
        assert_eq!(order, [0, 1, 2, 3, 4, 5].map(BlockId::at), "{shape:?}");
        allocate_recording(&code).unwrap();
    }
}

fn loop_with_two_back_edges() -> Code<Two> {
    let mut code = defines_then_reads(0, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(0)));
    append(&mut code, &[], Some(VReg::at(1)));
    let jump = |target| Terminator::Jump {
        target: BlockId::at(target),
        args: Range::EMPTY,
    };
    close(&mut code, 0, jump(1));
    let head = code.order.len();
    close(&mut code, head, branch_on_v1(2, 3));
    let arm = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, arm, jump(1));
    let other = code.order.len();
    close(&mut code, other, branch_on_v1(1, 4));
    let after = code.order.len();
    append(&mut code, &[VReg::at(0)], None);
    close(&mut code, after, Terminator::Halt);
    code
}

/// Two blocks jump back to the same head. Neither edge leaves the loop, so
/// the head's distance to a read of `v0` doesn't include
/// [`distance::LOOP_EXIT_COST`].
#[test]
fn back_edges_sharing_head_form_one_loop() {
    let code = loop_with_two_back_edges();
    let flow = Flow::new(&code);
    let liveness = Liveness::build(&code, &flow).unwrap();
    let mut distances = Distances::new(&code, &liveness, &flow);
    let head = liveness.blocks[1].entry;
    distances.enter(&code, &liveness, &liveness.blocks[1]);
    let next = distances.next(head, VReg::at(0));
    assert!(next < distance::LOOP_EXIT_COST, "{next}");
}

/// `B` is free, but an instruction overwrites it before `v0` is read. `v0`
/// goes straight to memory, which is one move instead of two.
#[test]
fn evicted_value_avoids_clobbered_register() {
    let mut code = defines_then_reads(1, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    append(&mut code, &[], Some(VReg::at(1)));
    let fixed = code.specs.len() - 1;
    code.specs[fixed].constraint = Constraint::Fixed(Two::A);
    append(&mut code, &[], None);
    let clobbering = code.order[code.order.len() - 1];
    code.instructions[clobbering].clobbers = RegSet::just(Two::B);
    append(&mut code, &[VReg::at(0), VReg::at(1)], None);
    close(&mut code, 0, Terminator::Halt);
    let Recorded {
        liveness, states, ..
    } = allocate_recording(&code).unwrap();
    // `v0` is read in `B`, after the instruction that overwrites it.
    let overwritten = liveness.blocks[0].instructions[2].late.index();
    let in_b = (0..=overwritten).any(|at| {
        states.location(&liveness, Point(u32::try_from(at).unwrap()), VReg::at(0))
            == Some(Spot::Register(Two::B))
    });
    assert!(!in_b);
}

/// Allocates `v2 = v0 op v1` for a commutative `op`, followed by reads of
/// `v0` and `v2`, and of `v1` with `read_right_again`. Returns where the
/// result is and where `v1` was.
fn commuted(read_right_again: bool) -> (Allocation<Two>, Place<Two>, Place<Two>) {
    let mut code = defines_then_reads(2, &[]);
    code.values = 3;
    code.blocks = Pool::default();
    let [left, right, result] = [VReg::at(0), VReg::at(1), VReg::at(2)];
    append(&mut code, &[left, right], Some(result));
    let tied = code.specs.len() - 2;
    code.specs[tied].constraint = Constraint::Tied;
    code.specs[tied + 1].constraint = Constraint::Commutes;
    let operation = code.order.len() - 1;
    append(&mut code, &[left], None);
    if read_right_again {
        append(&mut code, &[right], None);
    }
    append(&mut code, &[result], None);
    close(&mut code, 0, Terminator::Halt);
    let (_, allocation) = allocate(&code).unwrap();
    let id = code.order[operation];
    let written = allocation.results[id.index()].unwrap();
    let read = allocation.operands[code.instructions[id].operands.range()][1];
    (allocation, written, read)
}

/// If only the left operand is read again, the result overwrites the right
/// one and nothing moves. If both are read again, the result overwrites
/// neither.
#[test]
fn commutative_result_overwrites_the_operand_that_dies() {
    let (allocation, written, read) = commuted(false);
    assert_eq!(written, read);
    assert!(
        allocation.transitions().is_empty(),
        "{:?}",
        allocation.transitions()
    );
    let (_, written, read) = commuted(true);
    assert_ne!(written, read);
}

/// The instruction overwrites a copy of `v0` in the free register.
#[test]
fn tied_operand_leaves_live_value_in_place() {
    let mut code = defines_then_reads(1, &[]);
    code.values = 2;
    code.blocks = Pool::default();
    append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
    let tied = code.specs.len() - 1;
    code.specs[tied].constraint = Constraint::Tied;
    append(&mut code, &[VReg::at(0)], None);
    append(&mut code, &[VReg::at(1)], None);
    close(&mut code, 0, Terminator::Halt);
    let Recorded { allocation, .. } = allocate_recording(&code).unwrap();
    assert!(
        allocation
            .transitions()
            .iter()
            .all(|transition| transition.value != VReg::at(0)),
        "{:?}",
        allocation.transitions()
    );
}

/// An allocation with the scan's record of where each value is.
pub(super) struct Recorded<R> {
    pub(super) liveness: Liveness,
    pub(super) allocation: Allocation<R>,
    pub(super) states: States<R>,
}

pub(super) fn allocate_recording<R: Register>(code: &Code<R>) -> Result<Recorded<R>, String> {
    code.verify()?;
    let flow = Flow::new(code);
    let liveness = Liveness::build(code, &flow)?;
    let input = Input {
        code,
        flow: &flow,
        liveness: &liveness,
    };
    let (Scanned { states, .. }, allocation) = run(input)?;
    Ok(Recorded {
        liveness,
        allocation,
        states,
    })
}
