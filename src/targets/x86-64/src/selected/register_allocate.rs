//! Register allocation for selected x86 code.
//!
//! It runs the shared allocator of [`faun_regalloc::registers`] over this
//! target's registers, then lowers the result to symbolic instructions.

mod lower;

use super::{
    Constraint, FramePointers, Immediate, Inst, Opcode, OperandSpec, Placed, RESULT_REGISTERS, Reg,
    Selected,
};
use crate::Options;
use crate::machine::Allocated;
use crate::system::System;
use barb::index::Range;
use faun_regalloc as codegen;
use faun_regalloc::FunctionId;
use faun_regalloc::layout;
use faun_regalloc::registers::{self, Code};
use lower::COPY_SCRATCH;

pub(super) use registers::{BlockPoints, InstPoints, Liveness, Point};

type Allocation = registers::Allocation<Reg>;
type Location = registers::Location<Reg>;

/// Nothing outside the program calls into it, so no register needs
/// preserving for a caller. `r11` and `rsp` have their own jobs.
const ALLOCATABLE_REGISTERS: [Reg; 30] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::Rbx,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
    Reg::Rbp,
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
    Reg::Xmm6,
    Reg::Xmm7,
    Reg::Xmm8,
    Reg::Xmm9,
    Reg::Xmm10,
    Reg::Xmm11,
    Reg::Xmm12,
    Reg::Xmm13,
    Reg::Xmm14,
    Reg::Xmm15,
];

pub(super) fn allocate(
    selected: &Selected,
    source: &faun_machine::ir::Program,
    entry: FunctionId,
    options: Options,
    system: &mut dyn System,
) -> Result<Allocated, String> {
    let code = code(selected, options.frame_pointers);
    let (liveness, allocation) = registers::allocate(&code)?;
    let order = layout::order(&code);
    lower::lower(
        lower::Assignment {
            selected,
            chunks: source.byte_chunks(),
            source,
            nonzero_divisors: &faun_machine::ir::nonzero_divisors(source),
            liveness: &liveness,
            allocation: &allocation,
            order: &order,
        },
        entry,
        options,
        system,
    )
}

fn code(selected: &Selected, frame_pointers: FramePointers) -> Code<Reg> {
    let constants = constants(selected);
    let mut specs = Vec::new();
    let instructions = selected
        .instructions
        .iter()
        .map(|inst| {
            let operands = &selected.operands[inst.operands.range()];
            let commutes =
                inst.commutes() && !operands.iter().any(|&value| constants[value.index()]);
            allocator_inst(inst, commutes, &mut specs)
        })
        .collect();
    let functions = selected
        .functions
        .iter()
        .map(|function| registers::Function {
            source: function.source,
            entry: function.entry,
        })
        .collect();
    Code {
        values: selected.widths.len(),
        operands: selected.operands.clone(),
        instructions,
        specs,
        order: selected.order.clone(),
        block_params: selected.block_params.clone(),
        block_param_specs: selected.block_param_specs.clone(),
        blocks: selected.blocks.clone(),
        functions,
        registers: ALLOCATABLE_REGISTERS
            .into_iter()
            .filter(|&reg| !(frame_pointers == FramePointers::Kept && reg == Reg::Rbp))
            .collect(),
        copy_scratch: COPY_SCRATCH,
        deferred: selected.call_blocks(),
        rounds: selected.rounds.clone(),
    }
}

/// Whether a constant writes each value.
fn constants(selected: &Selected) -> Vec<bool> {
    let mut constants = vec![false; selected.widths.len()];
    for inst in &selected.instructions {
        if let (Opcode::Constant, Some(result)) = (inst.opcode, inst.result) {
            constants[result.index()] = true;
        }
    }
    constants
}

/// Where `commutes`, the result may be written over either operand. A
/// constant is left on the right, where an instruction can read it as an
/// immediate.
fn allocator_inst(inst: &Inst, commutes: bool, specs: &mut Vec<OperandSpec>) -> registers::Inst {
    let def = usize::from(inst.result.is_some());
    let count = def + inst.operands.len();
    let start = specs.len();
    specs.extend((0..count).map(|at| {
        let spec = inst
            .operand_spec(at)
            .expect("a verified selected instruction");
        if commutes && at == def + 1 {
            OperandSpec {
                constraint: Constraint::Commutes,
                ..spec
            }
        } else {
            spec
        }
    }));
    registers::Inst {
        operands: inst.operands,
        result: inst.result,
        specs: Range::of(start, count),
        scratch: inst.scratch().union(call_result_scratch(inst)),
        clobbers: inst.clobbers(),
        calls: inst.calls(),
    }
}

/// Between the call and where this result is named, nothing else may be
/// placed in the registers of this result and the results after it. It
/// would overwrite what the call left there.
fn call_result_scratch(inst: &Inst) -> codegen::RegSet {
    match (inst.opcode, inst.immediate) {
        (Opcode::CallResult, Immediate::Integer(place)) => {
            let place = usize::try_from(place).unwrap_or(usize::MAX);
            codegen::RegSet::of(RESULT_REGISTERS.get(place..).unwrap_or_default())
        }
        _ => codegen::RegSet::EMPTY,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected::select_plain as select;
    use faun_machine::ir::{Binary, Builder, Class, FunctionId, Program, Relation, ValueId};

    #[test]
    fn loops_record_results_and_edge_moves() {
        let program = faun_machine::programs::carries_a_total_into_an_arm(3);
        let selected = select(&program).unwrap();
        let (_, allocation) =
            registers::allocate(&code(&selected, FramePointers::Omitted)).unwrap();
        assert!(allocation.results.iter().any(Option::is_some));
        let blocks = || selected.blocks.ids();
        assert!(blocks().any(|from| blocks().any(|to| allocation.moves_on(from, to).is_some())));
    }

    #[test]
    fn repeated_values_receive_each_fixed_operand_register() {
        let (mut program, main) = Program::new("main");
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let two = builder.constant(Class::Word, 2);
            let value = builder.binary(Binary::Add, one, two);
            let high = builder.binary(Binary::MulHigh, value, value);
            builder.ret(&[high]);
        });
        let selected = select(&program).unwrap();
        let multiply = selected
            .instructions
            .iter()
            .position(|inst| inst.opcode == Opcode::MultiplyHigh)
            .unwrap();
        let (_, allocation) =
            registers::allocate(&code(&selected, FramePointers::Omitted)).unwrap();
        assert_eq!(
            allocation.operands[selected.instructions[registers::InstId::at(multiply)]
                .operands
                .range()],
            [Location::Register(Reg::Rax), Location::Register(Reg::Rcx)]
        );
        let uses = selected.instructions[registers::InstId::at(multiply)]
            .operands
            .range();
        assert_ne!(allocation.sources[uses.clone()], allocation.operands[uses]);
    }

    #[test]
    fn register_pressure_spills_to_the_frame() {
        let (mut program, main) = Program::new("main");
        let words = program.global(&[0; 8 * 17]);
        program.define(main, |builder, _| {
            // More values are live at once than there are registers. Each is
            // read from memory, so none is written again where it is read.
            let at = builder.address_of(words);
            let mut values: Vec<_> = (0..17)
                .map(|word| {
                    builder.load(
                        faun_machine::ir::Width::Word,
                        at,
                        faun_machine::ir::Offset::Words(word),
                    )
                })
                .collect();
            while values.len() > 1 {
                let right = values.pop().unwrap();
                let left = values.pop().unwrap();
                values.push(builder.binary(Binary::Add, left, right));
            }
            builder.ret(&values);
        });
        let selected = select(&program).unwrap();
        let (_, allocation) =
            registers::allocate(&code(&selected, FramePointers::Omitted)).unwrap();
        assert!(allocation.slots(faun_regalloc::FunctionId::at(0)) > 0);
    }

    /// Seven values live across a call to `helper`, more than the registers
    /// a callee saves, and `helper` either returns a constant or, calling
    /// itself, may write every register a call may.
    fn values_across_call(recursive: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[Class::Word], &[Class::Word]);
        program.define(helper, |builder, args| {
            if !recursive {
                let result = builder.constant(Class::Word, 3);
                builder.ret(&[result]);
                return;
            }
            let zero = builder.constant(Class::Word, 0);
            let done = builder.compare(Relation::Equal, args[0], zero);
            let result = builder.if_(
                done,
                &[Class::Word],
                |builder| builder.yield_(&[zero]),
                |builder| {
                    let one = builder.constant(Class::Word, 1);
                    let less = builder.binary(Binary::Sub, args[0], one);
                    let called = builder.call_one(helper, &[less]);
                    builder.yield_(&[called]);
                },
            );
            builder.ret(&result);
        });
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let across: Vec<_> = (0..7)
                .map(|at| {
                    let other = builder.constant(Class::Word, at);
                    builder.binary(Binary::Add, one, other)
                })
                .collect();
            let mut sum = builder.call_one(helper, &[one]);
            for value in across {
                sum = builder.binary(Binary::Add, sum, value);
            }
            builder.ret(&[sum]);
        });
        program
    }

    #[test]
    fn values_under_pressure_spill_only_across_a_call_that_writes_their_registers() {
        for recursive in [true, false] {
            let selected = select(&values_across_call(recursive)).unwrap();
            let (_, allocation) =
                registers::allocate(&code(&selected, FramePointers::Omitted)).unwrap();
            let spilled = allocation.transitions().iter().any(|transition| {
                matches!(transition.from, Location::Register(_))
                    && matches!(transition.to, Location::Spill(_))
            });
            assert_eq!(spilled, recursive);
        }
    }

    #[test]
    fn tail_call_becomes_jump() {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[Class::Word], &[Class::Word]);
        let inner = program.declare("inner", &[Class::Word], &[Class::Word]);
        program.define(inner, |builder, args| {
            let one = builder.constant(Class::Word, 1);
            let sum = builder.binary(Binary::Add, args[0], one);
            builder.ret(&[sum]);
        });
        program.define(helper, |builder, args| {
            let two = builder.constant(Class::Word, 2);
            let doubled = builder.binary(Binary::Mul, args[0], two);
            let result = builder.call_one(inner, &[doubled]);
            builder.ret(&[result]);
        });
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let result = builder.call_one(helper, &[one]);
            builder.ret(&[result]);
        });
        let allocated = crate::selected::select_and_allocate(&program).unwrap();
        let calls = allocated
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, crate::machine::Inst::Call { .. }))
            .count();
        // `main` calls `helper`, and `helper` jumps to `inner`.
        assert_eq!(calls, 1);
    }

    /// A call that lends its caller's slot stays a call; one that passes on
    /// a slot it borrowed may still be a jump.
    #[test]
    fn call_lending_a_slot_stays_a_call() {
        use faun_machine::programs::frames;
        for (program, expected) in [
            // `main` calls `outer`, which calls `read`.
            (frames::returns_what_a_borrower_returns(), 2),
            // `main` calls `outer`, which calls `forward`, which jumps.
            (frames::passes_on_a_borrowed_slot(), 2),
        ] {
            let allocated = crate::selected::select_and_allocate(&program).unwrap();
            let calls = allocated
                .instructions()
                .iter()
                .filter(|inst| matches!(inst, crate::machine::Inst::Call { .. }))
                .count();
            assert_eq!(calls, expected);
        }
    }

    #[test]
    fn returns_pair_in_registers() {
        let (mut program, main) = Program::new("main");
        let pair = program.declare("pair", &[Class::Word], &[Class::Word; 2]);
        let passed = program.declare("passed", &[Class::Word], &[Class::Word; 2]);
        program.define(pair, |builder, args| {
            let one = builder.constant(Class::Word, 1);
            let next = builder.binary(Binary::Add, args[0], one);
            builder.ret(&[next, args[0]]);
        });
        program.define(passed, |builder, args| {
            let two = builder.constant(Class::Word, 2);
            let doubled = builder.binary(Binary::Mul, args[0], two);
            let results = builder.call(pair, &[doubled]);
            builder.ret(&results);
        });
        program.define(main, |builder, _| {
            let three = builder.constant(Class::Word, 3);
            let results = builder.call(passed, &[three]);
            let sum = builder.binary(Binary::Add, results[0], results[1]);
            builder.ret(&[sum]);
        });
        let allocated = crate::selected::select_and_allocate(&program).unwrap();
        let instructions = allocated.instructions();
        let calls = instructions
            .iter()
            .filter(|inst| matches!(inst, crate::machine::Inst::Call { .. }))
            .count();
        // `main` calls `passed`, and `passed` jumps to `pair`.
        assert_eq!(calls, 1);
        assert!(!instructions.iter().any(|inst| matches!(
            inst,
            crate::machine::Inst::LoadFrame { .. } | crate::machine::Inst::StoreFrame { .. }
        )));
    }

    fn yield_masked_step(b: &mut Builder, value: ValueId, by: u64) {
        let by = b.constant(Class::Word, by);
        let sum = b.binary(Binary::Add, value, by);
        let mask = b.constant(Class::Word, 63);
        let next = b.binary(Binary::And, sum, mask);
        let zero = b.constant(Class::Word, 0);
        b.yield_(&[zero, next]);
    }

    #[test]
    fn nested_arms_return_without_moves() {
        let (mut program, main) = Program::new("main");
        let pick = program.declare("pick", &[Class::Word], &[Class::Word; 2]);
        program.define(pick, |b, args| {
            let ten = b.constant(Class::Word, 10);
            let small = b.compare(Relation::Less, args[0], ten);
            let result = b.if_(
                small,
                &[Class::Word; 2],
                |b| yield_masked_step(b, args[0], 1),
                |b| {
                    let twenty = b.constant(Class::Word, 20);
                    let middling = b.compare(Relation::Less, args[0], twenty);
                    let inner = b.if_(
                        middling,
                        &[Class::Word; 2],
                        |b| yield_masked_step(b, args[0], 2),
                        |b| {
                            let off = [1, 0].map(|number| b.constant(Class::Word, number));
                            b.yield_(&off);
                        },
                    );
                    b.yield_(&inner);
                },
            );
            b.ret(&result);
        });
        program.define(main, |b, _| {
            let three = b.constant(Class::Word, 3);
            let results = b.call(pick, &[three]);
            let sum = b.binary(Binary::Add, results[0], results[1]);
            b.ret(&[sum]);
        });
        let allocated = crate::selected::select_and_allocate(&program).unwrap();
        let moves = allocated
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, crate::machine::Inst::Move { .. }))
            .count();
        assert_eq!(moves, 0);
    }

    /// A loop carrying more totals than a call preserves, with a call to
    /// `slow` on one arm of each of two branches.
    fn loop_calling_on_two_arms(slow_is_cold: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let slow = program.declare("slow", &[Class::Word], &[Class::Word]);
        if slow_is_cold {
            program.mark_cold(slow);
        }
        // Calling itself, it may write every register a call may.
        program.define(slow, |builder, args| {
            let one = builder.constant(Class::Word, 1);
            let called = builder.call_one(slow, &[args[0]]);
            let sum = builder.binary(Binary::Add, called, one);
            builder.ret(&[sum]);
        });
        program.define(main, |builder, _| {
            let mut initial = vec![builder.constant(Class::Word, 100)];
            initial.extend((0..8).map(|at| builder.constant(Class::Word, at)));
            let result = builder.loop_(&initial, &[Class::Word], |builder, params| {
                let zero = builder.constant(Class::Word, 0);
                let done = builder.compare(Relation::Equal, params[0], zero);
                builder.if_(
                    done,
                    &[],
                    |builder| builder.break_(&[params[1]]),
                    |builder| step_totals(builder, slow, params),
                );
            });
            builder.ret(&result);
        });
        program
    }

    fn step_totals(builder: &mut Builder, slow: FunctionId, params: &[ValueId]) {
        let one = builder.constant(Class::Word, 1);
        let left = builder.binary(Binary::Sub, params[0], one);
        let mut first = params[1];
        for other in [params[2], params[3]] {
            let seldom = builder.compare(Relation::Equal, first, other);
            first = builder.if_(
                seldom,
                &[Class::Word],
                |builder| {
                    let called = builder.call_one(slow, &[first]);
                    builder.yield_(&[called]);
                },
                |builder| {
                    let stepped = builder.binary(Binary::Add, first, one);
                    builder.yield_(&[stepped]);
                },
            )[0];
        }
        let mut next = vec![left, first];
        for &total in &params[2..] {
            next.push(builder.binary(Binary::Add, total, left));
        }
        builder.continue_(&next);
    }

    /// Whether each store to the frame is in a block that goes on to call.
    fn stores_before_calls(program: &Program) -> Vec<bool> {
        let allocated = crate::selected::select_and_allocate(program).unwrap();
        let instructions = allocated.instructions();
        let leaves_block = |inst: &crate::machine::Inst| {
            matches!(
                inst,
                crate::machine::Inst::Call { .. }
                    | crate::machine::Inst::Jump { .. }
                    | crate::machine::Inst::Return
            )
        };
        instructions
            .iter()
            .enumerate()
            .filter(|(_, inst)| matches!(inst, crate::machine::Inst::StoreFrame { .. }))
            .map(|(at, _)| {
                matches!(
                    instructions[at..].iter().find(|inst| leaves_block(inst)),
                    Some(crate::machine::Inst::Call { .. })
                )
            })
            .collect()
    }

    /// A store beside a call costs little against the call, however often
    /// the call runs.
    #[test]
    fn loop_stores_nothing_on_the_path_that_calls_nothing() {
        for cold in [true, false] {
            let stores = stores_before_calls(&loop_calling_on_two_arms(cold));
            assert!(!stores.is_empty());
            assert!(stores.iter().all(|&before_call| before_call), "{stores:?}");
        }
    }

    /// `helper` keeps its argument across a call to `inner`, which returns a
    /// constant or, calling itself, may write every register a call may.
    fn argument_across_call(recursive: bool) -> Vec<crate::machine::Inst> {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[Class::Word], &[Class::Word]);
        let inner = program.declare("inner", &[Class::Word], &[Class::Word]);
        program.define(inner, |builder, args| {
            let three = builder.constant(Class::Word, 3);
            if !recursive {
                builder.ret(&[three]);
                return;
            }
            let done = builder.compare(Relation::Less, args[0], three);
            let result = builder.if_(
                done,
                &[Class::Word],
                |builder| builder.yield_(&[three]),
                |builder| {
                    let less = builder.binary(Binary::Sub, args[0], three);
                    let called = builder.call_one(inner, &[less]);
                    builder.yield_(&[called]);
                },
            );
            builder.ret(&result);
        });
        program.define(helper, |builder, args| {
            let result = builder.call_one(inner, &[args[0]]);
            let sum = builder.binary(Binary::Add, args[0], result);
            builder.ret(&[sum]);
        });
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let result = builder.call_one(helper, &[one]);
            builder.ret(&[result]);
        });
        let allocated = crate::selected::select_and_allocate(&program).unwrap();
        allocated.instructions().to_vec()
    }

    /// With one value live across a recursive call, saving a register on
    /// entry suffices. A call that writes one register needs nothing saved.
    #[test]
    fn argument_survives_leaf_and_recursive_calls_in_a_register() {
        let stored = |instructions: &[crate::machine::Inst], saved: bool| {
            instructions.iter().any(|inst| {
                matches!(
                    inst,
                    crate::machine::Inst::StoreFrame { src, .. }
                        if lower::CALLEE_SAVED.contains(src) == saved
                )
            })
        };
        for recursive in [true, false] {
            let instructions = argument_across_call(recursive);
            assert!(!stored(&instructions, false), "recursive {recursive}");
            assert_eq!(stored(&instructions, true), recursive);
        }
    }

    /// `a % b`, then Euclid's loop from `b` and that remainder, which takes
    /// its remainders only where the divisor is not zero.
    fn remainders() -> Program {
        let (mut program, main) = Program::new("main");
        let euclid = program.declare("euclid", &[Class::Word, Class::Word], &[Class::Word]);
        program.define(euclid, |builder, args| {
            let first = builder.binary(Binary::Mod, args[0], args[1]);
            let answer = builder.loop_(&[args[1], first], &[Class::Word], |builder, state| {
                let zero = builder.constant(Class::Word, 0);
                let done = builder.compare(Relation::Equal, state[1], zero);
                builder.if_(
                    done,
                    &[],
                    |builder| builder.break_(&[state[0]]),
                    |builder| {
                        let rest = builder.binary(Binary::Mod, state[0], state[1]);
                        builder.continue_(&[state[1], rest]);
                    },
                );
            });
            builder.ret(&answer);
        });
        program.define(main, |builder, _| {
            let twelve = builder.constant(Class::Word, 12);
            let eight = builder.constant(Class::Word, 8);
            let result = builder.call(euclid, &[twelve, eight]);
            builder.ret(&result);
        });
        program
    }

    /// Only the remainder whose divisor may be zero tests it first, and
    /// neither moves the remainder out of `rdx`.
    #[test]
    fn only_a_divisor_that_may_be_zero_is_tested() {
        use crate::machine::{Alu, Inst};
        let allocated = crate::selected::select_and_allocate(&remainders()).unwrap();
        let instructions = allocated.instructions();
        let divisions: Vec<_> = instructions
            .iter()
            .enumerate()
            .filter_map(|(at, inst)| match *inst {
                Inst::Divide { divisor, .. } => Some((at, divisor)),
                _ => None,
            })
            .collect();
        assert_eq!(divisions.len(), 2);
        let tested = divisions
            .iter()
            .filter(|&&(at, divisor)| {
                instructions[at.saturating_sub(4)..at].iter().any(|inst| {
                    *inst
                        == Inst::Alu {
                            op: Alu::Test,
                            dst: divisor,
                            src: divisor,
                            bits: 64,
                        }
                })
            })
            .count();
        assert_eq!(tested, 1);
        assert!(!instructions.iter().any(|inst| matches!(
            inst,
            Inst::Move {
                dst: Reg::Rax,
                src: Reg::Rdx,
                ..
            }
        )));
    }
}
