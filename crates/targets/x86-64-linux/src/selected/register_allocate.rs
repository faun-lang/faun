//! Register allocation for selected x86 code: the shared allocator of
//! [`faun_regalloc::registers`], over this target's registers, then
//! lowering what it says to symbolic instructions.

mod lower;

use super::{
    FramePointers, Immediate, Inst, Opcode, OperandSpec, RESULT_REGISTERS, Reg, RegSet, Selected,
};
use crate::machine::Allocated;
use barb::index::Range;
use faun_regalloc as codegen;
use faun_regalloc::FunctionId;
use faun_regalloc::registers::{self, Code};
use lower::COPY_SCRATCH;

pub(super) use registers::{BlockPoints, InstPoints, Liveness, Point, place};

type Allocation = registers::Allocation<Reg>;
type Location = registers::Location<Reg>;
type Transition = registers::Transition<Reg>;

/// Every register a value may be held in. Nothing outside the program
/// calls into it, so none needs keeping for a caller: a call clobbers all
/// of them, and `rbx`, `r11` and `rsp` keep their own jobs.
const ALLOCATABLE_REGISTERS: [Reg; 29] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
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
    entry: FunctionId,
    favour: faun_core::targets::Favour,
    frame_pointers: FramePointers,
    vdso: Option<faun_core::ir::DataId>,
) -> Result<Allocated, String> {
    let code = selected.code(frame_pointers);
    let (liveness, allocation) = registers::allocate(&code)?;
    lower::lower(
        selected,
        &liveness,
        &allocation,
        entry,
        favour,
        frame_pointers,
        vdso,
    )
}

fn to_regalloc_set(set: RegSet) -> codegen::RegSet {
    codegen::RegSet(u64::from(set.0))
}

impl Selected {
    /// What the allocator is handed: the same pools, with each instruction's
    /// constraints read off its opcode. Keeping frame pointers, `rbp` holds
    /// the frame's and nothing else.
    fn code(&self, frame_pointers: FramePointers) -> Code<Reg> {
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
            registers: ALLOCATABLE_REGISTERS
                .into_iter()
                .filter(|&reg| !(frame_pointers == FramePointers::Kept && reg == Reg::Rbp))
                .collect(),
            copy_scratch: Some(COPY_SCRATCH),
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
            .expect("a verified selected instruction")
    }));
    let requirements = inst.opcode.requirements();
    registers::Inst {
        operands: inst.operands,
        result: inst.result,
        specs: Range::of(start, count),
        scratch: to_regalloc_set(requirements.scratch).union(call_result_scratch(inst)),
        clobbers: to_regalloc_set(requirements.effects.clobbers),
    }
}

/// The registers a call's result and those after it are in, from just
/// after the call to where that result is named: nothing else may be put
/// there between, where it would be written over what the call left.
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
    use crate::selected::select;
    use faun_core::ir::{Binary, Class, Program, Relation, ValueId};

    #[test]
    fn loops_produce_placed_results_and_edge_costs() {
        let program = faun_core::programs::carries_a_total_into_an_arm(3);
        let selected = select(&program).unwrap();
        let (_, allocation) = registers::allocate(&selected.code(FramePointers::Omitted)).unwrap();
        assert!(allocation.results.iter().any(Option::is_some));
        assert!(allocation.edges > 0);
    }

    #[test]
    fn repeated_values_receive_each_fixed_operand_register() {
        let (mut program, main) = Program::new("main");
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let two = builder.constant(Class::Word, 2);
            let value = builder.binary(Binary::Add, one, two);
            let quotient = builder.binary(Binary::Div, value, value);
            builder.ret(&[quotient]);
        });
        let selected = select(&program).unwrap();
        let divide = selected
            .instructions
            .iter()
            .position(|inst| inst.opcode == Opcode::Divide)
            .unwrap();
        let (_, allocation) = registers::allocate(&selected.code(FramePointers::Omitted)).unwrap();
        assert_eq!(
            allocation.operands[selected.instructions[super::super::InstId::at(divide)]
                .operands
                .range()],
            [Location::Register(Reg::Rax), Location::Register(Reg::Rcx)]
        );
        assert!(!allocation.operand_moves[divide].is_empty());
    }

    #[test]
    fn register_pressure_spills_to_the_frame() {
        let (mut program, main) = Program::new("main");
        let words = program.global(&[0; 8 * 17]);
        program.define(main, |builder, _| {
            // More live at once than there are registers: each read from
            // memory, so none is written again where it is read.
            let at = builder.address_of(words);
            let mut values: Vec<_> = (0..17)
                .map(|word| {
                    builder.load(
                        faun_core::ir::Width::Word,
                        at,
                        faun_core::ir::Offset::Words(word),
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
        let (_, allocation) = registers::allocate(&selected.code(FramePointers::Omitted)).unwrap();
        assert!(allocation.spill_slots.iter().any(|&slots| slots > 0));
    }

    #[test]
    fn calls_split_values_around_their_clobber_mask() {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[], &[Class::Word]);
        program.define(helper, |builder, _| {
            let result = builder.constant(Class::Word, 3);
            builder.ret(&[result]);
        });
        // More values live across the call than a call leaves registers
        // for, so some wait in memory.
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let across: Vec<_> = (0..8)
                .map(|at| {
                    let other = builder.constant(Class::Word, at);
                    builder.binary(Binary::Add, one, other)
                })
                .collect();
            let mut sum = builder.call_one(helper, &[]);
            for value in across {
                sum = builder.binary(Binary::Add, sum, value);
            }
            builder.ret(&[sum]);
        });
        let selected = select(&program).unwrap();
        let (_, allocation) = registers::allocate(&selected.code(FramePointers::Omitted)).unwrap();
        assert!(allocation.transitions.iter().any(|transition| {
            matches!(transition.from, Location::Register(_))
                && matches!(transition.to, Location::Spill(_))
        }));
    }

    /// A call whose answer is the function's answer jumps to what it calls,
    /// which returns to the caller's caller.
    #[test]
    fn a_call_in_tail_position_is_a_jump() {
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

    /// A pair is answered in two registers: the caller reads both where
    /// the call left them, nothing goes through memory, and a function
    /// answering the pair a call answers jumps to it.
    #[test]
    fn a_pair_is_answered_in_registers() {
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

    /// `value` and the number `by` past it, kept below 64, answered as
    /// found: nought, and the sum.
    fn stepped(b: &mut faun_core::ir::Builder, value: ValueId, by: u64) {
        let by = b.constant(Class::Word, by);
        let sum = b.binary(Binary::Add, value, by);
        let mask = b.constant(Class::Word, 63);
        let next = b.binary(Binary::And, sum, mask);
        let zero = b.constant(Class::Word, 0);
        b.yield_(&[zero, next]);
    }

    /// Nested arms each answering a pair hand it to their joins where the
    /// return wants it, each half made in its own register: nothing moves
    /// at any join or at the return.
    #[test]
    fn nested_arms_hand_their_answer_where_the_return_wants_it() {
        let (mut program, main) = Program::new("main");
        let pick = program.declare("pick", &[Class::Word], &[Class::Word; 2]);
        program.define(pick, |b, args| {
            let ten = b.constant(Class::Word, 10);
            let small = b.compare(Relation::Less, args[0], ten);
            let result = b.if_(
                small,
                &[Class::Word; 2],
                |b| stepped(b, args[0], 1),
                |b| {
                    let twenty = b.constant(Class::Word, 20);
                    let middling = b.compare(Relation::Less, args[0], twenty);
                    let inner = b.if_(
                        middling,
                        &[Class::Word; 2],
                        |b| stepped(b, args[0], 2),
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

    /// One value across a call waits in a register the call leaves alone,
    /// and a function writing one of those puts it back before returning.
    #[test]
    fn a_value_across_a_call_waits_where_the_call_leaves_it() {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[Class::Word], &[Class::Word]);
        let inner = program.declare("inner", &[], &[Class::Word]);
        program.define(inner, |builder, _| {
            let result = builder.constant(Class::Word, 3);
            builder.ret(&[result]);
        });
        program.define(helper, |builder, args| {
            let result = builder.call_one(inner, &[]);
            let sum = builder.binary(Binary::Add, args[0], result);
            builder.ret(&[sum]);
        });
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let result = builder.call_one(helper, &[one]);
            builder.ret(&[result]);
        });
        let allocated = crate::selected::select_and_allocate(&program).unwrap();
        let instructions = allocated.instructions();
        // In `helper`, its argument outlives the call to `inner` in a kept
        // register, which it saves on entry and restores before `ret`.
        assert!(!instructions.iter().any(|inst| matches!(
            inst,
            crate::machine::Inst::StoreFrame { src, .. } if !lower::CALLEE_SAVED.contains(src)
        )));
        assert!(instructions.iter().any(|inst| matches!(
            inst,
            crate::machine::Inst::StoreFrame { src, .. } if lower::CALLEE_SAVED.contains(src)
        )));
    }
}
