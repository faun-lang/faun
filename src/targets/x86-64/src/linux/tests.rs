//! Target-specific limits; conformance cases and size baselines are shared.
use crate::Options;
use crate::machine::Allocated;
use crate::selected::FramePointers;
use faun_driver::test_support as faun;
use faun_machine::targets::Target;

use crate::{X86_64, X86_64_LINUX};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod floats;

mod abi;

mod layout;
mod lifetimes;
mod naturals;
mod system_memory;

#[path = "../../../../machine/tests/support/backend.rs"]
mod shared;

#[path = "../../../../machine/tests/support/hosted.rs"]
mod hosted;

const TARGET: X86_64 = X86_64_LINUX;
const RUNNER: Option<&str> = None;

fn allocate(program: &faun_machine::ir::Program) -> Result<Allocated, String> {
    allocate_with(program, FramePointers::Omitted)
}

fn allocate_with(
    program: &faun_machine::ir::Program,
    frame_pointers: FramePointers,
) -> Result<Allocated, String> {
    let options = Options {
        frame_pointers,
        level: TARGET.level,
    };
    crate::linux::allocate(program, options)
}

/// Each rung's code, against main's. The rungs that read the count build
/// the list of arguments first, a few thousand bytes alike in each, so they
/// are measured by what they add to a program that reads the count the same
/// way and leaves with zero; the constant and the greeting read nothing and
/// are measured whole.
#[test]
fn ladder_code_size_ratchets() {
    let code = |text: &str| {
        let machine = shared::read(text).unwrap();
        let prepared = TARGET.prepare(&machine).unwrap();
        let allocated = allocate(&prepared).unwrap();
        crate::encode(&allocated, 0).bytes
    };
    let nothing = code(shared::COUNTED_NOTHING).len();
    let mut constant = Vec::new();
    let sizes: Vec<_> = shared::LADDER
        .iter()
        .map(|&(name, text)| {
            let bytes = code(text);
            let size = match name {
                "a constant" => {
                    constant.clone_from(&bytes);
                    bytes.len()
                }
                "a greeting" => bytes.len(),
                _ => bytes.len() - nothing,
            };
            (name, size)
        })
        .collect();
    // The argument loop now tests room for a managed append inline.
    // Its layout changes which exits fit a short branch. Measure the
    // extra instructions here, before the image is padded.
    assert_eq!(
        sizes,
        [
            ("a constant", 7),
            ("the count", 0),
            ("the count and a constant", 0),
            ("the low bits of a sum", 0),
            ("the count under a guard", 0),
            ("the count and more", 0),
            ("a shared intermediate", 0),
            ("a count down", 7),
            ("a greeting", 45),
        ]
    );
    assert_eq!(constant, [0x31, 0xFF, 0x6A, 0x3C, 0x58, 0x0F, 0x05]);
}

fn bottomless(globals: &[u8]) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Program};
    let (mut program, main) = Program::new("main");
    if !globals.is_empty() {
        program.global(globals);
    }
    let deeper = program.declare("deeper", &[Class::Word], &[Class::Word]);
    program.define(deeper, |b, args| {
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, args[0], one);
        let rest = b.call(deeper, &[next]);
        let total = b.binary(Binary::Add, args[0], rest[0]);
        b.ret(&[total]);
    });
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let total = b.call(deeper, &[zero]);
        b.ret(&total);
    });
    program
}

#[test]
fn reports_stack_overflow_from_globals_or_its_frame() {
    for globals in [&[][..], &[1]] {
        assert_eq!(shared::execute(&bottomless(globals)).0, 3, "{globals:?}");
    }
}

/// Each choice without a branch is a `cmov`.
#[test]
fn selects_conditional_moves() {
    for (name, program, _) in faun_machine::programs::selects::all() {
        let moves = allocate(&program)
            .expect("an allocated program")
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, crate::machine::Inst::MoveIf { .. }))
            .count();
        assert_eq!(moves, 1, "{name}");
    }
}

#[test]
fn reports_stack_overflow_with_frame_slots() {
    let program = faun_machine::programs::frames::recurses_without_end();
    assert_eq!(shared::execute(&program).0, 3);
}

fn division_case(
    dividend_bits: u16,
    divisor_bits: u16,
    numerator: u64,
    denominator: u64,
    constant_divisor: bool,
) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Program, Relation};
    let (mut program, main) = Program::new("main");
    let left = Class::fixed(dividend_bits);
    let right = Class::fixed(divisor_bits);
    let divide = program.declare("divide", &[left, right], &[Class::Word, Class::Word]);
    program.define(divide, |builder, args| {
        let divisor = if constant_divisor {
            builder.constant(right, denominator)
        } else {
            args[1]
        };
        let quotient = builder.binary_at(Class::Word, Binary::Div, args[0], divisor);
        let remainder = builder.binary_at(Class::Word, Binary::Mod, args[0], divisor);
        builder.ret(&[quotient, remainder]);
    });
    program.define(main, |builder, _| {
        let dividend = builder.constant(left, numerator);
        let divisor = builder.constant(right, denominator);
        let pair = builder.call(divide, &[dividend, divisor]);
        let quotient =
            builder.constant(Class::Word, numerator.checked_div(denominator).unwrap_or(0));
        let remainder = builder.constant(
            Class::Word,
            numerator.checked_rem(denominator).unwrap_or(numerator),
        );
        let first = builder.compare(Relation::Equal, pair[0], quotient);
        let second = builder.compare(Relation::Equal, pair[1], remainder);
        let both = builder.binary(Binary::And, first, second);
        // Another call, or neither operand would be passed.
        let [two, one] = [(left, 2), (right, 1)].map(|(class, n)| builder.constant(class, n));
        let halves = builder.call(divide, &[two, one]);
        let by = if constant_divisor { denominator } else { 1 };
        let quotient = builder.constant(Class::Word, 2_u64.checked_div(by).unwrap_or(0));
        let third = builder.compare(Relation::Equal, halves[0], quotient);
        let all = builder.binary(Binary::And, both, third);
        builder.ret(&[all]);
    });
    program
}

#[test]
fn unsigned_division_handles_widths_and_zero() {
    use crate::machine::{Inst, RegisterWidth};

    for (dividend_bits, divisor_bits, numerator, denominator) in [
        (32, 32, u64::from(u32::MAX), 7_u64),
        (32, 32, u64::from(u32::MAX), 0),
        (64, 32, (1 << 42) + 3, 7),
        (32, 64, 9, 1 << 32),
        (64, 64, u64::MAX, 0),
    ] {
        for constant_divisor in [false, true] {
            let program = division_case(
                dividend_bits,
                divisor_bits,
                numerator,
                denominator,
                constant_divisor,
            );
            let prepared = TARGET.prepare(&program).unwrap();
            if !constant_divisor {
                let expected = if dividend_bits <= 32 && divisor_bits <= 32 {
                    RegisterWidth::Low32
                } else {
                    RegisterWidth::Word
                };
                let code = allocate(&prepared).unwrap();
                assert!(code.instructions().iter().any(|inst| matches!(
                    *inst,
                    Inst::Divide { width, .. } if width == expected
                )));
            }
            assert_eq!(shared::status(&prepared), 1);
        }
    }
}

#[test]
fn low_word_multiplication_preserves_unsigned_high_bits() {
    use faun_machine::ir::{Binary, Class, Program, Relation};
    for (left, right) in [
        (u64::MAX, u64::MAX),
        (1 << 63, 3),
        (u64::from(u32::MAX), u64::from(u32::MAX)),
        (0, u64::MAX),
    ] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let a = b.constant(Class::Word, left);
            let c = b.constant(Class::Word, right);
            let product = b.binary(Binary::Mul, a, c);
            let expected = b.constant(Class::Word, left.wrapping_mul(right));
            let equal = b.compare(Relation::Equal, product, expected);
            b.ret(&[equal]);
        });
        assert_eq!(shared::status(&p), 1, "{left} * {right}");
    }
}

/// Comparing at the left's width compared only the wide number's low bits,
/// so zero in no bits equalled `2^52 + 2^51`. That miscompiled
/// `0 == mantissa` in the software float routines, and so mandelbrot
/// without hardware floats.
#[test]
fn compares_mixed_widths_at_wider() {
    let top = |bits: u16| {
        if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        }
    };
    let widths = [0u16, 1, 8, 31, 32, 33, 52, 53, 64];
    for &narrow in &widths {
        for &wide in widths.iter().filter(|&&wide| wide >= narrow) {
            let small = top(narrow);
            let big = (top(wide) & !u64::from(u32::MAX)) | (small & u64::from(u32::MAX));
            let small = Operand {
                number: small,
                bits: narrow,
            };
            let big = Operand {
                number: big,
                bits: wide,
            };
            for (left, right) in [(small, big), (big, small)] {
                let expected = i32::from(left.number == right.number)
                    | i32::from(left.number < right.number) << 1
                    | i32::from(left.number > right.number) << 2
                    | 1 << 3;
                assert_eq!(
                    run_comparisons(left, right),
                    expected,
                    "{} at {} bits and {} at {}",
                    left.number,
                    left.bits,
                    right.number,
                    right.bits
                );
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Operand {
    number: u64,
    bits: u16,
}

/// The operands pass through a call so that nothing folds them.
fn run_comparisons(left: Operand, right: Operand) -> i32 {
    use faun_machine::ir::{Binary, Class, Direction, Program, Relation};
    let class = |bits: u16| {
        if bits == 64 {
            Class::Word
        } else {
            Class::fixed(bits)
        }
    };
    let (mut p, main) = Program::new("main");
    let probe = p.declare(
        "probe",
        &[class(left.bits), class(right.bits)],
        &[Class::Word],
    );
    p.define(probe, |b, params| {
        let (x, y) = (params[0], params[1]);
        let equal = b.compare(Relation::Equal, x, y);
        let below = b.compare(Relation::Less, x, y);
        let above = b.compare(Relation::Less, y, x);
        let less = b.binary_at(class(left.bits), Binary::Monus, x, y);
        let expected = b.constant(class(left.bits), left.number.saturating_sub(right.number));
        let monus = b.compare(Relation::Equal, less, expected);
        let below = b.shift(Class::Word, Direction::Up, below, 1);
        let above = b.shift(Class::Word, Direction::Up, above, 2);
        let monus = b.shift(Class::Word, Direction::Up, monus, 3);
        let result = b.binary(Binary::Or, equal, below);
        let result = b.binary(Binary::Or, result, above);
        let result = b.binary(Binary::Or, result, monus);
        b.ret(&[result]);
    });
    p.define(main, |b, _| {
        let x = b.constant(class(left.bits), left.number);
        let y = b.constant(class(right.bits), right.number);
        let results = b.call(probe, &[x, y]);
        b.ret(&results);
    });
    shared::status(&p)
}

/// The early return touches no callee-saved register, so it returns without
/// saving one.
#[test]
fn early_return_saves_no_registers() {
    use crate::machine::Inst;
    let program = TARGET.prepare(&faun_machine::programs::recurses()).unwrap();
    let allocated = allocate(&program).unwrap();
    let (_, start) = allocated
        .functions()
        .find(|&(function, _)| function != program.entry())
        .unwrap();
    let first = allocated.instructions()[start];
    assert!(!matches!(first, Inst::OpenFrame { .. }));
}

/// When `sum` tests for the failure it exits on: on its way in, before
/// anything needs the frame, or after the call its frame is open for.
#[derive(Clone, Copy)]
enum Failing {
    OnEntry,
    AfterCall,
}

/// [`faun_machine::programs::recurses`] with a failure in `sum`, which
/// exits there and so never returns.
fn recurses_and_fails(failing: Failing) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Builder, Class::Word, Program, Relation, Returns};
    let (mut p, main) = Program::new("main");
    let exit = p.external("exit!", &[Word], Returns::Never);
    let sum = p.declare("sum", &[Word], &[Word]);
    p.define(sum, |b, params| {
        let n = params[0];
        let fail_at = |b: &mut Builder<'_>, value| {
            let wrong = b.constant(Word, 99);
            let failed = b.compare(Relation::Equal, value, wrong);
            b.exit_if(failed, |b| {
                let status = b.constant(Word, 2);
                b.call(exit, &[status]);
            });
        };
        if matches!(failing, Failing::OnEntry) {
            fail_at(b, n);
        }
        let zero = b.constant(Word, 0);
        let done = b.compare(Relation::Equal, n, zero);
        b.exit_if(done, |b| b.ret(&[zero]));
        let one = b.constant(Word, 1);
        let less = b.binary(Binary::Sub, n, one);
        let rest = b.call_one(sum, &[less]);
        let total = b.binary(Binary::Add, n, rest);
        if matches!(failing, Failing::AfterCall) {
            fail_at(b, total);
        }
        b.ret(&[total]);
    });
    p.define(main, |b, _| {
        let three = b.constant(Word, 3);
        let result = b.call(sum, &[three]);
        b.ret(&result);
    });
    p
}

/// How many times the code of `sum` opens its frame and closes it.
fn frames_of_sum(failing: Failing) -> (usize, usize) {
    use crate::machine::Inst;
    let program = recurses_and_fails(failing);
    assert_eq!(shared::status(&program), 6);
    let program = TARGET.prepare(&program).unwrap();
    let allocated = allocate(&program).unwrap();
    let sum = program.functions_named("sum")[0];
    let starts: Vec<_> = allocated.functions().collect();
    let code = allocated.instructions();
    let &(_, start) = starts
        .iter()
        .find(|&&(function, _)| function == sum)
        .unwrap();
    let end = starts
        .iter()
        .map(|&(_, at)| at)
        .filter(|&at| at > start)
        .min()
        .unwrap_or(code.len());
    let count =
        |wanted: fn(&Inst) -> bool| code[start..end].iter().filter(|inst| wanted(inst)).count();
    (
        count(|inst| matches!(inst, Inst::OpenFrame { .. })),
        count(|inst| matches!(inst, Inst::CloseFrame { .. })),
    )
}

/// A failure that never returns restores nothing for a caller, so the way
/// to one from where the frame is open does not close it: the frame is
/// closed once, where the function returns.
#[test]
fn failure_reached_with_the_frame_open_leaves_it_open() {
    assert_eq!(frames_of_sum(Failing::AfterCall), (1, 1));
}

/// A failure reached before the frame is opened does not open it.
#[test]
fn failure_reached_before_the_frame_opens_does_not_open_it() {
    assert_eq!(frames_of_sum(Failing::OnEntry), (1, 1));
}

/// The entry pushes nothing because Linux starts it with `rbp` zero, which
/// ends the chain.
#[test]
fn kept_frame_pointers_chain_frames() {
    use crate::machine::{Inst, Reg, RegisterWidth};
    let program = TARGET.prepare(&faun_machine::programs::recurses()).unwrap();
    let allocated = allocate_with(&program, FramePointers::Kept).unwrap();
    let code = allocated.instructions();
    for (function, start) in allocated.functions() {
        if function == program.entry() {
            assert_ne!(code[start], Inst::PushRegister { src: Reg::Rbp });
        } else {
            assert_eq!(
                code[start..start + 2],
                [
                    Inst::PushRegister { src: Reg::Rbp },
                    Inst::Move {
                        dst: Reg::Rbp,
                        src: Reg::Rsp,
                        width: RegisterWidth::Word,
                    },
                ]
            );
        }
    }
    for (at, inst) in code.iter().enumerate() {
        if *inst == Inst::Return {
            assert_eq!(code[at - 1], Inst::Pop { dst: Reg::Rbp });
        }
    }
}

/// With chained frames, a function finds the arguments its caller left on
/// the stack one word further up.
#[test]
fn chained_frames_keep_program_output() {
    use faun_machine::targets::SymbolTable;
    let mut programs = vec![
        faun_machine::programs::recurses(),
        faun_machine::programs::values_survive_a_call(),
        faun_machine::programs::calls_a_function(),
    ];
    programs.extend(
        faun_machine::programs::printing()
            .into_iter()
            .map(|(_, program, _)| program),
    );
    for program in programs {
        let program = TARGET.prepare(&program).unwrap();
        let run = |symbols| {
            let dir = std::env::temp_dir().join(format!(
                "faun-frames-{}-{symbols:?}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let image = TARGET.emit_with(&program, symbols);
            let path = TARGET.write(&image, &dir.join("program")).unwrap();
            let output =
                shared::unless_busy(|| std::process::Command::new(&path).output()).unwrap();
            std::fs::remove_dir_all(&dir).unwrap();
            (output.status.code(), output.stdout)
        };
        assert_eq!(run(SymbolTable::Omitted), run(SymbolTable::Written));
    }
}

/// The expected instruction is `lea d, [a + b]`.
#[test]
fn sum_beside_operand_is_one_instruction() {
    use faun_machine::ir::Class;
    // A sum bounded below 2^47 is still computed in the full register, so
    // it gives the same result as a word sum.
    let bounded = |high| {
        Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(high),
        })
    };
    for (operand, sum) in [
        (Class::Word, Class::Word),
        (bounded(1 << 46), bounded(1 << 47)),
        (Class::fixed(32), Class::fixed(32)),
        (Class::fixed(9), Class::fixed(10)),
    ] {
        sum_is_one_instruction(operand, sum);
    }
}

fn sum_is_one_instruction(operand: faun_machine::ir::Class, sum: faun_machine::ir::Class) {
    use crate::machine::{Alu, Inst};
    let program = TARGET.prepare(&sum_then_its_operand(operand, sum)).unwrap();
    let allocated = allocate(&program).unwrap();
    let code = allocated.instructions();
    let (_, start) = allocated
        .functions()
        .find(|&(function, _)| function != program.entry())
        .unwrap();
    let body = &code[start..];
    let end = body
        .iter()
        .position(|inst| matches!(inst, Inst::Return))
        .unwrap();
    let body = &body[..=end];
    assert!(
        body.iter()
            .any(|inst| matches!(inst, Inst::Add3 { index: Some(_), .. })),
        "{body:?}"
    );
    assert!(
        !body
            .windows(2)
            .any(|pair| matches!(pair, [Inst::Move { .. }, Inst::Alu { op: Alu::Add, .. }])),
        "{body:?}"
    );
}

/// A sum of 32 bits drops what it carries, written over neither operand.
#[test]
fn a_narrow_sum_beside_its_operands_wraps() {
    use faun_machine::ir::{Binary, Class, Program};
    let narrow = Class::fixed(32);
    let (mut program, main) = Program::new("main");
    let mixed = program.declare("mixed", &[narrow; 2], &[Class::Word]);
    program.define(mixed, |b, params| {
        let [left, right] = [params[0], params[1]];
        let five = b.constant(narrow, 5);
        let sums = [right, five].map(|other| {
            let sum = b.binary_at(narrow, Binary::Add, left, other);
            b.convert(Class::Word, sum)
        });
        let both = b.binary(Binary::Add, sums[0], sums[1]);
        let words = [left, right].map(|value| b.convert(Class::Word, value));
        let operands = b.binary(Binary::Xor, words[0], words[1]);
        let low = b.constant(Class::Word, 0);
        let result = b.binary(Binary::Mul, operands, low);
        let result = b.binary(Binary::Add, both, result);
        b.ret(&[result]);
    });
    program.define(main, |b, _| {
        let results = [[u64::from(u32::MAX), 8], [1, 2]].map(|arguments| {
            let arguments = arguments.map(|value| b.constant(narrow, value));
            b.call_one(mixed, &arguments)
        });
        let result = b.binary(Binary::Add, results[0], results[1]);
        b.ret(&[result]);
    });
    let (_, status) = run_at(crate::features::Level::V1, &program);
    // 7 and 4, then 3 and 6.
    assert_eq!(status, 20);
}

fn sum_then_its_operand(
    operand: faun_machine::ir::Class,
    sum: faun_machine::ir::Class,
) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Program};
    let (mut program, main) = Program::new("main");
    let mixed = program.declare("mixed", &[operand, operand], &[Class::Word]);
    program.define(mixed, |b, params| {
        let added = b.binary_at(sum, Binary::Add, params[0], params[1]);
        let first = b.convert(Class::Word, params[0]);
        let added = b.convert(Class::Word, added);
        let result = b.binary(Binary::Xor, added, first);
        b.ret(&[result]);
    });
    program.define(main, |b, _| {
        let three = b.constant(operand, 3);
        let four = b.constant(operand, 4);
        let once = b.call_one(mixed, &[three, four]);
        let again = b.call_one(mixed, &[four, three]);
        let result = b.binary(Binary::Xor, once, again);
        b.ret(&[result]);
    });
    program
}

/// The expected store is `mov [base+index+8], value`.
#[test]
fn store_folds_index_into_address() {
    use crate::machine::{Inst, MemoryWidth};
    let program = TARGET.prepare(&stored_at_an_index()).unwrap();
    let allocated = allocate(&program).unwrap();
    let code = allocated.instructions();
    assert!(
        code.iter().any(|inst| matches!(
            inst,
            Inst::StoreIndexed {
                width: MemoryWidth::Word,
                displacement: 8,
                ..
            }
        )),
        "{code:?}"
    );
    assert!(
        code.iter().any(|inst| matches!(
            inst,
            Inst::StoreImmediate {
                width: MemoryWidth::Byte,
                index: Some(_),
                immediate: 7,
                ..
            }
        )),
        "{code:?}"
    );
    assert_eq!(shared::status(&program), 0);
}

/// The program returns zero when both stored values read back.
fn stored_at_an_index() -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Offset, Program, Relation, Width};
    let (mut program, main) = Program::new("main");
    let memory = program.global(&[0; 32]);
    let put = program.declare("put", &[Class::Address, Class::Word, Class::Word], &[]);
    program.define(put, |b, params| {
        let base = b.convert(Class::Word, params[0]);
        let sum = b.binary(Binary::Add, base, params[1]);
        let address = b.convert(Class::Address, sum);
        b.store(Width::Word, address, Offset::Bytes(8), params[2]);
        let seven = b.constant(Class::Word, 7);
        b.store(Width::Byte, address, Offset::Bytes(16), seven);
        b.ret(&[]);
    });
    program.define(main, |b, _| {
        let buffer = b.address_of(memory);
        let at = b.constant(Class::Word, 4);
        let value = b.constant(Class::Word, 0x1234_5678_9ABC);
        let zero = b.constant(Class::Word, 0);
        b.call(put, &[buffer, zero, at]);
        b.call(put, &[buffer, at, value]);
        let stored = b.load(Width::Word, buffer, Offset::Bytes(12));
        let byte = b.load(Width::Byte, buffer, Offset::Bytes(20));
        let seven = b.constant(Class::Word, 7);
        let shifted = b.binary(Binary::Xor, byte, seven);
        let wrong = b.binary(Binary::Xor, stored, value);
        let either = b.binary(Binary::Or, wrong, shifted);
        let good = b.compare(Relation::Equal, either, zero);
        let one = b.constant(Class::fixed(1), 1);
        let bad = b.binary(Binary::Xor, good, one);
        b.ret(&[bad]);
    });
    program
}

#[test]
fn kept_condition_is_not_retested() {
    use crate::machine::{Alu, Inst};
    use faun_machine::ir::{Binary, Class, Program, Relation};
    let (mut source, main) = Program::new("main");
    let chosen = source.declare("chosen", &[Class::Word, Class::Word], &[Class::Word]);
    source.define(chosen, |b, params| {
        let below = b.compare(Relation::Less, params[0], params[1]);
        let picked = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[params[0]]),
            |b| b.yield_(&[params[1]]),
        );
        let result = b.binary(Binary::Xor, picked[0], below);
        b.ret(&[result]);
    });
    source.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let once = b.call_one(chosen, &[three, four]);
        let again = b.call_one(chosen, &[four, three]);
        let result = b.binary(Binary::Xor, once, again);
        b.ret(&[result]);
    });
    let program = TARGET.prepare(&source).unwrap();
    let allocated = allocate(&program).unwrap();
    let code = allocated.instructions();
    assert!(
        code.iter().any(|inst| matches!(inst, Inst::SetIf { .. })),
        "{code:?}"
    );
    assert!(
        !code.windows(2).any(|pair| matches!(
            pair,
            [Inst::SetIf { dst, .. }, Inst::Alu { op: Alu::Test, dst: tested, .. }] if dst == tested
        )),
        "{code:?}"
    );
}

fn three_or_twice(
    b: &mut faun_machine::ir::Builder<'_>,
    three: faun_machine::ir::ValueId,
    number: faun_machine::ir::ValueId,
) -> faun_machine::ir::ValueId {
    use faun_machine::ir::{Binary, Class};
    b.if_(
        three,
        &[Class::Word],
        |b| {
            let three = b.constant(Class::Word, 3);
            b.yield_(&[three]);
        },
        |b| {
            let twice = b.binary(Binary::Add, number, number);
            b.yield_(&[twice]);
        },
    )[0]
}

/// The other arm yields a zero, or a number it loads.
fn tests_a_joined_load(other_loads: bool) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Offset, Program, Relation, Width};
    let (mut source, main) = Program::new("main");
    let held = source.global(&[0, 5]);
    let tested = source.declare("tested", &[Class::Address, Class::Word], &[Class::Word]);
    source.define(tested, |b, params| {
        let zero = b.constant(Class::Word, 0);
        let first = b.compare(Relation::Equal, params[1], zero);
        let joined = b.if_(
            first,
            &[Class::Word],
            |b| {
                let loaded = b.load(Width::Byte, params[0], Offset::Bytes(1));
                b.yield_(&[loaded]);
            },
            |b| {
                let other = b.load(Width::Byte, params[0], Offset::Bytes(0));
                b.yield_(&[if other_loads { other } else { zero }]);
            },
        );
        let zero = b.constant(Class::Word, 0);
        let none = b.compare(Relation::Equal, joined[0], zero);
        let chosen = three_or_twice(b, none, params[1]);
        b.ret(&[chosen]);
    });
    source.define(main, |b, _| {
        let at = b.address_of(held);
        let (zero, one) = (b.constant(Class::Word, 0), b.constant(Class::Word, 1));
        let loaded = b.call_one(tested, &[at, zero]);
        let other = b.call_one(tested, &[at, one]);
        let sum = b.binary(Binary::Add, loaded, other);
        b.ret(&[sum]);
    });
    source
}

/// A number loaded in one arm and tested after the join is tested where it
/// lies, where the other arm's zero goes past the test. Where the other arm
/// has a number too, the test is of whichever register both leave it in.
#[test]
fn a_loaded_number_is_tested_in_memory_past_a_join_nothing_else_enters() {
    for other_loads in [false, true] {
        let source = tests_a_joined_load(other_loads);
        assert_eq!(shared::status(&source), 3);
        let allocated = allocate(&TARGET.prepare(&source).unwrap()).unwrap();
        let folded = allocated
            .instructions()
            .iter()
            .any(|inst| matches!(inst, crate::machine::Inst::CompareMemory { .. }));
        assert_eq!(folded, !other_loads, "{:?}", allocated.instructions());
    }
}

/// A number loaded for a comparison alone is compared where it lies, and
/// one read again after the comparison is loaded.
#[test]
fn a_comparison_reads_memory_only_where_it_alone_reads_the_number() {
    use crate::machine::Inst;
    use faun_machine::ir::{Class, Offset, Program, Relation, Width};
    for read_again in [false, true] {
        let (mut source, main) = Program::new("main");
        let held = source.global(&[7, 0, 0, 0, 0, 0, 0, 0]);
        let smaller = source.declare("smaller", &[Class::Address, Class::Word], &[Class::Word]);
        source.define(smaller, |b, params| {
            let loaded = b.load(Width::Word, params[0], Offset::Words(0));
            let below = b.compare(Relation::Less, loaded, params[1]);
            let chosen = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let nine = b.constant(Class::Word, 9);
                    b.yield_(&[if read_again { loaded } else { nine }]);
                },
                |b| b.yield_(&[params[1]]),
            );
            b.ret(&chosen);
        });
        source.define(main, |b, _| {
            let at = b.address_of(held);
            let eight = b.constant(Class::Word, 8);
            let result = b.call(smaller, &[at, eight]);
            b.ret(&result);
        });
        assert_eq!(shared::status(&source), if read_again { 7 } else { 9 });
        let allocated = allocate(&TARGET.prepare(&source).unwrap()).unwrap();
        let folded = allocated
            .instructions()
            .iter()
            .any(|inst| matches!(inst, Inst::CompareMemory { .. }));
        assert_eq!(folded, !read_again, "{:?}", allocated.instructions());
    }
}

/// A choice of zero writes its zero between the comparison and the move.
#[test]
fn a_choice_of_zero_reads_the_flags_of_its_comparison() {
    use crate::machine::Inst;
    use faun_machine::ir::{Binary, Class, Program, Relation};
    let (mut source, main) = Program::new("main");
    let stepped = source.declare("stepped", &[Class::Word, Class::Word], &[Class::Word]);
    source.define(stepped, |b, params| {
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, params[0], one);
        let around = b.compare(Relation::Equal, next, params[1]);
        let around = b.convert(Class::fixed(1), around);
        let zero = b.constant(Class::Word, 0);
        let picked = b.select(around, zero, next);
        let result = b.binary(Binary::Xor, picked, params[0]);
        b.ret(&[result]);
    });
    source.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let nine = b.constant(Class::Word, 9);
        let around = b.call(stepped, &[three, four]);
        let on = b.call(stepped, &[three, nine]);
        let result = b.binary(Binary::Add, around[0], on[0]);
        b.ret(&[result]);
    });
    let program = TARGET.prepare(&source).unwrap();
    let allocated = allocate(&program).unwrap();
    let code = allocated.instructions();
    assert!(
        code.iter().any(|inst| matches!(inst, Inst::MoveIf { .. })),
        "{code:?}"
    );
    assert!(
        !code.iter().any(|inst| matches!(inst, Inst::SetIf { .. })),
        "{code:?}"
    );
    assert_eq!(shared::execute(&program), (10, String::new()));
}

/// `(x & 1 == 1 | x & 2 < 2) & x & 4 == 4` of each `x` below eight, as the
/// bits of a status. Where `kept`, the second comparison is read again.
fn asks_three_things(kept: bool) -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Program, Relation};

    let (mut source, main) = Program::new("main");
    let asks = source.declare("asks", &[Class::Word], &[Class::Word]);
    source.define(asks, |b, params| {
        let mut asked = |bit, relation| {
            let bit = b.constant(Class::Word, bit);
            let read = b.binary(Binary::And, params[0], bit);
            b.compare(relation, read, bit)
        };
        let odd = asked(1, Relation::Equal);
        let low = asked(2, Relation::Less);
        let high = asked(4, Relation::Equal);
        let either = b.binary(Binary::Or, odd, low);
        let all = b.binary(Binary::And, either, high);
        let [yes, no] = [1, 0].map(|answer| {
            move |b: &mut faun_machine::ir::Builder<'_>| {
                let answer = b.constant(Class::Word, answer);
                b.yield_(&[answer]);
            }
        });
        let answer = b.if_(all, &[Class::Word], yes, no)[0];
        let again = if kept {
            low
        } else {
            b.constant(Class::Word, 0)
        };
        let answer = b.binary(Binary::Xor, answer, again);
        b.ret(&[answer]);
    });
    source.define(main, |b, _| {
        let mut status = b.constant(Class::Word, 0);
        for x in 0..8 {
            let [x, by] = [x, 1 << x].map(|number| b.constant(Class::Word, number));
            let answer = b.call(asks, &[x])[0];
            let bit = b.binary(Binary::Mul, answer, by);
            status = b.binary(Binary::Add, status, bit);
        }
        b.ret(&[status]);
    });
    TARGET.prepare(&source).unwrap()
}

/// Four, five and seven answer yes: six is neither odd nor without its
/// second bit. That bit is missing from 0, 1, 4 and 5.
#[test]
fn joined_comparisons_are_asked_in_turn() {
    for (kept, status) in [(false, 0b1011_0000), (true, 0b1011_0000 ^ 0b0011_0011)] {
        let program = asks_three_things(kept);
        assert_eq!(shared::execute(&program).0, status);
        let allocated = allocate(&program).unwrap();
        let written = allocated
            .instructions()
            .iter()
            .any(|inst| matches!(inst, crate::machine::Inst::SetIf { .. }));
        assert_eq!(written, kept);
    }
}

#[test]
fn low_bit_branch_tests_the_value_where_it_is() {
    use crate::machine::{Alu, Inst};
    use faun_machine::ir::{Binary, Class, Program};
    let (mut source, main) = Program::new("main");
    let odd = source.declare("odd", &[Class::Word, Class::Word], &[Class::Word]);
    source.define(odd, |b, params| {
        let low = b.convert(Class::fixed(1), params[0]);
        let picked = b.if_(
            low,
            &[Class::Word],
            |b| b.yield_(&[params[1]]),
            |b| {
                let sum = b.binary(Binary::Add, params[0], params[1]);
                b.yield_(&[sum]);
            },
        );
        b.ret(&picked);
    });
    source.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let once = b.call_one(odd, &[three, four]);
        let again = b.call_one(odd, &[four, three]);
        let result = b.binary(Binary::Xor, once, again);
        b.ret(&[result]);
    });
    let program = TARGET.prepare(&source).unwrap();
    let allocated = allocate(&program).unwrap();
    let code = allocated.instructions();
    assert!(
        code.iter()
            .any(|inst| matches!(inst, Inst::TestLowBits { bits: 1, .. })),
        "{code:?}"
    );
    assert!(
        !code
            .iter()
            .any(|inst| matches!(inst, Inst::Narrow { .. } | Inst::Alu { op: Alu::Test, .. })),
        "{code:?}"
    );
}

fn first_function_body(program: &faun_machine::ir::Program) -> Vec<crate::machine::Inst> {
    use crate::machine::Inst;
    let allocated = allocate(program).unwrap();
    let code = allocated.instructions();
    let (_, start) = allocated
        .functions()
        .find(|&(function, _)| function != program.entry())
        .unwrap();
    let body = &code[start..];
    let end = body
        .iter()
        .position(|inst| matches!(inst, Inst::Return))
        .unwrap();
    body[..=end].to_vec()
}

/// The expected address is `[base+index*8+8]`, with no shift and no sum.
#[test]
fn shifted_index_uses_address_scale() {
    use crate::machine::Inst;
    let program = TARGET.prepare(&swapped_at_a_scaled_index()).unwrap();
    let body = first_function_body(&program);
    assert!(
        body.iter().any(|inst| matches!(
            inst,
            Inst::LoadIndexed {
                scale: 3,
                displacement: 8,
                ..
            }
        )),
        "{body:?}"
    );
    assert!(
        body.iter().any(|inst| matches!(
            inst,
            Inst::StoreIndexed {
                scale: 3,
                displacement: 8,
                ..
            }
        )),
        "{body:?}"
    );
    assert!(
        !body.iter().any(|inst| matches!(inst, Inst::Shift { .. })),
        "{body:?}"
    );
    assert_eq!(shared::status(&program), 0);
}

/// The program returns zero when the word read was zero and `value` reads
/// back.
fn swapped_at_a_scaled_index() -> faun_machine::ir::Program {
    use faun_machine::ir::{Binary, Class, Direction, Offset, Program, Relation, Width};
    let (mut source, main) = Program::new("main");
    let memory = source.global(&[0; 32]);
    let swap = source.declare(
        "swap",
        &[Class::Address, Class::Word, Class::Word],
        &[Class::Word],
    );
    source.define(swap, |b, params| {
        let base = b.convert(Class::Word, params[0]);
        let scaled = b.shift(Class::Word, Direction::Up, params[1], 3);
        let sum = b.binary(Binary::Add, base, scaled);
        let address = b.convert(Class::Address, sum);
        let old = b.load(Width::Word, address, Offset::Bytes(8));
        b.store(Width::Word, address, Offset::Bytes(8), params[2]);
        b.ret(&[old]);
    });
    source.define(main, |b, _| {
        let buffer = b.address_of(memory);
        let at = b.constant(Class::Word, 2);
        let value = b.constant(Class::Word, 0x1234_5678_9ABC);
        let zero = b.constant(Class::Word, 0);
        b.call(swap, &[buffer, zero, at]);
        let old = b.call(swap, &[buffer, at, value]);
        let stored = b.load(Width::Word, buffer, Offset::Bytes(24));
        let wrong = b.binary(Binary::Xor, stored, value);
        let either = b.binary(Binary::Or, wrong, old[0]);
        let good = b.compare(Relation::Equal, either, zero);
        let one = b.constant(Class::fixed(1), 1);
        let bad = b.binary(Binary::Xor, good, one);
        b.ret(&[bad]);
    });
    source
}

/// `total` adds up a count, written both ways a loop is tested: where it
/// goes round (the counted `Nat` and `U64` loops, rotated) and where it
/// begins (the `Nat` loop past a word, not rotated).
const COUNTED_LOOPS: [&str; 2] = [
    "
    total : (U64, U64, U64) -> U64
    total(i, n, sum) -> (
      if i >= n return sum
      total(i + 1, n, sum + i * 7)
    )

    main!(host) -> (
      args = host.args!()
      n = U64.wrap(args.size() * 1000)
      host.exit!(U8.wrap(total(U64.wrap(0), n, U64.wrap(0)) + total(U64.wrap(3), n, U64.wrap(1))))
    )
    ",
    "
    total : (Nat, Nat, Nat) -> Nat
    total(i, n, sum) -> (
      if i >= n return sum
      total(i + 1, n, sum + i)
    )

    main!(host) -> (
      args = host.args!()
      host.exit!(U8.wrap(total(0, args.size() * 1000, 0)))
    )
    ",
];

/// A loop goes round by the branch that tests whether it is done: every
/// jump to its head, the furthest any jump goes back within the function,
/// is conditional. A jump out of it to an earlier function is a tail call.
#[test]
fn loops_go_round_on_their_test() {
    use crate::machine::Inst;
    for source in COUNTED_LOOPS {
        let machine = faun::lower(source, &TARGET).unwrap();
        let program = TARGET.prepare(&machine).unwrap();
        let allocated = allocate(&program).unwrap();
        let code = allocated.instructions();
        let starts: Vec<_> = allocated.functions().collect();
        for (at, &(function, start)) in starts.iter().enumerate() {
            let name = program.name(program.function(function).name);
            if !name.starts_with("total") {
                continue;
            }
            let end = starts.get(at + 1).map_or(code.len(), |&(_, end)| end);
            let backward: Vec<_> = (start..end)
                .filter_map(|at| match code[at] {
                    Inst::Jump { condition, target }
                        if (start..=at).contains(&allocated.label_position(target)) =>
                    {
                        Some((allocated.label_position(target), condition))
                    }
                    _ => None,
                })
                .collect();
            let head = backward.iter().map(|&(head, _)| head).min();
            let to_head: Vec<_> = backward
                .iter()
                .filter(|&&(to, _)| Some(to) == head)
                .collect();
            assert!(!to_head.is_empty(), "{name} has no loop");
            assert!(
                to_head.iter().all(|(_, condition)| condition.is_some()),
                "{name}: {:?}",
                &code[start..end]
            );
        }
    }
}

/// Every search, at every length and alignment its vectors meet and from
/// just before a page's end, finds what it should with SSE2's sixteen
/// bytes at the baseline and with AVX2's thirty-two from x86-64-v3.
#[test]
fn selected_searches_run_at_every_level() {
    use crate::features::Level;
    use crate::machine::{Inst, Lanes};
    use faun_machine::programs::blocks;
    let levels = [(Level::V1, Lanes::Sixteen), (Level::V3, Lanes::ThirtyTwo)];
    for ((level, lanes), program) in levels.into_iter().flat_map(|level| {
        [
            (level, blocks::searched()),
            (level, blocks::searched_at_page_ends()),
        ]
    }) {
        let (code, status) = run_at(level, &program);
        assert!(
            code.instructions()
                .iter()
                .any(|inst| matches!(inst, Inst::Bytes { lanes: used, .. } if *used == lanes)),
            "{level:?}"
        );
        assert_eq!(status, 0, "{level:?}: the first case that failed");
    }
}

/// A shift by a count nothing knows reads it from any register where BMI2
/// is there, and from `cl` where it is not.
#[test]
fn a_shift_reads_its_count_where_the_level_lets_it() {
    use crate::features::Level;
    use crate::machine::Inst;
    use faun_machine::ir::{Binary, Class::Word, Program};
    let (mut source, main) = Program::new("main");
    let shifts = source.declare("shifts", &[Word, Word, Word], &[Word]);
    source.define(shifts, |b, params| {
        let up = b.binary(Binary::ShiftUp, params[0], params[1]);
        let down = b.binary(Binary::ShiftDown, params[0], params[2]);
        let sum = b.binary(Binary::Add, up, down);
        b.ret(&[sum]);
    });
    source.define(main, |b, _| {
        let [first, second] = [[20, 2, 3], [9, 1, 0]].map(|args| {
            let args = args.map(|arg| b.constant(Word, arg));
            b.call_one(shifts, &args)
        });
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    for (level, by_count, anywhere) in [(Level::V1, 2, 0), (Level::V3, 0, 2)] {
        let (code, status) = run_at(level, &source);
        assert_eq!(status, 80 + 2 + 18 + 9);
        let count = |is: fn(&Inst) -> bool| code.instructions().iter().filter(|i| is(i)).count();
        let found = [
            count(|inst| matches!(inst, Inst::ShiftByCount { .. })),
            count(|inst| matches!(inst, Inst::ShiftAnywhere { .. })),
        ];
        assert_eq!(found, [by_count, anywhere], "{level:?}");
    }
}

/// The code `source` is given at `level`, and the status it exits with.
fn run_at(level: crate::features::Level, source: &faun_machine::ir::Program) -> (Allocated, i32) {
    let target = TARGET.at(level);
    let program = target.prepare(source).unwrap();
    let options = Options {
        frame_pointers: FramePointers::Omitted,
        level,
    };
    let code = crate::linux::allocate(&program, options).unwrap();
    let dir = shared::scratch("faun-level");
    let path = target
        .write(&target.emit(&program), &dir.join("program"))
        .unwrap();
    let status = shared::unless_busy(|| std::process::Command::new(&path).status()).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    (code, status.code().unwrap())
}
