use super::shared::{status, unless_busy};
use crate::machine::{
    Address, Allocated, Assembler, Inst, Memory, MemoryWidth, Reg, RegisterWidth,
};
use barb::float::{Float, Format, Operation};
use faun_machine::ir::{
    Binary, Builder, Class, Offset, Program, Relation, ValueId, Width, WordWidth,
};
use faun_regalloc::FrameSlot;

pub(super) const XMMS: [Reg; 16] = [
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

fn equal_pattern(b: &mut Builder, value: ValueId, expected: u64, format: Format) -> ValueId {
    let value = b.convert(Class::Word, value);
    let (exponent, fraction) = match format {
        Format::Binary32 => (0x7F80_0000, 0x007F_FFFF),
        Format::Binary64 => (0x7FF0_0000_0000_0000, 0x000F_FFFF_FFFF_FFFF),
    };
    if expected & exponent == exponent && expected & fraction != 0 {
        // IEEE arithmetic does not promise a particular NaN payload. Moves
        // and spills, tested separately below, must preserve every bit.
        let exponent = b.constant(Class::Word, exponent);
        let fraction = b.constant(Class::Word, fraction);
        let e = b.binary(Binary::And, value, exponent);
        let f = b.binary(Binary::And, value, fraction);
        let zero = b.constant(Class::Word, 0);
        let e = b.compare(Relation::Equal, e, exponent);
        let f = b.compare(Relation::Less, zero, f);
        b.binary(Binary::And, e, f)
    } else {
        let expected = b.constant(Class::Word, expected);
        b.compare(Relation::Equal, value, expected)
    }
}

fn scalar_patterns(format: Format) -> &'static [u64] {
    match format {
        Format::Binary32 => &[
            0,
            0x8000_0000,
            1,
            0x3F80_0000,
            0x3F80_0001,
            0xC040_0000,
            0x7F7F_FFFF,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_1234,
            0x7FA0_5678,
        ],
        Format::Binary64 => &[
            0,
            0x8000_0000_0000_0000,
            1,
            0x3FF0_0000_0000_0000,
            0x3FF0_0000_0000_0001,
            0xC008_0000_0000_0000,
            0x7FEF_FFFF_FFFF_FFFF,
            0x7FF0_0000_0000_0000,
            0xFFF0_0000_0000_0000,
            0x7FF8_0000_0000_1234,
            0x7FF0_0000_0000_5678,
        ],
    }
}

#[test]
fn scalar_float_ops_match_reference() {
    for format in [Format::Binary32, Format::Binary64] {
        let patterns = scalar_patterns(format);
        let (mut program, main) = Program::new("float matrix");
        program.define(main, |b, _| {
            let mut passed = b.constant(Class::Word, 0);
            let mut cases = 0;
            for operation in [
                Operation::Add,
                Operation::Sub,
                Operation::Mul,
                Operation::Div,
                Operation::Sqrt,
            ] {
                let float = Float { format, operation };
                for &left in patterns {
                    for &right in if operation == Operation::Sqrt {
                        &patterns[..1]
                    } else {
                        patterns
                    } {
                        let bits = &[left, right][..operation.arity()];
                        let args: Vec<_> = bits
                            .iter()
                            .map(|&bits| b.constant(Class::fixed(format.bits()), bits))
                            .collect();
                        let value = b.float(float, &args);
                        let equal = equal_pattern(b, value, float.calculate(bits), format);
                        passed = b.binary(Binary::Add, passed, equal);
                        cases += 1;
                    }
                }
            }
            let cases = b.constant(Class::Word, cases);
            let failed = b.compare(Relation::Less, passed, cases);
            b.ret(&[failed]);
        });
        assert_eq!(status(&program), 0, "{format:?}");
    }
}

#[test]
fn multiply_by_two_becomes_addition() {
    for format in [Format::Binary32, Format::Binary64] {
        let mul = Float {
            format,
            operation: Operation::Mul,
        };
        let two = match format {
            Format::Binary32 => u64::from(2.0f32.to_bits()),
            Format::Binary64 => 2.0f64.to_bits(),
        };
        let class = Class::fixed(format.bits());
        let (mut program, main) = Program::new("doubling");
        let twice = program.declare("twice", &[class], &[class, class]);
        program.define(twice, |b, args| {
            let two = b.constant(class, two);
            let left = b.float(mul, &[two, args[0]]);
            let right = b.float(mul, &[args[0], two]);
            b.ret(&[left, right]);
        });
        program.define(main, |b, _| {
            let mut passed = b.constant(Class::Word, 1);
            for &bits in scalar_patterns(format) {
                let input = b.constant(class, bits);
                for result in b.call(twice, &[input]) {
                    let equal = equal_pattern(b, result, mul.calculate(&[two, bits]), format);
                    passed = b.binary(Binary::And, passed, equal);
                }
            }
            b.ret(&[passed]);
        });
        let optimized = faun_machine::ir::optimize(&program, 64);
        let body = optimized.function(twice).body().unwrap();
        assert!(
            !optimized
                .every(body)
                .any(|op| matches!(op, faun_machine::ir::Op::Float { float, .. } if *float == mul))
        );
        assert_eq!(status(&optimized), 1, "{format:?}");
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "floats live across a clobbering call, stack ABI, spill pressure and memory observations"
)]
fn float_spills_preserve_every_bit() {
    let (mut program, main) = Program::new("float spills");
    program.bind_word(WordWidth::new(64)).unwrap();
    let buffer = program.global(&[0; 32 * 8]);
    let source = program.intern(
        &(1..=32u32)
            .flat_map(|n| f64::from(n * n).to_bits().to_le_bytes())
            .collect::<Vec<_>>(),
    );
    let worker = program.declare(
        "sqrt many",
        &[Class::fixed(64); 32],
        &[Class::fixed(64); 32],
    );
    program.define(worker, |b, args| {
        let results: Vec<_> = args
            .iter()
            .map(|&arg| {
                b.float(
                    Float {
                        format: Format::Binary64,
                        operation: Operation::Sqrt,
                    },
                    &[arg],
                )
            })
            .collect();
        b.ret(&results);
    });
    program.define(main, |b, _| {
        let input = b.address_of(source);
        let output = b.address_of(buffer);
        let values: Vec<_> = (0..32)
            .map(|at| {
                let value = b.load(Width::Word, input, Offset::Bytes(at * 8));
                b.convert(Class::fixed(64), value)
            })
            .collect();
        let roots = b.call(worker, &values);
        // All 32 results must remain live through a second call whose
        // arithmetic overwrites every XMM register available to it.
        let again = b.call(worker, &values);
        for (at, &value) in roots.iter().enumerate() {
            b.store(
                Width::Word,
                output,
                Offset::Bytes(i32::try_from(at).unwrap() * 8),
                value,
            );
        }
        let mut passed = b.constant(Class::Word, 0);
        for at in 0..32i32 {
            let value = b.load(Width::Word, output, Offset::Bytes(at * 8));
            let expected = f64::from(at + 1).to_bits();
            for value in [value, again[usize::try_from(at).unwrap()]] {
                let equal = equal_pattern(b, value, expected, Format::Binary64);
                passed = b.binary(Binary::Add, passed, equal);
            }
        }
        let expected = b.constant(Class::Word, 64);
        let failed = b.binary(Binary::Sub, expected, passed);
        b.ret(&[failed]);
    });
    let allocated = crate::linux::tests::allocate(&program).unwrap();
    assert!(allocated.instructions().iter().any(|inst| matches!(
        inst,
        Inst::Float {
            dst: Reg::Xmm15,
            ..
        }
    )));
    assert!(
        allocated.instructions().iter().any(
            |inst| matches!(inst, Inst::Store { src, to: Memory::Frame(_), .. } if src.is_xmm())
        )
    );
    assert!(allocated.instructions().iter().any(
        |inst| matches!(inst, Inst::Load { dst, from: Memory::Frame(_), .. } if dst.is_xmm())
    ));
    assert!(
        allocated.instructions().iter().any(
            |inst| matches!(inst, Inst::Load { dst, from: Memory::At(_), .. } if dst.is_xmm())
        )
    );
    assert_eq!(status(&program), 0);
}

/// Fewer of each than registers hold, more floats, more words, and more of
/// both, so that some travel on the stack.
#[test]
fn passes_floats_and_words() {
    for (floats, words) in [(1, 0), (4, 6), (8, 6), (9, 2), (2, 9), (13, 11)] {
        let program = faun_machine::programs::abi::floats(floats, words);
        assert_eq!(status(&program), 0, "{floats} floats and {words} words");
    }
}

fn float_loop() -> Program {
    let (mut program, main) = Program::new("float loop");
    program.define(main, |b, _| {
        let three = b.constant(Class::fixed(64), 3.0f64.to_bits());
        let five = b.constant(Class::fixed(64), 5.0f64.to_bits());
        let count = b.constant(Class::Word, 9);
        let result = b.loop_(&[count, three, five], &[Class::fixed(64); 2], |b, args| {
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, args[0], zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&args[1..]),
                |b| {
                    let sub = Float {
                        format: Format::Binary64,
                        operation: Operation::Sub,
                    };
                    let zero = b.float(sub, &[args[1], args[1]]);
                    let add = Float {
                        operation: Operation::Add,
                        ..sub
                    };
                    let left = b.float(add, &[args[1], zero]);
                    let right = b.float(add, &[args[2], zero]);
                    let one = b.constant(Class::Word, 1);
                    let count = b.binary(Binary::Sub, args[0], one);
                    b.continue_(&[count, right, left]);
                },
            );
        });
        let left = equal_pattern(b, result[0], 5.0f64.to_bits(), Format::Binary64);
        let right = equal_pattern(b, result[1], 3.0f64.to_bits(), Format::Binary64);
        let good = b.binary(Binary::And, left, right);
        let one = b.constant(Class::fixed(1), 1);
        let bad = b.binary(Binary::Xor, good, one);
        b.ret(&[bad]);
    });
    program
}

#[test]
fn float_loops_keep_live_inputs() {
    assert_eq!(status(&float_loop()), 0);
}

#[test]
fn only_avx_unties_binary_float_results() {
    use crate::Options;
    use crate::features::Level;
    use crate::selected::FramePointers;

    let program = float_loop();
    for level in Level::ALL {
        let options = Options {
            frame_pointers: FramePointers::Omitted,
            level,
        };
        let code = crate::linux::allocate(&program, options).unwrap();
        let separate = code
            .instructions()
            .iter()
            .any(|inst| matches!(inst, Inst::Float { dst, left, .. } if dst != left));
        assert_eq!(separate, level >= Level::V3);
    }
}

/// Negation, magnitude, as a mask and as a conversion that drops the sign,
/// and their composition, on patterns float arithmetic compares, so they are
/// computed in vector registers. Each flips or clears the sign bit alone, as
/// the integer operation would: a zero's sign, an infinity's and a NaN's,
/// with its payload.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one function of every sign operation, then every pattern"
)]
fn float_sign_operations_keep_every_other_bit() {
    for format in [Format::Binary32, Format::Binary64] {
        let class = Class::fixed(format.bits());
        let sign = 1u64 << (format.bits() - 1);
        let (mut program, main) = Program::new("float signs");
        let narrowed = Class::fixed(format.bits() - 1);
        let mut results = vec![class, class, class, narrowed];
        results.extend([Class::Word; 3]);
        let signs = program.declare("signs", &[class], &results);
        program.define(signs, |b, args| {
            let sign_bit = b.constant(class, sign);
            let magnitude = b.constant(class, sign - 1);
            let negated = b.binary(Binary::Xor, args[0], sign_bit);
            let absolute = b.binary(Binary::And, magnitude, args[0]);
            let both = b.binary(Binary::Xor, absolute, sign_bit);
            let cleared = b.convert(narrowed, args[0]);
            let at_most = b.compare(Relation::FloatNotAbove(format), negated, both);
            let below = b.compare(Relation::FloatNotAbove(format), cleared, negated);
            // Compared too, the input is in a vector register already.
            let itself = b.compare(Relation::FloatNotAbove(format), args[0], args[0]);
            b.ret(&[negated, absolute, both, cleared, at_most, below, itself]);
        });
        program.define(main, |b, _| {
            let mut passed = b.constant(Class::Word, 0);
            let mut cases = 0;
            for &bits in scalar_patterns(format)
                .iter()
                .chain(&[sign | 1, sign | 0x55])
            {
                let input = b.constant(class, bits);
                let results = b.call(signs, &[input]);
                let expected = [bits ^ sign, bits & !sign, bits | sign, bits & !sign];
                for (&result, expected) in results.iter().zip(expected) {
                    let result = b.convert(Class::Word, result);
                    let expected = b.constant(Class::Word, expected);
                    let equal = b.compare(Relation::Equal, result, expected);
                    passed = b.binary(Binary::Add, passed, equal);
                    cases += 1;
                }
            }
            let cases = b.constant(Class::Word, cases);
            let failed = b.compare(Relation::Less, passed, cases);
            b.ret(&[failed]);
        });
        let allocated = crate::linux::tests::allocate(&program).unwrap();
        let bitwise = allocated
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, Inst::FloatBits { left, right, .. } if left != right))
            .count();
        assert_eq!(bitwise, 4, "{format:?}");
        assert_eq!(status(&program), 0, "{format:?}");
    }
}

/// Whether the float `left` is not above `right`, as nothing is above a NaN.
fn not_above(format: Format, left: u64, right: u64) -> bool {
    let order = match format {
        Format::Binary32 => {
            let [left, right] =
                [left, right].map(|bits| f32::from_bits(u32::try_from(bits).unwrap()));
            left.partial_cmp(&right)
        }
        Format::Binary64 => f64::from_bits(left).partial_cmp(&f64::from_bits(right)),
    };
    order != Some(std::cmp::Ordering::Greater)
}

/// What a function of `args` chooses between: `x` and `y`, `x` and zero, zero
/// and `x`, and `x` and what is not a float, each by `x` not above `y` and by
/// its failing.
/// Whether `args` are above, below or neither, by a compare each way.
fn order(b: &mut Builder, format: Format, args: &[ValueId]) {
    let answer = |b: &mut Builder, way| {
        let way = b.constant(Class::Word, way);
        b.ret(&[way]);
    };
    let not_above = b.compare(Relation::FloatNotAbove(format), args[0], args[1]);
    b.if_(
        not_above,
        &[],
        |b| {
            let not_below = b.compare(Relation::FloatNotAbove(format), args[1], args[0]);
            b.if_(not_below, &[], |b| answer(b, 3), |b| answer(b, 5));
        },
        |b| answer(b, 7),
    );
}

/// Every ordered pair of patterns, both zeros, equal numbers and NaNs among
/// them, with the second compare left out.
#[test]
fn one_compare_orders_two_floats() {
    for format in [Format::Binary32, Format::Binary64] {
        let class = Class::fixed(format.bits());
        let (mut program, main) = Program::new("main");
        let ordered = program.declare("ordered", &[class; 2], &[Class::Word]);
        program.define(ordered, |b, args| order(b, format, args));
        program.define(main, |b, _| {
            let mut wrong = b.constant(Class::Word, 0);
            for &x in scalar_patterns(format) {
                for &y in scalar_patterns(format) {
                    let args = [x, y].map(|bits| b.constant(class, bits));
                    let way = b.call_one(ordered, &args);
                    let expected = match (not_above(format, x, y), not_above(format, y, x)) {
                        (false, _) => 7,
                        (true, false) => 5,
                        (true, true) => 3,
                    };
                    let expected = b.constant(Class::Word, expected);
                    let differs = b.binary(Binary::Xor, way, expected);
                    wrong = b.binary(Binary::Or, wrong, differs);
                }
            }
            b.ret(&[wrong]);
        });
        assert_eq!(status(&program), 0, "{format:?}");
        let code = crate::linux::tests::allocate(&program).unwrap();
        let compares = (code.instructions().iter())
            .filter(|inst| matches!(inst, Inst::FloatCompare { .. }))
            .count();
        assert_eq!(compares, 1, "{format:?}");
    }
}

const CHOICES: usize = 8;

fn float_choices(b: &mut Builder, format: Format, args: &[ValueId]) {
    let class = Class::fixed(format.bits());
    let &[x, y, whole] = args else {
        unreachable!("three parameters")
    };
    let zero = b.constant(class, 0);
    let mut chosen = Vec::new();
    for pair in [[x, y], [x, zero], [zero, x], [x, whole]] {
        for fails in [false, true] {
            let mut test = b.compare(Relation::FloatNotAbove(format), x, y);
            if fails {
                let nothing = b.constant(b.class(test), 0);
                test = b.compare(Relation::Equal, test, nothing);
            }
            let test = b.convert(Class::fixed(1), test);
            chosen.push(b.select_at(class, test, pair[0], pair[1]));
        }
    }
    b.ret(&chosen);
}

/// Chooses by every ordered pair of patterns, NaNs and both zeros among them,
/// and answers whether any bit of any choice was wrong.
fn chooses_floats(format: Format) -> Program {
    let class = Class::fixed(format.bits());
    let (mut program, main) = Program::new("float choices");
    let choices = program.declare("choices", &[class; 3], &[class; CHOICES]);
    program.define(choices, |b, args| float_choices(b, format, args));
    program.define(main, |b, _| {
        let mut wrong = b.constant(Class::Word, 0);
        for &x_bits in scalar_patterns(format) {
            for (whole_bits, &y_bits) in (7..).zip(scalar_patterns(format)) {
                let args = [x_bits, y_bits, whole_bits].map(|bits| b.constant(class, bits));
                let results = b.call(choices, &args);
                let holds = not_above(format, x_bits, y_bits);
                let pairs = [
                    [x_bits, y_bits],
                    [x_bits, 0],
                    [0, x_bits],
                    [x_bits, whole_bits],
                ];
                let expected = pairs.into_iter().flat_map(|[then, otherwise]| {
                    [holds, !holds].map(|test| if test { then } else { otherwise })
                });
                for (&result, expected) in results.iter().zip(expected) {
                    let result = b.convert(Class::Word, result);
                    let expected = b.constant(Class::Word, expected);
                    let differs = b.binary(Binary::Xor, result, expected);
                    wrong = b.binary(Binary::Or, wrong, differs);
                }
            }
        }
        let zero = b.constant(Class::Word, 0);
        let failed = b.compare(Relation::Less, zero, wrong);
        b.ret(&[failed]);
    });
    program
}

/// From x86-64-v3 a choice of floats by a comparison of floats stays in the
/// vector registers, where a mask clears one that is chosen against zero.
/// One of a number no float instruction reads, or below that level, is moved
/// between general registers by flags.
#[test]
fn floats_are_chosen_in_vector_registers_where_the_level_has_blends() {
    use crate::Level;

    for format in [Format::Binary32, Format::Binary64] {
        for (level, chosen) in [(Level::V1, [0, 0, 8]), (Level::V3, [6, 2, 2])] {
            let (code, status) = super::run_at(level, &chooses_floats(format));
            let insts = code.instructions();
            let count = |wanted: fn(&&Inst) -> bool| insts.iter().filter(wanted).count();
            let found = [
                count(|inst| matches!(inst, Inst::FloatMask { .. })),
                count(|inst| matches!(inst, Inst::FloatBlend { .. })),
                count(|inst| matches!(inst, Inst::MoveIf { .. })),
            ];
            assert_eq!(found, chosen, "{format:?} {level:?}");
            assert_eq!(status, 0, "{format:?} {level:?}");
        }
    }
}

/// A constant only float instructions read is loaded into a vector register,
/// and zero by clearing one, never written to an integer register first. One
/// read once, as an operation's second operand, is read from memory.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one function of every constant, then every pattern"
)]
fn float_constants_load_into_vector_registers() {
    for format in [Format::Binary32, Format::Binary64] {
        let class = Class::fixed(format.bits());
        let add = Float {
            format,
            operation: Operation::Add,
        };
        let constants: &[u64] = match format {
            Format::Binary32 => &[0, 0x8000_0000, 1, 0x3F00_0000, 0x7F80_0000, 0xFF80_0000],
            Format::Binary64 => &[
                0,
                0x8000_0000_0000_0000,
                1,
                0x3FE0_0000_0000_0000,
                0x7FF0_0000_0000_0000,
                0xFFF0_0000_0000_0000,
            ],
        };
        let not_above = |left, right| not_above(format, left, right);
        let (mut program, main) = Program::new("float constants");
        let mut results = vec![class; constants.len()];
        results.extend(vec![Class::Word; constants.len() * 2]);
        let sums = program.declare("sums", &[class], &results);
        program.define(sums, |b, args| {
            let mut sums = Vec::new();
            let mut compared = Vec::new();
            for &bits in constants {
                let constant = b.constant(class, bits);
                sums.push(b.float(add, &[args[0], constant]));
                let constant = b.constant(class, bits);
                compared.push(b.compare(Relation::FloatNotAbove(format), args[0], constant));
                let constant = b.constant(class, bits);
                compared.push(b.compare(Relation::FloatNotAbove(format), constant, args[0]));
            }
            sums.extend(compared);
            b.ret(&sums);
        });
        program.define(main, |b, _| {
            let mut passed = b.constant(Class::Word, 0);
            let mut cases = 0;
            for &bits in scalar_patterns(format) {
                let input = b.constant(class, bits);
                let results = b.call(sums, &[input]);
                let (sums, compared) = results.split_at(constants.len());
                for (at, &constant) in constants.iter().enumerate() {
                    let expected = add.calculate(&[bits, constant]);
                    let equal = equal_pattern(b, sums[at], expected, format);
                    passed = b.binary(Binary::Add, passed, equal);
                    for (&result, expected) in compared[at * 2..at * 2 + 2]
                        .iter()
                        .zip([not_above(bits, constant), not_above(constant, bits)])
                    {
                        let expected = b.constant(Class::Word, u64::from(expected));
                        let result = b.convert(Class::Word, result);
                        let equal = b.compare(Relation::Equal, result, expected);
                        passed = b.binary(Binary::Add, passed, equal);
                    }
                    cases += 3;
                }
            }
            let cases = b.constant(Class::Word, cases);
            let failed = b.compare(Relation::Less, passed, cases);
            b.ret(&[failed]);
        });
        let allocated = crate::linux::tests::allocate(&program).unwrap();
        let count = |wanted: fn(&Inst) -> bool| {
            allocated
                .instructions()
                .iter()
                .filter(|inst| wanted(inst))
                .count()
        };
        let nonzero = constants.len() - 1;
        assert_eq!(
            count(|inst| matches!(inst, Inst::FloatWithConstant { .. })),
            nonzero
        );
        assert_eq!(
            count(|inst| matches!(inst, Inst::FloatCompareConstant { .. })),
            nonzero
        );
        assert_eq!(
            count(|inst| matches!(inst, Inst::LoadConstant { .. })),
            nonzero
        );
        assert_eq!(status(&program), 0, "{format:?}");
    }
}

#[test]
fn binary32_store_writes_four_bytes() {
    let (mut program, main) = Program::new("float store");
    program.bind_word(WordWidth::new(64)).unwrap();
    let memory = program.global(&[0xA5; 8]);
    program.define(main, |b, _| {
        let address = b.address_of(memory);
        let input = b.constant(Class::fixed(32), u64::from(9.0f32.to_bits()));
        let root = b.float(
            Float {
                format: Format::Binary32,
                operation: Operation::Sqrt,
            },
            &[input],
        );
        b.store(Width::Bits32, address, Offset::Bytes(0), root);
        let stored = b.load(Width::Word, address, Offset::Bytes(0));
        let expected = b.constant(Class::Word, 0xA5A5_A5A5_4040_0000);
        let good = b.compare(Relation::Equal, stored, expected);
        let one = b.constant(Class::fixed(1), 1);
        let bad = b.binary(Binary::Xor, good, one);
        b.ret(&[bad]);
    });
    let allocated = crate::linux::tests::allocate(&program).unwrap();
    assert!(allocated.instructions().iter().any(
        |inst| matches!(inst, Inst::Store { width: MemoryWidth::Bits32, src, .. } if src.is_xmm())
    ));
    assert_eq!(status(&program), 0);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exercise every physical register encoding and bit-preserving transfer width"
)]
fn register_copies_preserve_bits_and_zero_extend() {
    let mut b = Assembler::default();
    let gprs = [
        Reg::Rax,
        Reg::Rcx,
        Reg::Rdx,
        Reg::Rbx,
        Reg::Rbp,
        Reg::Rsi,
        Reg::Rdi,
        Reg::R8,
        Reg::R9,
        Reg::R10,
        Reg::R11,
        Reg::R12,
        Reg::R13,
        Reg::R14,
        Reg::R15,
    ];
    let slots = 16 * 15 * 5;
    b.open_frame(slots);
    let mut expected = Vec::new();
    for (at, fp) in XMMS.into_iter().enumerate() {
        for gp in gprs {
            let pattern =
                0xFFF8_1234_8000_0000 | u64::from(u8::from(fp)) << 8 | u64::from(u8::from(gp));
            let slot = u32::try_from(expected.len()).unwrap();
            b.mov_imm64(gp, pattern);
            b.mov_reg(fp, gp, RegisterWidth::Word);
            b.mov_reg(gp, fp, RegisterWidth::Word);
            b.store_slot(gp, FrameSlot::at(slot));
            b.store_slot(fp, FrameSlot::at(slot + 1));
            b.load_slot(fp, FrameSlot::at(slot + 1));
            b.mov_reg(gp, fp, RegisterWidth::Low32);
            b.store_slot(gp, FrameSlot::at(slot + 2));
            b.mov_reg(XMMS[(at + 1) % 16], fp, RegisterWidth::Low32);
            b.store_slot(XMMS[(at + 1) % 16], FrameSlot::at(slot + 3));
            b.mov_imm64(gp, pattern);
            b.mov_reg(fp, gp, RegisterWidth::Low32);
            b.store_slot(fp, FrameSlot::at(slot + 4));
            expected.extend([
                pattern,
                pattern,
                pattern & 0xFFFF_FFFF,
                pattern & 0xFFFF_FFFF,
                pattern & 0xFFFF_FFFF,
            ]);
        }
    }
    assert_eq!(
        capture(b, slots),
        expected
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

#[test]
fn binary32_sqrt_clears_destination_keeps_source() {
    let mut b = Assembler::default();
    b.open_frame(16 * 16 * 2);
    let mut slot = 0;
    let mut expected = Vec::new();
    for dst in XMMS {
        for src in XMMS {
            b.mov_imm64(Reg::Rax, u64::MAX);
            b.mov_reg(dst, Reg::Rax, RegisterWidth::Word);
            b.mov_imm32(Reg::Rax, 9.0f32.to_bits());
            b.mov_reg(src, Reg::Rax, RegisterWidth::Low32);
            b.float(
                Float {
                    format: Format::Binary32,
                    operation: Operation::Sqrt,
                },
                dst,
                src,
                None,
            );
            b.store_slot(dst, FrameSlot::at(slot));
            b.store_slot(src, FrameSlot::at(slot + 1));
            expected.extend([
                u64::from(3.0f32.to_bits()),
                u64::from(if dst == src { 3.0f32 } else { 9.0f32 }.to_bits()),
            ]);
            slot += 2;
        }
    }
    assert_eq!(
        capture(b, slot),
        expected
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

pub(super) fn capture(mut b: Assembler, slots: u32) -> Vec<u8> {
    b.mov_imm32(Reg::Rax, 1);
    b.mov_imm32(Reg::Rdi, 1);
    b.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    b.mov_imm32(Reg::Rdx, slots * 8);
    b.syscall();
    b.mov_imm32(Reg::Rax, 60);
    b.mov_imm32(Reg::Rdi, 0);
    b.syscall();
    execute(b.finish().unwrap())
}

fn execute(mut program: Allocated) -> Vec<u8> {
    use faun_machine::targets::ImageFile;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "faun-xmm-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let mut data = Program::default();
    program.place_constants(&mut data);
    let image = crate::linux::elf::image(
        &crate::encode(&program, 0),
        &data,
        faun_machine::targets::SymbolTable::Omitted,
    );
    ImageFile::Executable("").write(&image, &path).unwrap();
    let mut command = std::process::Command::new(&path);
    let output = unless_busy(|| command.output()).unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(output.status.success(), "{:?}", output.status);
    output.stdout
}

#[test]
fn xmm_memory_and_narrowing_keep_widths() {
    let mut b = Assembler::default();
    b.open_frame(16 * 4);
    b.mov_reg(Reg::R12, Reg::Rsp, RegisterWidth::Word);
    let mut expected = Vec::new();
    for (at, fp) in XMMS.into_iter().enumerate() {
        let slot = u32::try_from(at).unwrap() * 4;
        let displacement = i32::try_from(slot * 8).unwrap();
        b.mov_imm64(Reg::Rax, 0xFEED_C0DE_4110_0000);
        b.store_slot(Reg::Rax, FrameSlot::at(slot));
        b.load(MemoryWidth::Bits32, fp, Address::at(Reg::R12, displacement));
        b.store_slot(fp, FrameSlot::at(slot + 1));
        b.float(
            Float {
                format: Format::Binary32,
                operation: Operation::Sqrt,
            },
            fp,
            fp,
            None,
        );
        b.store(MemoryWidth::Bits32, fp, Address::at(Reg::R12, displacement));
        b.load(MemoryWidth::Word, fp, Address::at(Reg::R12, displacement));
        b.store_slot(fp, FrameSlot::at(slot + 2));
        b.mov_reg(fp, fp, RegisterWidth::Low32);
        b.store_slot(fp, FrameSlot::at(slot + 3));
        expected.extend([
            0xFEED_C0DE_4040_0000u64,
            0x4110_0000,
            0xFEED_C0DE_4040_0000,
            0x4040_0000,
        ]);
    }
    assert_eq!(
        capture(b, 64),
        expected
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one simultaneous cycle across both banks and two spill slots"
)]
fn mixed_copy_cycles_preserve_nan_payloads() {
    use faun_regalloc::parallel_copy::{Move, Place, plan};
    let mut b = Assembler::default();
    b.open_frame(6);
    let places = [
        Place::Register(Reg::Rax),
        Place::Register(Reg::Xmm15),
        Place::Frame(FrameSlot::at(2)),
        Place::Frame(FrameSlot::at(3)),
        Place::Register(Reg::R12),
        Place::Register(Reg::Xmm8),
    ];
    let patterns = [
        0x7FF8_0000_0000_1234,
        0xFFF0_0000_0000_5678,
        0x8000_0000_0000_0000,
        0x0000_0000_FFC0_1234,
        u64::MAX,
        1,
    ];
    for (place, pattern) in places.into_iter().zip(patterns) {
        b.mov_imm64(Reg::R10, pattern);
        match place {
            Place::Register(reg) => b.mov_reg(reg, Reg::R10, RegisterWidth::Word),
            Place::Frame(slot) => b.store_slot(Reg::R10, slot),
        }
    }
    let copies: Vec<_> = (0..places.len())
        .map(|at| Move::between(places[at], places[(at + 1) % places.len()]))
        .collect();
    let moves = plan(&copies, Reg::R11).unwrap();
    for movement in moves.moves() {
        match (movement.source, movement.destination) {
            (Place::Register(src), Place::Register(dst)) => {
                b.mov_reg(dst, src, RegisterWidth::Word);
            }
            (Place::Register(src), Place::Frame(dst)) => b.store_slot(src, dst),
            (Place::Frame(src), Place::Register(dst)) => b.load_slot(dst, src),
            (Place::Frame(src), Place::Frame(dst)) => {
                b.load_slot(Reg::R11, src);
                b.store_slot(Reg::R11, dst);
            }
        }
    }
    for (at, place) in places.into_iter().enumerate() {
        if let Place::Register(reg) = place {
            b.store_slot(reg, FrameSlot::at(u32::try_from(at).unwrap()));
        }
    }
    let mut expected = patterns;
    expected.rotate_right(1);
    assert_eq!(
        capture(b, 6),
        expected
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

#[test]
fn rejects_wrong_register_banks() {
    let mut b = Assembler::default();
    b.mov_imm64(Reg::Xmm8, 0);
    assert!(b.finish().unwrap_err().contains("register banks"));
    let mut b = Assembler::default();
    b.store(MemoryWidth::Byte, Reg::Xmm0, Address::at(Reg::Rax, 0));
    assert!(b.finish().unwrap_err().contains("register banks"));
    let mut b = Assembler::default();
    b.float(
        Float {
            format: Format::Binary64,
            operation: Operation::Add,
        },
        Reg::Xmm1,
        Reg::Xmm0,
        Some(Reg::Rdx),
    );
    assert!(b.finish().unwrap_err().contains("register banks"));
}

/// Reading the bit pattern as input keeps every operand live in the frontend.
fn difference_program(format: Format, expression: &str) -> Program {
    use faun_machine::targets::prepare;
    let bits = format.bits();
    let bytes = if bits == 32 {
        "a,b,c,d"
    } else {
        "a,b,c,d,e,f,g,h"
    };
    let source = format!(
        r"
import faun.host {{Host}}
import faun {{Succ}}
orbit : (F{bits}, Nat) -> Bool
orbit(x, n) -> (
  if ({expression}).sign_bit() return False
  n is Succ(left) else return True
  orbit(x + 1.0, left)
)
main!(host) -> (
  read = host.stdin.read_some!({})
  read is Ok(Data([{bytes}])) else return host.exit!(255)
  x = F{bits}.of_bits(U{bits}.of_le_bytes({bytes}))
  args = host.args!()
  host.exit!(orbit(x, args.size() - 1).select(0, 1))
)
",
        bits / 8
    );
    let target = crate::X86_64_LINUX;
    prepare(&target, &super::faun::lower(&source, &target).unwrap())
        .unwrap()
        .into_program()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DifferenceLowering {
    DirectCompare,
    Subtract,
}

struct DifferenceCase {
    expression: String,
    left: Option<u64>,
    right: Option<u64>,
    lowering: DifferenceLowering,
}

impl DifferenceCase {
    const fn new(
        expression: String,
        left: Option<u64>,
        right: Option<u64>,
        lowering: DifferenceLowering,
    ) -> Self {
        Self {
            expression,
            left,
            right,
            lowering,
        }
    }
}

fn checked_difference_program(
    format: Format,
    expression: &str,
    lowering: DifferenceLowering,
) -> Program {
    let bits = format.bits();
    let p = difference_program(format, expression);
    let code = crate::linux::tests::allocate(&p).unwrap();
    assert_eq!(
        code.instructions()
            .iter()
            .any(|i| matches!(i, Inst::FloatCompare { bits: w, .. } if *w == bits)),
        lowering == DifferenceLowering::DirectCompare,
        "{format:?} {expression}"
    );
    p
}

fn difference_sign(format: Format, left: u64, right: u64) -> i32 {
    let sub = Float {
        format,
        operation: Operation::Sub,
    };
    let diff = sub.calculate(&[left, right]);
    let nan = match format {
        Format::Binary32 => f32::from_bits(u32::try_from(diff).unwrap()).is_nan(),
        Format::Binary64 => f64::from_bits(diff).is_nan(),
    };
    i32::from(!nan && diff >> (format.bits() - 1) != 0)
}

fn difference_cases(bits: u16, four: u64, sign: u64) -> [DifferenceCase; 5] {
    use DifferenceLowering::{DirectCompare, Subtract};
    let neg_zero = format!("F{bits}.of_bits(U{bits}.wrap({sign}))");
    [
        DifferenceCase::new("4.0 - x".to_owned(), Some(four), None, DirectCompare),
        DifferenceCase::new("0.0 - x".to_owned(), Some(0), None, DirectCompare),
        DifferenceCase::new(format!("x - {neg_zero}"), None, Some(sign), DirectCompare),
        DifferenceCase::new(format!("{neg_zero} - x"), Some(sign), None, Subtract),
        DifferenceCase::new("x - 0.0".to_owned(), None, Some(0), Subtract),
    ]
}

/// A direct compare is right only where the difference cannot be negative zero.
#[test]
fn difference_sign_uses_direct_compare() {
    for format in [Format::Binary32, Format::Binary64] {
        let bits = format.bits();
        let four = if bits == 32 {
            u64::from(4.0_f32.to_bits())
        } else {
            4.0_f64.to_bits()
        };
        let sign = 1 << (bits - 1);
        for DifferenceCase {
            expression,
            left,
            right,
            lowering,
        } in difference_cases(bits, four, sign)
        {
            let p = checked_difference_program(format, &expression, lowering);
            for x in scalar_patterns(format).iter().copied().chain([
                four - 1,
                four,
                four + 1,
                sign | 1,
                sign | scalar_patterns(format)[10],
            ]) {
                let expected = difference_sign(format, left.unwrap_or(x), right.unwrap_or(x));
                let input = x.to_le_bytes();
                assert_eq!(
                    super::shared::execute_with_input(&p, &input[..usize::from(bits / 8)]).0,
                    expected,
                    "{expression} at {x:#x}"
                );
            }
        }
    }
}

#[test]
fn binary_floats_keep_their_left_operand_from_v3() {
    if !std::is_x86_feature_detected!("avx") {
        return;
    }
    let mut b = Assembler::default();
    b.open_frame(32);
    let mut expected = Vec::new();
    let mut slot = 0;
    for format in [Format::Binary32, Format::Binary64] {
        let patterns = scalar_patterns(format);
        for operation in [
            Operation::Add,
            Operation::Sub,
            Operation::Mul,
            Operation::Div,
        ] {
            let float = Float { format, operation };
            let left = patterns[5]; // -3
            b.float_constant(Reg::Xmm13, left);
            // Overwrite the right operand with both VEX prefix lengths.
            for (right, value) in [(Reg::Xmm1, patterns[1]), (Reg::Xmm9, patterns[4])] {
                b.float_constant(right, value);
                b.float(float, right, Reg::Xmm13, Some(right));
                b.store_slot(right, FrameSlot::at(slot));
                slot += 1;
                expected.push(float.calculate(&[left, value]));
            }
            b.float_with_constant(float, Reg::Xmm10, Reg::Xmm13, 1);
            b.store_slot(Reg::Xmm10, FrameSlot::at(slot));
            b.store_slot(Reg::Xmm13, FrameSlot::at(slot + 1));
            slot += 2;
            expected.extend([float.calculate(&[left, 1]), left]);
        }
    }
    assert_eq!(
        capture(b, slot),
        expected
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    );
}

/// Where `kernel` reads its numbers, each a pattern's place in
/// [`scalar_patterns`].
const CELLS: [usize; 8] = [3, 5, 4, 5, 6, 3, 4, 4];

/// What `kernel` computes from `x` and the cells: a sum, a product whose
/// left operand is loaded, a difference, a quotient, a square root, a
/// difference a loaded number is taken from, and a sum with a number whose
/// cell is overwritten after it is loaded.
fn memory_results(format: Format, x: u64) -> [u64; 7] {
    let cell = |at: usize| scalar_patterns(format)[CELLS[at]];
    let of = |operation, operands: &[u64]| Float { format, operation }.calculate(operands);
    [
        of(Operation::Add, &[x, cell(0)]),
        of(Operation::Mul, &[cell(1), x]),
        of(Operation::Sub, &[x, cell(2)]),
        of(Operation::Div, &[x, cell(3)]),
        of(Operation::Sqrt, &[cell(4)]),
        of(Operation::Sub, &[cell(5), x]),
        of(Operation::Add, &[x, cell(6)]),
    ]
}

fn memory_kernel(b: &mut Builder, format: Format, address: ValueId, x: ValueId) {
    let class = Class::fixed(format.bits());
    let width = match format {
        Format::Binary32 => Width::Bits32,
        Format::Binary64 => Width::Word,
    };
    let cell = |b: &mut Builder, at: i32| b.load_as(width, address, Offset::Bytes(at * 8), class);
    let of = |operation| Float { format, operation };
    let loaded = cell(b, 0);
    let sum = b.float(of(Operation::Add), &[x, loaded]);
    let loaded = cell(b, 1);
    let product = b.float(of(Operation::Mul), &[loaded, x]);
    let loaded = cell(b, 2);
    let difference = b.float(of(Operation::Sub), &[x, loaded]);
    let loaded = cell(b, 3);
    let quotient = b.float(of(Operation::Div), &[x, loaded]);
    let loaded = cell(b, 4);
    let root = b.float(of(Operation::Sqrt), &[loaded]);
    let loaded = cell(b, 5);
    let taken = b.float(of(Operation::Sub), &[loaded, x]);
    let loaded = cell(b, 6);
    b.store(width, address, Offset::Bytes(48), x);
    let late = b.float(of(Operation::Add), &[x, loaded]);
    let loaded = cell(b, 7);
    let below = b.compare(Relation::FloatNotAbove(format), x, loaded);
    let below = b.convert(Class::Word, below);
    b.ret(&[sum, product, difference, quotient, root, taken, late, below]);
}

/// A binary32 cell has other bits above it, which no read may take in.
fn memory_operands(format: Format, x: u64, not_above: bool) -> Program {
    let class = Class::fixed(format.bits());
    let above = match format {
        Format::Binary32 => 0xDEAD_BEEF_0000_0000,
        Format::Binary64 => 0,
    };
    let (mut program, main) = Program::new("float memory");
    program.bind_word(WordWidth::new(64)).unwrap();
    let cells: Vec<u8> = CELLS
        .iter()
        .flat_map(|&at| (scalar_patterns(format)[at] | above).to_le_bytes())
        .collect();
    let memory = program.global(&cells);
    let mut results = vec![class; 7];
    results.push(Class::Word);
    let kernel = program.declare("kernel", &[Class::Address, class], &results);
    program.define(kernel, |b, args| {
        memory_kernel(b, format, args[0], args[1]);
    });
    program.define(main, |b, _| {
        let address = b.address_of(memory);
        let input = b.constant(class, x);
        let results = b.call(kernel, &[address, input]);
        let expected = b.constant(Class::Word, u64::from(not_above));
        let mut passed = b.compare(Relation::Equal, results[7], expected);
        for (&result, expected) in results.iter().zip(memory_results(format, x)) {
            let equal = equal_pattern(b, result, expected, format);
            passed = b.binary(Binary::And, passed, equal);
        }
        let one = b.constant(Class::fixed(1), 1);
        let bad = b.binary(Binary::Xor, passed, one);
        b.ret(&[bad]);
    });
    program
}

#[test]
fn operations_read_from_memory_a_number_loaded_for_them_alone() {
    use crate::{FramePointers, Level, Options};

    for format in [Format::Binary32, Format::Binary64] {
        let patterns = scalar_patterns(format);
        // -3 and 1 are not above the 1 and a bit they are compared with.
        for (x, not_above) in [
            (patterns[5], true),
            (patterns[3], true),
            (patterns[6], false),
        ] {
            assert_eq!(status(&memory_operands(format, x, not_above)), 0);
        }
        let program = memory_operands(format, patterns[5], true);
        for level in Level::ALL {
            let options = Options {
                frame_pointers: FramePointers::Omitted,
                level,
            };
            let code = crate::linux::allocate(&program, options).unwrap();
            let insts = code.instructions();
            let count = |wanted: fn(&&Inst) -> bool| insts.iter().filter(wanted).count();
            // Only VEX lets a product keep the operand that is not loaded
            // and put its result where the loaded one would have been.
            let untied = usize::from(level >= Level::V3);
            assert_eq!(
                count(|inst| matches!(inst, Inst::FloatLoad { .. })),
                4 + untied
            );
            assert_eq!(
                count(|inst| matches!(inst, Inst::FloatCompareLoad { .. })),
                1
            );
            // A difference keeps the number it takes from in a register,
            // and a store may have changed what an earlier load read.
            assert_eq!(
                count(|inst| matches!(
                    inst,
                    Inst::Load {
                        from: Memory::At(_),
                        ..
                    }
                )),
                3 - untied
            );
        }
    }
}

/// `whole + power`, as a float, less `power`: the whole number itself, where
/// it fits below the power's fraction and `offset` is nothing.
fn offset_by_a_power(format: Format, whole: Class, offset: u64, cases: &[u64]) -> Program {
    let fraction = fraction_bits(format);
    let power = format.power_of_two(fraction);
    let class = Class::fixed(format.bits());
    let sub = Float {
        format,
        operation: Operation::Sub,
    };
    let (mut program, main) = Program::new("whole numbers as floats");
    let converted = program.declare("converted", &[whole], &[class]);
    program.define(converted, |b, args| {
        let added = b.constant(class, power + offset);
        let power = b.constant(class, power);
        let sum = b.binary_at(class, Binary::Add, args[0], added);
        let result = b.float(sub, &[sum, power]);
        b.ret(&[result]);
    });
    program.define(main, |b, _| {
        let mut failed = b.constant(Class::Word, 0);
        for &case in cases {
            let input = b.constant(whole, case);
            let result = b.call_one(converted, &[input]);
            let result = b.convert(Class::Word, result);
            let expected = b.constant(Class::Word, less_a_power(format, offset + case));
            let differs = b.binary(Binary::Xor, result, expected);
            failed = b.binary(Binary::Or, failed, differs);
        }
        let zero = b.constant(Class::Word, 0);
        let failed = b.compare(Relation::Less, zero, failed);
        b.ret(&[failed]);
    });
    program
}

/// The pattern of the float `power + added`, as patterns, less `power`.
fn less_a_power(format: Format, added: u64) -> u64 {
    let power = format.power_of_two(fraction_bits(format));
    match format {
        Format::Binary32 => {
            let [sum, power] = [power + added, power]
                .map(|pattern| f32::from_bits(u32::try_from(pattern).unwrap()));
            u64::from((sum - power).to_bits())
        }
        Format::Binary64 => (f64::from_bits(power + added) - f64::from_bits(power)).to_bits(),
    }
}

const fn fraction_bits(format: Format) -> u16 {
    match format {
        Format::Binary32 => 23,
        Format::Binary64 => 52,
    }
}

/// One instruction converts a whole number the format's fraction holds. A
/// wider one may round, and any other sum is not the number.
#[test]
fn a_small_whole_number_becomes_a_float_in_one_instruction() {
    for format in [Format::Binary32, Format::Binary64] {
        let fraction = fraction_bits(format);
        let largest = (1 << fraction) - 1;
        let converts = |bits, offset, cases: &[u64]| {
            let program = offset_by_a_power(format, Class::fixed(bits), offset, cases);
            let allocated = crate::linux::tests::allocate(&program).unwrap();
            assert_eq!(status(&program), 0, "{format:?} {bits} {offset}");
            allocated
                .instructions()
                .iter()
                .any(|inst| matches!(inst, Inst::FloatOfWhole { .. }))
        };
        assert!(converts(8, 0, &[0, 1, 255]));
        assert!(converts(fraction, 0, &[0, 1, largest - 1, largest]));
        assert!(!converts(
            fraction + 1,
            0,
            &[0, largest, largest + 1, largest + 2]
        ));
        assert!(!converts(8, 1, &[0, 1, 255]));
    }
}
