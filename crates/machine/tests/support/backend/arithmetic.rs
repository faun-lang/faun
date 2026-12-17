use super::{
    Binary, Class, LADDER, Op, Program, TARGET, ValueId, bytes, execute, execute_counts,
    expressions, optimized, programs, read, read_unoptimized, status,
};
use faun_machine::targets::Target as _;

#[test]
fn emits_same_image_for_folded_constant() {
    let known = read(
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           two = 2
           host.exit!(U8.wrap(two * two))
         )",
    )
    .expect("a program");
    let four = read(
        "import std.host {Host}

         main! : Host => []
         main!(host) -> host.exit!(4)",
    )
    .expect("a program");
    assert_eq!(status(&known), 4);
    assert_eq!(bytes(&known), bytes(&four));
}

#[test]
fn omits_unreachable_functions_from_image() {
    let reached = "import std.host {Host}

                   double : Nat -> Nat
                   double(n) -> n + n

                   main! : Host => []
                   main!(host) -> host.exit!(U8.wrap(double(2)))";
    let spare = format!(
        "{reached}

         quadruple : Nat -> Nat
         quadruple(n) -> double(double(n))

         quadruple_again : Nat -> Nat
         quadruple_again(n) -> quadruple(quadruple(n))"
    );
    let machine = read(reached).expect("a program");
    let spare = read(&spare).expect("a program");
    assert_eq!(status(&machine), 4);
    assert_eq!(bytes(&spare), bytes(&machine));
}

#[test]
fn encodes_successor_chain_as_scalar() {
    let chain = |depth: usize| {
        let text = format!(
            "import std.host {{Host}}\nimport std {{Succ}}\n\nmain! : Host => []\nmain!(host) -> host.exit!(U8.wrap({}0{}))",
            "Succ(".repeat(depth),
            ")".repeat(depth)
        );
        read(&text).expect("a program")
    };
    assert_eq!(status(&chain(4)), 4);
    assert_eq!(status(&chain(40)), 40);
    assert_eq!(bytes(&chain(40)).len(), bytes(&chain(4)).len());
}

#[test]
fn lowers_constructed_barb_to_native_arithmetic() {
    let barb = programs::two_and_two_in_barb();
    let routines = TARGET.routines();
    let facts = faun_machine::ir::barb_target(&barb, &routines);
    let built = barb::test_support::unoptimized(barb, &facts);
    let machine = faun_machine::ir::lower(&built, &routines).expect("a representable program");
    // Recognized addition becomes an instruction; only the entry survives.
    assert_eq!(
        machine
            .functions()
            .iter()
            .filter_map(faun_machine::ir::Function::body)
            .count(),
        1
    );
    assert_eq!(status(&machine), 4);
}

#[test]
fn folds_constants_in_guarded_runtime_arithmetic() {
    for case in expressions::CASES {
        // Normal reading keeps every optimization enabled. The guard must
        // prove scalar bounds even on targets with runtime Natural support.
        let program = read(&case.source()).expect("a guarded source expression");
        assert!(
            (0..program.values_count()).all(|at| program.class(ValueId::at(at)) != Class::Natural),
            "{case:?}: guarded arithmetic should not need runtime naturals"
        );
        let instructions: Vec<_> = program
            .functions()
            .iter()
            .filter_map(faun_machine::ir::Function::body)
            .flat_map(|body| program.walk_within(body))
            .collect();
        assert!(
            instructions
                .iter()
                .any(|(op, _)| matches!(op, Op::Binary { .. })),
            "{case:?}: runtime arithmetic must survive folding"
        );
        assert!(
            !has_constant_only_multiply(&program, &instructions),
            "{case:?}: constant-only multiplication must fold"
        );
        // Counting the arguments builds their list, whose storage only a
        // prepared program holds.
        let prepared = TARGET
            .prepare(&program)
            .expect("this target must support the test program");
        let results = execute_counts(&prepared, expressions::COUNTS);
        for (&argc, (status, stdout)) in expressions::COUNTS.iter().zip(results) {
            assert_eq!(status, case.expected(argc), "{case:?}, argc={argc}");
            assert!(stdout.is_empty(), "{case:?}, argc={argc}: {stdout:?}");
        }
    }
}

/// A `U64`'s sum, difference and product are taken modulo 2^64, and the
/// exact answer of each can pass sixty-four bits: they are evaluated at
/// sixty-four bits all the same, wrapping, with no natural anywhere, and
/// answer what the ring does on every target. One argument and three: a
/// product past the word, and a difference below zero, each answering
/// its top six bits, which every bit below carries into.
#[test]
fn wraps_u64_arithmetic() {
    let program = read(
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = U64.wrap(args.len())
           state = n * 0x5851f42d4c957f2d + 0x14057b7ef767814f
           below = n - 2
           mixed = (state ^ below) * 0x100000001b3 - state
           host.exit!(U8.wrap(mixed.shift_right(58)))
         )",
    )
    .expect("a program of words");
    assert!(
        (0..program.values_count()).all(|at| program.class(ValueId::at(at)) != Class::Natural),
        "a word's arithmetic should not need runtime naturals"
    );
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let results = execute_counts(&program, &[1, 3]);
    let statuses: Vec<_> = results.iter().map(|(status, _)| *status).collect();
    assert_eq!(statuses, [31, 18]);
}

/// A word's `wrap` takes a natural modulo a power of two, and
/// keeping the bits below it is reading the natural's low word: no
/// remainder is left to work out, and the words answer what the ring does
/// on every target, for a natural below 2^64 and one past it. The status
/// is halved, since wasmtime rejects one past 125.
#[test]
fn truncates_nat_conversions_to_low_bits() {
    let program = read(
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = (args.len() - 1) * 0x1000000000000000000 + 0xfedcba9876543210 + args.len()
           small = U8.wrap(n).to_nat() + U16.wrap(n).to_nat()
           word = U32.wrap(n).shift_right(24).to_nat() + U64.wrap(n).shift_right(56).to_nat()
           host.exit!(U8.wrap(small + word).shift_right(1))
         )",
    )
    .expect("a program of words");
    let body = program.function(program.entry()).body().expect("a body");
    let remainders = program
        .every(body)
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Mod,
                    ..
                }
            )
        })
        .count();
    assert_eq!(remainders, 0, "keeping the low bits should not divide");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let statuses: Vec<_> = execute_counts(&program, &[1, 3])
        .into_iter()
        .map(|(status, _)| status)
        .collect();
    assert_eq!(statuses, [low_bits_status(1), low_bits_status(3)]);
}

/// What `truncates_nat_conversions_to_low_bits` answers for a count,
/// worked out by the host.
fn low_bits_status(count: u128) -> i32 {
    let n = (count - 1) * (1 << 72) + 0xfedc_ba98_7654_3210 + count;
    let small = n % (1 << 8) + n % (1 << 16);
    let word = ((n % (1 << 32)) >> 24) + ((n % (1 << 64)) >> 56);
    i32::try_from(((small + word) % 256) >> 1).expect("a byte")
}

fn has_constant_only_multiply(program: &Program, instructions: &[(&Op, &[ValueId])]) -> bool {
    let mut constants = vec![false; program.values_count()];
    for (op, results) in instructions {
        if matches!(op, Op::Constant { .. } | Op::NaturalConstant(_)) {
            constants[results[0].index()] = true;
        }
    }
    instructions.iter().any(|(op, _)| {
        matches!(
            op,
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } if constants[left.index()] && constants[right.index()]
        )
    })
}

/// A number with no bound, evaluated and written in decimal: past what any
/// word holds, so every target reaches for its natural runtime.
#[test]
fn prints_factorial_beyond_machine_width() {
    let program = read(
        "import std.host {Host}
         import std {Succ}

         fact : (Nat, Nat) -> Nat
         fact(0, acc) -> acc
         fact(Succ(n), acc) -> fact(n, acc * (n + 1))

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           said = host.stdout.write_all!(\"${fact(args.len() + 29, 1)}\\n\".to_utf8())
           host.exit!(0)
         )",
    )
    .expect("a program with an unbounded number");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute(&program),
        (0, "265252859812191058636308480000000\n".to_owned())
    );
}

/// A function holding more at once than an index register reaches in a
/// small machine's frame: two hundred values, each the count times a
/// number of its own, all wanted after a call, then added up.
#[test]
fn preserves_large_frames_across_calls() {
    const ELEMENT_COUNT: u64 = 200;
    let (mut program, main) = Program::new("main");
    let argument_count = programs::declare_argument_count(&mut program);
    let echo = program.declare("echo", &[Class::Word], &[Class::Word]);
    program.define(echo, |b, params| b.ret(&[params[0]]));
    program.define(main, |b, _| {
        let argc = b.call_one(argument_count, &[]);
        let argc = b.convert(Class::Word, argc);
        let items: Vec<_> = (1..=ELEMENT_COUNT)
            .map(|at| {
                let at = b.constant(Class::Word, at);
                b.binary(Binary::Mul, argc, at)
            })
            .collect();
        // A call, which each held value outlives, so none can sit anywhere
        // a callee might write.
        let echoed = b.call_one(echo, &[argc]);
        let total = items
            .iter()
            .fold(echoed, |total, &value| b.binary(Binary::Add, total, value));
        // A status wasmtime passes on is below 126.
        let modulus = b.constant(Class::Word, 97);
        let status = b.binary(Binary::Mod, total, modulus);
        b.ret(&[status]);
    });
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    // One argument: one, and one to two hundred, is 20101.
    let expected = (1 + ELEMENT_COUNT * (ELEMENT_COUNT + 1) / 2) % 97;
    assert_eq!(execute(&program).0, i32::try_from(expected).unwrap());
}

/// A number past what the word holds is held as words, and answers what it
/// would whole: a sum, a product, a difference, a quotient by a small number
/// and an order, each past sixteen bits, which the 6502's word is.
#[test]
fn computes_wide_numbers_using_multiple_words() {
    let program = read(
        "import std.host {Host}

         above : (Nat, Nat) -> Nat
         above(x, limit) if x > limit then 1
         above(_, _) -> 0

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() + 70000
           m = n + n
           p = n * 3
           d = p - n
           q = p / 7
           host.exit!(U8.wrap(above(m, 140001) + 2 * above(p, 210002) + 4 * above(d, 140001) + 8 * above(q, 30000) + 16 * above(m, 140002)))
         )",
    )
    .expect("a program with numbers wider than a small word");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    // One argument: 70001, twice 140002, thrice 210003, less once 140002,
    // over seven 30000.
    assert_eq!(execute(&program).0, 7);
}

/// A known string is laid out once, however long: its bytes are in the
/// image as they are, so a longer one costs its bytes and nothing more, and
/// a walk over it reads them there.
#[test]
fn stores_long_string_once() {
    let program = |length: usize| {
        let source = format!(
            "import std.host {{Host}}

             found : Bool -> Nat
             found(True) -> 1
             found(False) -> 0

             main! : Host => []
             main!(host) -> (
               bytes = \"{}b\".to_utf8()
               host.exit!(U8.wrap(found(bytes.contains(98)) * 100 + bytes.len() % 100))
             )",
            "a".repeat(length)
        );
        let program = read(&source).expect("a program holding a long string");
        TARGET
            .prepare(&program)
            .expect("this target must support the test program")
    };
    let (short, long) = (program(1000), program(4000));
    let grown = bytes(&long).len() - bytes(&short).len();
    assert!(grown < 2 * 3000, "3000 more bytes of text took {grown}");
    assert_eq!(execute(&long).0, 101);
}

/// The example reads a count nothing knows that allocates nothing; here it
/// counts its arguments instead, so each count takes the guard's other way.
/// Building the list of arguments needs storage, so the program is prepared
/// before it runs.
#[test]
fn evaluates_expression_example_from_argc() {
    let source = include_str!("../examples/expressions.fn");
    let unknown = "wrote = host.stdout.write!([])\n  count = wrote.ok_or(0) + 1";
    assert!(source.contains(unknown));
    let source = source.replace(unknown, "args = host.args!()\n  count = args.len()");
    let program = TARGET
        .prepare(&read(&source).unwrap())
        .expect("this target must support the test program");
    let counts = [1, 2, 3, 31, 32, 33];
    for (argc, (status, stdout)) in counts.into_iter().zip(execute_counts(&program, &counts)) {
        let expected = if argc < 32 {
            2 * i32::from(argc) + 2
        } else {
            0
        };
        assert_eq!(status, expected, "argc={argc}");
        assert!(stdout.is_empty());
    }
}

/// A known-zero scalar is still an argument, a result and a branch result.
/// Computing it calls argc again: knowing the result must not erase that
/// call.
const ZERO_WIDTH: &str = "import std.host {Host}
                          import std {Succ}

                          keep_zero! : (Host, Nat) => Nat
                          keep_zero!(host, n) -> (
                            args = host.args!()
                            observed = args.len()
                            n
                          )

                          select_zero! : (Host, Bool) => Nat
                          select_zero!(host, False) -> keep_zero!(host, 0)
                          select_zero!(host, True) -> keep_zero!(host, 0)

                          zero_or_one : (Bool, Nat) -> Nat
                          zero_or_one(False, n) -> n
                          zero_or_one(True, n) -> Succ(n)

                          main! : Host => []
                          main!(host) -> (
                            args = host.args!()
                            count = args.len()
                            first = count.equals(1)
                            z = select_zero!(host, first)
                            host.exit!(U8.wrap(zero_or_one(first, z)))
                          )";

#[test]
fn passes_zero_width_scalars_through_calls_and_joins() {
    let source = ZERO_WIDTH;
    for optimized in [true, false] {
        let program = if optimized {
            read(source).unwrap()
        } else {
            // Inlining would remove the calls and joins this is about.
            read_unoptimized(source).unwrap()
        };
        assert!(
            (0..program.values_count())
                .any(|at| { program.class(ValueId::at(at)) == Class::fixed(0) })
        );
        // Unoptimized, the host is forwarded whole, arguments and all.
        let program = TARGET
            .prepare(&program)
            .expect("this target must support the test program");
        let counts = [1, 2, 3, 33];
        for (argc, (status, stdout)) in counts.into_iter().zip(execute_counts(&program, &counts)) {
            assert_eq!(
                status,
                i32::from(argc == 1),
                "argc={argc}, optimized={optimized}"
            );
            assert!(stdout.is_empty());
        }
    }
}

#[test]
fn computes_arithmetic_at_odd_width_boundaries() {
    // Parameters force runtime selection; callees compare the full result.
    for bits in [0, 1, 2, 3, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64] {
        if bits > TARGET.word() {
            continue;
        }
        for op in [
            Binary::Monus,
            Binary::Mul,
            Binary::Div,
            Binary::Mod,
            Binary::And,
            Binary::Or,
            Binary::Xor,
        ] {
            assert_eq!(
                status(&programs::arithmetic::boundaries(bits, op)),
                0,
                "{bits} {op:?}"
            );
        }
    }
    // Through the machine passes, because a shift is what they make of a
    // product by a power of two and nothing writes one directly.
    assert_eq!(
        status(&optimized(&programs::arithmetic::shifts_by_powers_of_two())),
        0
    );
    assert_eq!(status(&programs::arithmetic::doubles_across_bytes()), 0);
    assert_eq!(
        status(&programs::arithmetic::doubles_then_reads_the_same_number()),
        0
    );
    assert_eq!(status(&programs::arithmetic::byte_products()), 0);
    assert_eq!(status(&programs::arithmetic::widened_byte_average()), 0);
    assert_eq!(status(&programs::arithmetic::odd_conversion()), 0);
    assert_eq!(status(&programs::arithmetic::zero_conversion()), 0);
    assert_eq!(status(&programs::arithmetic::adds_constants_to_zero()), 0);
    assert_eq!(status(&programs::arithmetic::narrows_across_calls()), 0);
    assert_eq!(status(&programs::arithmetic::preserves_host_count()), 0);
}

#[test]
fn divides_by_zero_a_call_returned() {
    assert_eq!(
        status(&programs::arithmetic::divides_by_a_later_call_result()),
        0
    );
}

#[test]
fn narrows_before_a_conversion_that_keeps() {
    assert_eq!(
        status(&programs::arithmetic::narrows_before_a_conversion_that_keeps()),
        0
    );
}

/// Shifts by a distance the program is passed: one instruction where a
/// target has one and the distance is known to be below its word, and a
/// loop of one-place shifts otherwise, wider than a word among them.
#[test]
fn shifts_by_runtime_distances() {
    for bits in [1, 2, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64] {
        if bits > TARGET.word() {
            continue;
        }
        let max = u64::MAX >> (64 - bits);
        let top = u64::from(bits - 1);
        // A count read at run time may reach the width and pass it, which a
        // machine's shift instruction takes modulo its own width.
        let past: Vec<u64> = [
            u64::from(bits),
            u64::from(bits) + 1,
            2 * u64::from(bits),
            max,
        ]
        .into_iter()
        .filter(|&by| by <= max)
        .collect();
        for op in [Binary::ShiftUp, Binary::ShiftDown] {
            let mut pairs = vec![(0, 0), (max, 0), (1, top), (0, top), (max, top)];
            let moved = if op == Binary::ShiftUp { 0 } else { max };
            pairs.extend(past.iter().map(|&by| (moved, by)));
            if op == Binary::ShiftUp {
                pairs.retain(|&(value, by)| {
                    u32::try_from(by)
                        .ok()
                        .and_then(|by| value.checked_shl(by))
                        .is_some_and(|moved| moved <= max && moved >> by == value)
                });
                pairs.push((max >> top, top));
            }
            let program = programs::arithmetic::cases(bits, op, &pairs);
            let prepared = TARGET
                .prepare(&program)
                .expect("this target must support the test program");
            assert_eq!(status(&prepared), 0, "{bits} {op:?}");
        }
    }
}

#[test]
fn saturates_runtime_subtraction_across_bytes() {
    for bits in [8, 9, 16, 32, 64] {
        if bits > TARGET.word() {
            continue;
        }
        let max = u64::MAX >> (64 - bits);
        let mut pairs = vec![
            (0, 0),
            (0, 1),
            (1, 0),
            (5, 5),
            (4, 5),
            (6, 5),
            (255, 256),
            (256, 255),
            (256, 256),
            (511, 256),
            (256, 1),
            (1, 256),
            (max, max),
            (max - 1, max),
            (max, max - 1),
            (max, 0),
            (0, max),
        ];
        pairs.retain(|&(left, right)| left <= max && right <= max);
        for chunk in pairs.chunks(8) {
            assert_eq!(
                status(&programs::arithmetic::cases(bits, Binary::Monus, chunk)),
                0,
                "{bits} {chunk:?}"
            );
        }
    }
}

#[test]
fn computes_runtime_arithmetic_for_varied_inputs() {
    // Deterministic 16-bit inputs, checked by the host's unsigned model.
    let mut seed = 0xD371u16;
    let pairs: Vec<_> = (0..64)
        .map(|_| {
            seed = seed.wrapping_mul(25173).wrapping_add(13849);
            let left = u64::from(seed);
            seed = seed.wrapping_mul(25173).wrapping_add(13849);
            (left, u64::from(seed))
        })
        .collect();
    for op in [
        Binary::Mul,
        Binary::Div,
        Binary::Mod,
        Binary::And,
        Binary::Or,
        Binary::Xor,
    ] {
        let inputs: Vec<_> = pairs
            .iter()
            .map(|&(a, b)| {
                if op == Binary::Mul {
                    (a & 255, b & 255)
                } else {
                    (a, b)
                }
            })
            .collect();
        for chunk in inputs.chunks(8) {
            assert_eq!(
                status(&programs::arithmetic::cases(16, op, chunk)),
                0,
                "{op:?} {chunk:?}"
            );
        }
    }
}

#[test]
fn preserves_early_returns_and_skips_effects() {
    for condition in [0, 1] {
        for p in [
            programs::control::entry_returns(condition),
            programs::control::function_returns(condition),
        ] {
            assert_eq!(status(&p), if condition == 0 { 17 } else { 42 });
        }
        let (status, output) = execute(&programs::control::early_success(condition));
        assert_eq!(status, 0);
        assert_eq!(output, if condition == 0 { "continued\n" } else { "" });
    }
}

#[test]
fn resolves_interleaved_external_and_internal_calls() {
    let (status, stdout) = execute(&programs::external::interleaved());
    assert_eq!(status, 42);
    assert_eq!(stdout, "externals\n");
}

/// The simplest programs there are, from the tier a program arrives at.
///
/// And what each of them answers, since a size nothing checks the meaning of
/// is a size anybody can reach by writing the wrong program.
#[test]
fn runs_every_rung_across_argument_counts() {
    // The last is far past the guard, and makes a host that lays the
    // arguments out itself write a couple of hundred bytes below wherever it
    // was told the stack is, rather than a handful. A stack pointing at the
    // wrong place shows up there and not at three arguments.
    //
    // It is 62 because every answer has to come back as an exit status:
    // twice the count is the largest of them, and wasmtime rejects to report
    // a status of 126 or above.
    const COUNTS: &[u16] = &[1, 3, 4, 5, 62];
    for (name, text) in LADDER {
        let program = read(text).unwrap_or_else(|e| panic!("{name}: {e}"));
        let program = TARGET
            .prepare(&program)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        for (&argc, (status, stdout)) in COUNTS.iter().zip(execute_counts(&program, COUNTS)) {
            let said = if name == "a greeting" {
                "Hello, world!"
            } else {
                ""
            };
            assert_eq!(stdout, said, "{name}, argc={argc}");
            let expected = match name {
                "the count" => i32::from(argc),
                // Four past the count, and twice it, each keeping every bit
                // below the eighth and throwing the rest away.
                "the count and a constant" => i32::from(argc.wrapping_add(4) % 256),
                "the low bits of a sum" => i32::from(argc.wrapping_mul(2) % 256),
                // `a = n + 3`, `b = a ^ n`, then `a + b`.
                "a shared intermediate" if argc < 32 => {
                    let a = i32::from(argc) + 3;
                    a + (a ^ i32::from(argc))
                }
                // One to the count, added up.
                "a count down" if argc < 12 => i32::from(argc * (argc + 1) / 2),
                "a constant" | "a shared intermediate" | "a count down" | "a greeting" => 0,
                // Under the ceiling, the count, and four past it where the
                // rung asks for that. At or above it neither guarded rung
                // has the bits to say anything, so both leave with zero.
                "the count under a guard" if argc < 4 => i32::from(argc),
                _ if argc < 4 => i32::from(argc) + 4,
                _ => 0,
            };
            assert_eq!(status, expected, "{name}, argc={argc}");
        }
    }
}
