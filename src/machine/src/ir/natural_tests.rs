use num_bigint::BigUint;

use super::evaluate::{self, Evaluation, Host, HostResult, Memory};
use super::natural::{self, Config, Counted, Helper, Library, Needs};
use super::test_support::heap_blocks;
use super::{Binary, Builder, Class, DataId, FunctionId, Program, Relation, ValueId};

const WORD: Class = Class::Word;
const ADDRESS: Class = Class::Address;

#[derive(Default)]
struct Observer {
    word: usize,
    seen: Vec<BigUint>,
}

fn read_word(bytes: &[u8]) -> u64 {
    let mut encoded = [0; 8];
    encoded[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(encoded)
}

impl Host for Observer {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        memory: &mut Memory<'_>,
    ) -> Result<HostResult, evaluate::Error> {
        match name {
            "exit!" => Ok(HostResult::Halt(args.to_vec())),
            "observe" => {
                let address = args[0].to_u64_digits().first().copied().unwrap_or(0);
                // An immediate is twice its number. A handle is one more than
                // the address of its object.
                if address.is_multiple_of(2) {
                    self.seen.push(BigUint::from(address >> 1));
                    return Ok(HostResult::Return(vec![]));
                }
                let address = address - 1;
                let header = memory.read(address, 3 * self.word)?;
                let size = read_word(&header[..self.word]);
                let refs = read_word(&header[self.word..2 * self.word]);
                let len = read_word(&header[2 * self.word..]);
                assert!(refs > 0, "observing a released result");
                let word = u64::try_from(self.word).unwrap();
                assert!((len + 3) * word <= size);
                let digits =
                    memory.read(address + 3 * word, usize::try_from(len * word).unwrap())?;
                assert!(
                    digits.is_empty() || digits[digits.len() - self.word..].iter().any(|&d| d != 0),
                    "normalized result"
                );
                self.seen.push(BigUint::from_bytes_le(digits));
                Ok(HostResult::Return(vec![]))
            }
            _ => Err(evaluate::Error::Host(name.to_owned())),
        }
    }
}

fn observer(p: &mut Program) -> FunctionId {
    p.external("observe", &[ADDRESS], super::Returns::Values(&[]))
}

struct TestProgram {
    program: Program,
    entry: FunctionId,
}

struct RuntimeFixture {
    program: Program,
    library: Library,
    entry: FunctionId,
}

struct ObservedRun {
    evaluation: Evaluation,
    seen: Vec<BigUint>,
}

fn test_program() -> TestProgram {
    let (mut p, entry) = Program::new("test");
    p.define(entry, |b, _| {
        let zero = b.constant(WORD, 0);
        b.ret(&[zero]);
    });
    TestProgram { program: p, entry }
}

/// Adds the runtime to a program without cells.
fn append(p: &mut Program, config: Config, needs: Needs) -> Result<Library, String> {
    natural::append(p, config, needs, None, None)
}

fn program(config: Config, needs: Needs) -> RuntimeFixture {
    let TestProgram {
        program: mut p,
        entry,
    } = test_program();
    let lib = append(&mut p, config, needs).unwrap();
    RuntimeFixture {
        program: p,
        library: lib,
        entry,
    }
}

fn config(bits: u16) -> Config {
    Config {
        word_bits: bits,
        heap: natural::Heap::Globals { bytes: 4096 },
        inline_small: true,
        reference_counts: natural::ReferenceCounts::Inline,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: natural::WordAccess::Anywhere,
        blocks: crate::ir::block::Native::Nothing,
    }
}

fn run(p: &Program, function: FunctionId, args: &[BigUint], bits: u16) -> ObservedRun {
    super::validate(p).unwrap();
    let mut host = Observer {
        word: usize::from(bits / 8),
        ..Observer::default()
    };
    let evaluation = evaluate::evaluate(
        p,
        function,
        args,
        evaluate::Config {
            word_bits: bits,
            fuel: 20_000_000,
            ..evaluate::Config::default()
        },
        &mut host,
    )
    .unwrap();
    ObservedRun {
        evaluation,
        seen: host.seen,
    }
}

fn assert_heap_is_free(p: &Program, evaluation: &Evaluation, config: Config) {
    let blocks = heap_blocks(p, &evaluation.globals, config);
    assert!(
        blocks.iter().all(|block| block.references == 0),
        "unreleased allocation"
    );
}

fn data_address(p: &Program, datum: DataId) -> BigUint {
    // The handle of the object, which is one more than its address.
    BigUint::from(u64::from(p.datum(datum).start) + evaluate::DATA_BASE + 1)
}

fn observe_and_release(b: &mut Builder<'_>, lib: &Library, observer: FunctionId, value: ValueId) {
    b.call(observer, &[value]);
    lib.release_value(b, value);
}

#[test]
fn configures_static_layout_and_prunes_helpers() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let word = usize::from(bits / 8);
        let RuntimeFixture { program: mut p, .. } = program(conf, Needs::default());
        assert!(p.globals().is_empty(), "no allocation family requested");
        assert_eq!(
            p.functions().len(),
            7,
            "entry, exit declaration, failure, retain, release, and keeping and dropping a natural only"
        );
        let magnitude = (BigUint::from(1u8) << 130usize) + BigUint::from(257u32);
        let datum = natural::constant(&mut p, conf, &magnitude).unwrap();
        let zero = natural::constant(&mut p, conf, &BigUint::default()).unwrap();
        for (datum, expected) in [(zero, BigUint::default()), (datum, magnitude)] {
            let span = p.datum(datum);
            let bytes = &p.data()[usize::try_from(span.start).unwrap()
                ..usize::try_from(span.start + span.len).unwrap()];
            assert_eq!(read_word(&bytes[..word]), u64::from(span.len));
            assert_eq!(read_word(&bytes[word..2 * word]), u64::MAX >> (64 - bits));
            let len = usize::try_from(read_word(&bytes[2 * word..3 * word])).unwrap();
            assert_eq!(
                BigUint::from_bytes_le(&bytes[3 * word..3 * word + len * word]),
                expected
            );
        }
    }
}

#[test]
fn resolves_requested_helper_handles() {
    for mask in 0u32..(1 << Helper::ALL.len()) {
        let mut needs = Needs::default();
        for (at, helper) in Helper::ALL.into_iter().enumerate() {
            if mask & (1 << at) != 0 {
                needs.insert(helper);
            }
        }
        let RuntimeFixture {
            program: p,
            library,
            ..
        } = program(config(32), needs);
        super::validate(&p).unwrap();
        for helper in Helper::ALL {
            assert_eq!(
                library.get(helper).is_some(),
                needs.contains(helper),
                "{mask}: {helper:?}"
            );
        }
    }
}

#[test]
fn omits_unused_arithmetic_families() {
    for bits in [16, 32, 64] {
        let RuntimeFixture { program: p, .. } = program(config(bits), Needs::from([Helper::Add]));
        let names: Vec<_> = p.functions().iter().map(|f| p.name(f.name)).collect();
        assert!(names.contains(&"nat.add"));
        assert!(!names.contains(&"nat.mul"));
        assert!(!names.contains(&"nat.divmod"));
        assert!(!names.contains(&"nat.compare"));
        assert!(!names.contains(&"nat.from_word"));
    }
}

#[test]
fn rejects_invalid_runtime_configurations() {
    let bad = |word_bits, heap_bytes| Config {
        word_bits,
        heap: natural::Heap::Globals { bytes: heap_bytes },
        inline_small: true,
        reference_counts: natural::ReferenceCounts::Calls,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: natural::WordAccess::Anywhere,
        blocks: crate::ir::block::Native::Nothing,
    };
    for conf in [bad(8, 64), bad(16, 7), bad(16, 65536), bad(32, 17)] {
        let (mut p, _) = Program::new("bad");
        assert!(append(&mut p, conf, Needs::default()).is_err());
        assert!(natural::constant(&mut p, conf, &BigUint::default()).is_err());
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "one list of every sample, each with why it is there"
)]
fn samples(bits: u16) -> Vec<(BigUint, BigUint)> {
    let n = |n: u64| BigUint::from(n);
    let max = (n(1) << usize::from(bits)) - n(1);
    let huge = (n(1) << 160usize) - n(1);
    let mut pairs = vec![
        (n(0), n(0)),
        (n(1), n(0)),
        (n(0), n(7)),
        (n(1), n(1)),
        (n(255), n(1)),
        (n(256), n(255)),
        (n(255), n(257)),
        (max.clone(), n(1)),
        (max.clone(), max),
        (huge.clone(), n(257)),
        (huge.clone(), huge),
        ((n(1) << 128usize) + n(1), (n(1) << 65usize) + n(3)),
    ];
    // A case that Knuth's algorithm rarely meets, taken from Hacker's Delight.
    // The estimated digit is still one too large after its corrections, so the
    // divisor is added back. The digits, lowest first, are [0, 0, B/2, B/2 - 1]
    // by [1, 0, B/2].
    let digit = n(1) << usize::from(bits);
    let half = &digit >> 1usize;
    let square = &digit * &digit;
    pairs.push((
        &half * &square + (&half - n(1)) * &square * &digit,
        &half * &square + n(1),
    ));
    // Carries and borrows through whole words of ones, and quotients whose
    // remainder is zero or one off a multiple.
    let high = n(1) << 128usize;
    let middle = n(1) << 64usize;
    pairs.extend([
        (&high - n(1), n(1)),
        (high.clone(), n(1)),
        (n(0xffff), n(0xff)),
        (n(0x10000), n(0xff)),
        (n(0x10000), n(0x100)),
        (n(0x10000), n(0x101)),
        (high.clone(), n(257)),
        (&high + &middle + n(1), &middle + n(1)),
        (&high - n(1), middle),
    ]);
    let mut seed = 0x917d_5a32_0ed6_c41bu64;
    let mut next = || {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        seed
    };
    for _ in 0..12 {
        let a = next();
        pairs.push((n(a), n(next())));
    }
    // Numbers of several digits at every width. Both orders are tested, because
    // the runtime writes a row for each digit of the shorter one.
    for (long, short) in [(5, 2), (4, 3), (3, 2), (6, 4), (7, 1)] {
        let mut wide =
            |count: usize| (0..count).fold(n(0), |encoded, _| (encoded << 64usize) + n(next()));
        let (a, c) = (wide(long), wide(short));
        pairs.push((c.clone(), a.clone()));
        pairs.push((a, c));
    }
    pairs
}

#[test]
fn matches_biguint_arithmetic_at_each_width() {
    // Each width is tested with the digit loops from this runtime, and with the
    // ones that a target provides, which the evaluator runs.
    for (bits, digit_runs) in [16, 32, 64]
        .into_iter()
        .flat_map(|b| [(b, false), (b, true)])
    {
        let conf = Config {
            digit_runs,
            ..config(bits)
        };
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from(ARITHMETIC));
        let checks = arithmetic_checks(&mut p, &lib);
        let pairs: Vec<_> = samples(bits)
            .into_iter()
            .map(|(a, c)| {
                let da = natural::constant(&mut p, conf, &a).unwrap();
                let dc = natural::constant(&mut p, conf, &c).unwrap();
                (a, c, da, dc)
            })
            .collect();
        for (op, check) in checks {
            for (a, c, da, dc) in &pairs {
                let expected = model(op, a, c);
                let args = [data_address(&p, *da), data_address(&p, *dc)];
                let ObservedRun { evaluation, seen } = run(&p, check, &args, bits);
                assert!(evaluation.returned().is_some(), "{bits} {op:?} {a} {c}");
                assert_eq!(
                    seen,
                    [expected, a.clone(), c.clone()],
                    "{bits} {op:?} {a} {c}"
                );
                assert_heap_is_free(&p, &evaluation, conf);
            }
        }
    }
}

/// A program that only divides by words shouldn't contain the routines for long
/// division.
#[test]
fn divides_by_word_without_long_division() {
    for bits in [16, 32, 64] {
        let RuntimeFixture { program: p, .. } = program(
            config(bits),
            Needs::from([Helper::DivWord, Helper::ModWord]),
        );
        for long in [
            "nat.divmod",
            "nat.estimate",
            "nat.multiply_out",
            "nat.add_back",
        ] {
            assert!(
                !p.functions().iter().any(|f| p.name(f.name) == long),
                "{bits}: {long}"
            );
        }
    }
}

/// Division by a word must match division by the same natural. The divisors
/// include zero and the greatest word, and the dividends lie on both sides of
/// the limit for immediates.
#[test]
fn matches_biguint_division_by_word() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::DivWord, Helper::ModWord]));
        let checks = word_division_checks(&mut p, &lib);
        let max = (1u64 << (bits - 1) << 1).wrapping_sub(1);
        let half = 1u64 << (bits - 1);
        let divisors = [0, 1, 7, 10, half - 1, half, max, 0x9e37 & max];
        let dividends: Vec<_> = samples(bits)
            .into_iter()
            .map(|(a, _)| {
                let data = natural::constant(&mut p, conf, &a).unwrap();
                (a, data)
            })
            .collect();
        for (op, check) in checks {
            for ((a, data), d) in dividends.iter().flat_map(|a| divisors.map(|d| (a, d))) {
                let args = [data_address(&p, *data), BigUint::from(d)];
                let ObservedRun { evaluation, seen } = run(&p, check, &args, bits);
                assert!(evaluation.returned().is_some(), "{bits} {op:?} {a} {d}");
                let expected = model(op, a, &BigUint::from(d));
                assert_eq!(seen, [expected, a.clone()], "{bits} {op:?} {a} {d}");
                assert_heap_is_free(&p, &evaluation, conf);
            }
        }
    }
}

/// Returns a program for each division by a word. It observes the result and
/// then the dividend, which must still be alive because it is only borrowed.
fn word_division_checks(p: &mut Program, lib: &Library) -> Vec<(Binary, FunctionId)> {
    let observer = observer(p);
    [
        (Binary::Div, Helper::DivWord),
        (Binary::Mod, Helper::ModWord),
    ]
    .into_iter()
    .map(|(op, helper)| {
        let check = p.declare("check", &[ADDRESS, WORD], &[WORD]);
        p.define(check, |b, args| {
            let out = b.call_one(lib.require(helper), args);
            observe_and_release(b, lib, observer, out);
            b.call(observer, &[args[0]]);
            let zero = b.constant(WORD, 0);
            b.ret(&[zero]);
        });
        (op, check)
    })
    .collect()
}

/// One product of two 160-bit numbers uses a single block and leaves the rest
/// of the heap alone.
#[test]
fn uses_only_part_of_heap_program_needs() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::Mul]));
        let huge = (BigUint::from(1u8) << 160usize) - BigUint::from(1u8);
        let data = natural::constant(&mut p, conf, &huge).unwrap();
        let args = [data_address(&p, data), data_address(&p, data)];
        let ObservedRun { evaluation, .. } = run(&p, lib.require(Helper::Mul), &args, bits);
        assert!(evaluation.returned().is_some());
        let used: usize = heap_blocks(&p, &evaluation.globals, conf)
            .iter()
            .map(|block| block.size)
            .sum();
        let product = 40 + 4 * usize::from(bits / 8);
        assert!(
            used <= product,
            "{bits}: {used} bytes for a 40-byte product"
        );
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % limit
    }
}

struct Held {
    block: ValueId,
    words: u64,
    mark: u64,
}

/// Checks the first and last word of a block and releases it. Returns `wrong`
/// plus how many of the two were overwritten.
fn check_and_release(b: &mut Builder<'_>, lib: &Library, held: &Held, wrong: ValueId) -> ValueId {
    let last = i32::try_from(2 + held.words).unwrap();
    let mark = b.constant(WORD, held.mark);
    let mut wrong = wrong;
    for at in [3, last] {
        let found = b.load(super::Width::Word, held.block, super::Offset::Words(at));
        let same = b.compare(Relation::Equal, found, mark);
        let one = b.constant(WORD, 1);
        let differs = b.binary(Binary::Sub, one, same);
        wrong = b.binary(Binary::Add, wrong, differs);
    }
    b.call(lib.release, &[held.block]);
    wrong
}

/// Allocates blocks of random sizes, up to `largest` words, and releases them
/// in random order. Returns how many of the checked words another block
/// overwrote.
fn use_randomly(
    b: &mut Builder<'_>,
    lib: &Library,
    random: &mut Random,
    word: u64,
    largest: u64,
) -> ValueId {
    let most_held_words = 5 * largest;
    let mut held: Vec<Held> = Vec::new();
    let mut wrong = b.constant(WORD, 0);
    for mark in 1..=150 {
        let words = 1 + random.below(largest);
        let holding: u64 = held.iter().map(|held| held.words + 3).sum();
        if holding + words + 3 > most_held_words || (random.below(3) == 0 && !held.is_empty()) {
            let count = u64::try_from(held.len()).unwrap();
            let at = usize::try_from(random.below(count)).unwrap();
            wrong = check_and_release(b, lib, &held.swap_remove(at), wrong);
            continue;
        }
        let bytes = b.constant(WORD, words * word);
        let block = b.call_one(lib.require(Helper::Allocate), &[bytes]);
        let value = b.constant(WORD, mark);
        for at in 3..3 + words {
            let at = super::Offset::Words(i32::try_from(at).unwrap());
            b.store(super::Width::Word, block, at, value);
        }
        held.push(Held { block, words, mark });
    }
    for held in &held {
        wrong = check_and_release(b, lib, held, wrong);
    }
    wrong
}

/// The blocks in use take at most about half of the heap. Half of the seeds use
/// size lists.
#[test]
fn keeps_blocks_apart_under_random_use() {
    for (bits, seed) in [16, 32]
        .into_iter()
        .flat_map(|bits| (1..=40).map(move |seed| (bits, seed)))
    {
        let word = u64::from(bits / 8);
        let conf = Config {
            heap: natural::Heap::Globals {
                bytes: usize::try_from(256 * word).unwrap(),
            },
            size_classes: seed % 2 == 0,
            ..config(bits)
        };
        let fixture = program(conf, Needs::from([Helper::Allocate]));
        let (mut p, lib) = (fixture.program, fixture.library);
        let mut random = Random(seed * 0x9E37_79B9);
        p.define(fixture.entry, |b, _| {
            let wrong = use_randomly(b, &lib, &mut random, word, 24);
            b.ret(&[wrong]);
        });
        let ObservedRun { evaluation, .. } = run(&p, fixture.entry, &[], bits);
        let outcome = evaluation.returned().map(<[BigUint]>::to_vec);
        assert_eq!(
            outcome,
            Some(vec![BigUint::ZERO]),
            "{bits} bits, seed {seed}"
        );
    }
}

/// These blocks are too large for the size lists, so they are freed, joined and
/// allocated again.
#[test]
fn keeps_blocks_apart_in_a_heap_that_grows() {
    for (bits, seed) in [32, 64]
        .into_iter()
        .flat_map(|bits| (1..=40).map(move |seed| (bits, seed)))
    {
        let word = u64::from(bits / 8);
        let conf = Config {
            heap: natural::Heap::Requested {
                first_bytes: usize::try_from(128 * word).unwrap(),
            },
            size_classes: true,
            ..config(bits)
        };
        let fixture = program(conf, Needs::from([Helper::Allocate]));
        let (mut p, lib) = (fixture.program, fixture.library);
        let mut random = Random(seed * 0x9E37_79B9);
        p.define(fixture.entry, |b, _| {
            let wrong = use_randomly(b, &lib, &mut random, word, 80);
            b.ret(&[wrong]);
        });
        let ObservedRun { evaluation, .. } = run(&p, fixture.entry, &[], bits);
        let outcome = evaluation.returned().map(<[BigUint]>::to_vec);
        assert_eq!(
            outcome,
            Some(vec![BigUint::ZERO]),
            "{bits} bits, seed {seed}"
        );
    }
}

const ARITHMETIC: [Helper; 8] = [
    Helper::Add,
    Helper::Sub,
    Helper::Mul,
    Helper::Div,
    Helper::Mod,
    Helper::And,
    Helper::Or,
    Helper::Xor,
];

fn arithmetic_checks(p: &mut Program, lib: &Library) -> Vec<(Binary, FunctionId)> {
    let observer = observer(p);
    [
        (Binary::Add, lib.get(Helper::Add)),
        (Binary::Sub, lib.get(Helper::Sub)),
        (Binary::Mul, lib.get(Helper::Mul)),
        (Binary::Div, lib.get(Helper::Div)),
        (Binary::Mod, lib.get(Helper::Mod)),
        (Binary::And, lib.get(Helper::And)),
        (Binary::Or, lib.get(Helper::Or)),
        (Binary::Xor, lib.get(Helper::Xor)),
    ]
    .into_iter()
    .map(|(op, function)| {
        let check = p.declare("check", &[ADDRESS, ADDRESS], &[WORD]);
        p.define(check, |b, args| {
            let out = b.call_one(function.unwrap(), args);
            observe_and_release(b, lib, observer, out);
            // The operands must still be alive and unchanged, because the
            // routine only borrows them.
            b.call(observer, &[args[0]]);
            b.call(observer, &[args[1]]);
            let zero = b.constant(WORD, 0);
            b.ret(&[zero]);
        });
        (op, check)
    })
    .collect()
}

fn model(op: Binary, a: &BigUint, c: &BigUint) -> BigUint {
    match op {
        Binary::Add => a + c,
        Binary::Sub | Binary::Monus if a < c => BigUint::default(),
        Binary::Sub | Binary::Monus => a - c,
        Binary::Mul => a * c,
        Binary::Div if c == &BigUint::default() => BigUint::default(),
        Binary::Div => a / c,
        Binary::Mod if c == &BigUint::default() => a.clone(),
        Binary::Mod => a % c,
        Binary::And => a & c,
        Binary::Or => a | c,
        Binary::Xor => a ^ c,
        Binary::ShiftUp | Binary::ShiftDown => unreachable!("a shift is never of a natural"),
        Binary::MulHigh => unreachable!("a high product is never of a natural"),
    }
}

#[test]
fn compares_bigints_and_extracts_low_words() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::Compare, Helper::ToWord]));
        assert!(p.globals().is_empty());
        let mask = (BigUint::from(1u8) << usize::from(bits)) - BigUint::from(1u8);
        for (a, c) in samples(bits) {
            let da = natural::constant(&mut p, conf, &a).unwrap();
            let dc = natural::constant(&mut p, conf, &c).unwrap();
            let ObservedRun {
                evaluation: result, ..
            } = run(
                &p,
                lib.require(Helper::Compare),
                &[data_address(&p, da), data_address(&p, dc)],
                bits,
            );
            let order = match a.cmp(&c) {
                std::cmp::Ordering::Less => 0u8,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            };
            assert_eq!(result.returned().unwrap(), [BigUint::from(order)]);
            let ObservedRun {
                evaluation: result, ..
            } = run(
                &p,
                lib.require(Helper::ToWord),
                &[data_address(&p, da)],
                bits,
            );
            assert_eq!(result.returned().unwrap(), [&a & &mask]);
        }
    }
}

#[test]
fn halts_on_exhaustion_without_heap_corruption() {
    for bits in [16, 32, 64] {
        let word = usize::from(bits / 8);
        let conf = Config {
            word_bits: bits,
            heap: natural::Heap::Globals { bytes: 4 * word },
            inline_small: true,
            reference_counts: natural::ReferenceCounts::Calls,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
        };
        let fixture = program(conf, Needs::from([Helper::FromWord, Helper::Mul]));
        let (mut p, lib) = (fixture.program, fixture.library);
        let observer = observer(&mut p);
        let check = p.declare("exhaust", &[WORD], &[WORD]);
        p.define(check, |b, args| {
            let first = b.call_one(lib.require(Helper::FromWord), args);
            b.call(observer, &[first]);
            let second = b.call_one(lib.require(Helper::FromWord), args);
            b.call(observer, &[second]);
            let zero = b.constant(WORD, 0);
            b.ret(&[zero]);
        });
        let ObservedRun { evaluation, seen } = run(&p, check, &[past_half(bits, 1)], bits);
        assert_eq!(evaluation.halted().unwrap(), [BigUint::from(2u8)]);
        assert_eq!(
            seen,
            [past_half(bits, 1)],
            "effects before OOM happen exactly once"
        );
        // The heap, its two words of state, and the two scratch objects that
        // hold immediate operands of a product.
        assert_eq!(evaluation.globals.len(), 14 * word);
        assert_eq!(
            read_word(&evaluation.globals[..word]),
            u64::try_from(4 * word).unwrap()
        );
        assert_eq!(read_word(&evaluation.globals[word..2 * word]), 1);
    }
}

#[test]
fn rejects_oversized_results_before_allocation() {
    for bits in [16, 32, 64] {
        let word = usize::from(bits / 8);
        let conf = Config {
            word_bits: bits,
            heap: natural::Heap::Globals { bytes: 4 * word },
            inline_small: true,
            reference_counts: natural::ReferenceCounts::Calls,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
        };
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::Mul]));
        let huge = natural::constant(&mut p, conf, &(BigUint::from(1u8) << (word * 16))).unwrap();
        let ObservedRun { evaluation, .. } = run(
            &p,
            lib.require(Helper::Mul),
            &[data_address(&p, huge), data_address(&p, huge)],
            bits,
        );
        assert_eq!(evaluation.halted().unwrap(), [BigUint::from(2u8)]);
        assert_heap_is_free(&p, &evaluation, conf);
    }
}

#[derive(Clone, Copy)]
enum Count {
    Retain,
    Release,
}

/// Whether a claim is counted by a call to the routine or by inline code.
#[derive(Clone, Copy, Debug)]
enum By {
    Routine,
    Inline,
}

impl By {
    fn count(self, b: &mut Builder<'_>, lib: &Library, step: Count, object: ValueId) {
        match (self, step) {
            (Self::Routine, Count::Retain) => {
                b.call(lib.retain, &[object]);
            }
            (Self::Routine, Count::Release) => {
                b.call(lib.release, &[object]);
            }
            (Self::Inline, Count::Retain) => lib.retain_object(b, Counted::block(object)),
            (Self::Inline, Count::Release) => {
                lib.release_object(b, Counted::block(object), lib.release);
            }
        }
    }
}

/// Returns how far an object's count is below the greatest word after `steps`,
/// if it starts `below` under it.
fn count_after(bits: u16, below: u64, steps: &[Count], by: By) -> u64 {
    let conf = config(bits);
    let RuntimeFixture {
        program: mut p,
        library: lib,
        ..
    } = program(conf, Needs::from([Helper::FromWord]));
    let check = p.declare("count", &[], &[WORD]);
    let max = u64::MAX >> (64 - bits);
    p.define(check, |b, _| {
        let one = b.constant(WORD, 1);
        let object = object(b, &lib, 1);
        let object = address(b, object);
        // A test can't make this many claims, so it writes the count directly.
        let count = b.constant(WORD, max - below);
        b.store(super::Width::Word, object, super::Offset::Words(1), count);
        for &step in steps {
            by.count(b, &lib, step, object);
        }
        b.ret(&[one]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
    assert!(evaluation.returned().is_some(), "{evaluation:?}");
    let word = usize::from(bits / 8);
    max - read_word(&evaluation.globals[word..2 * word])
}

/// A count that reaches the greatest word stays there, so the object is never
/// freed. Any lower count goes up and down by one. The inline code must agree
/// with the routines.
#[test]
fn count_at_the_ceiling_stays_there() {
    use Count::{Release, Retain};
    let cases: [(u64, &[Count], u64); 6] = [
        (1, &[Retain], 0),
        (1, &[Retain, Retain], 0),
        (1, &[Retain, Release, Release, Release], 0),
        (1, &[Release], 2),
        (2, &[Retain], 1),
        (2, &[Retain, Release, Release], 3),
    ];
    for bits in [16, 32, 64] {
        for by in [By::Routine, By::Inline] {
            for (below, steps, expected) in cases {
                assert_eq!(
                    count_after(bits, below, steps, by),
                    expected,
                    "{bits} {below} {by:?}"
                );
            }
        }
    }
}

/// A constant has the greatest count, in memory that can't be written.
///
/// Inline code must neither write its count nor call a routine for it. The last
/// claim to an object built at run time still calls the routine.
#[test]
fn laid_out_object_is_counted_without_a_call() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let RuntimeFixture {
            program: mut p,
            library: lib,
            entry,
        } = program(conf, Needs::from([Helper::FromWord]));
        let laid_out = natural::constant(&mut p, conf, &(BigUint::from(1u8) << 100usize)).unwrap();
        let last = observer(&mut p);
        p.define(entry, |b, _| {
            let fixed = b.address_of(laid_out);
            let fixed = Counted::block(fixed);
            lib.retain_object(b, fixed);
            lib.release_object(b, fixed, last);
            lib.release_object(b, fixed, last);
            let built = object(b, &lib, 1);
            let built = Counted::block(address(b, built));
            lib.retain_object(b, built);
            lib.release_object(b, built, last);
            lib.release_object(b, built, last);
            let zero = b.constant(WORD, 0);
            b.ret(&[zero]);
        });
        let ObservedRun { evaluation, seen } = run(&p, entry, &[], bits);
        assert!(evaluation.returned().is_some(), "{bits}: {evaluation:?}");
        assert_eq!(seen.len(), 1, "{bits}");
    }
}

fn repeat(b: &mut Builder<'_>, times: u64, body: impl FnOnce(&mut Builder<'_>)) {
    let zero = b.constant(WORD, 0);
    let one = b.constant(WORD, 1);
    let times = b.constant(WORD, times);
    b.loop_(&[zero], &[], |b, state| {
        let done = b.compare(Relation::Equal, state[0], times);
        b.if_(done, &[], |b| b.break_(&[]), |b| b.yield_(&[]));
        body(b);
        let next = b.binary(Binary::Add, state[0], one);
        b.continue_(&[next]);
    });
}

fn promote(b: &mut Builder<'_>, lib: &Library, value: u64) -> ValueId {
    let value = b.constant(WORD, value);
    b.call_one(lib.require(Helper::FromWord), &[value])
}

/// Returns the handle of an object. Its number is `value` more than the
/// greatest immediate plus one.
fn object(b: &mut Builder<'_>, lib: &Library, value: u64) -> ValueId {
    promote(b, lib, lib.half + value)
}

/// Returns the address of the object that a handle refers to.
fn address(b: &mut Builder<'_>, handle: ValueId) -> ValueId {
    let encoded = b.convert(WORD, handle);
    let one = b.constant(WORD, 1);
    let at = b.binary(Binary::Sub, encoded, one);
    b.convert(ADDRESS, at)
}

/// Returns the number in the object made by [`object`].
fn past_half(bits: u16, value: u64) -> BigUint {
    BigUint::from(natural::half(bits) + value)
}

fn sentinel_pair(b: &mut Builder<'_>, first: DataId, last: DataId) -> ValueId {
    let first = b.address_of(first);
    let last = b.address_of(last);
    let first = b.load(super::Width::Byte, first, super::Offset::Bytes(0));
    let last = b.load(super::Width::Byte, last, super::Offset::Bytes(0));
    let radix = b.constant(WORD, 256);
    let high = b.binary(Binary::Mul, first, radix);
    b.binary(Binary::Add, high, last)
}

#[test]
fn preserves_preexisting_and_unaligned_pool_sentinels() {
    for bits in [16, 32, 64] {
        let word = usize::from(bits / 8);
        let conf = Config {
            word_bits: bits,
            heap: natural::Heap::Globals { bytes: 128 },
            inline_small: true,
            reference_counts: natural::ReferenceCounts::Calls,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
        };
        let TestProgram {
            program: mut p,
            entry,
        } = test_program();
        let sentinel = p.intern(&[0xa5]);
        p.global(&[0x5a]);
        let lib = append(&mut p, conf, Needs::from([Helper::FromWord, Helper::Mul])).unwrap();
        let tail = p.intern(&[0x6b]);
        let prefix = p.globals()[..word].to_vec();
        let observer = observer(&mut p);
        p.define(entry, |b, _| {
            repeat(b, 100, |b| {
                let input = promote(b, &lib, 513);
                let result = b.call_one(lib.require(Helper::Mul), &[input, input]);
                lib.release_value(b, input);
                observe_and_release(b, &lib, observer, result);
            });
            let pair = sentinel_pair(b, sentinel, tail);
            b.ret(&[pair]);
        });
        let ObservedRun { evaluation, seen } = run(&p, entry, &[], bits);
        assert_eq!(evaluation.returned().unwrap(), [BigUint::from(0xa56bu32)]);
        assert_eq!(seen, vec![BigUint::from(513u32 * 513); 100]);
        assert_eq!(&evaluation.globals[..word], prefix);
        assert_heap_is_free(&p, &evaluation, conf);
    }
}

fn isolated_needs(op: Option<Binary>) -> Needs {
    Needs::from([op.map_or(Helper::FromWord, Helper::arithmetic)])
}

fn isolated_family(bits: u16, op: Option<Binary>) {
    let conf = Config {
        heap: natural::Heap::Globals { bytes: 128 },
        reference_counts: natural::ReferenceCounts::Calls,
        ..config(bits)
    };
    let fixture = program(conf, isolated_needs(op));
    let mut p = fixture.program;
    let lib = fixture.library;
    let entry = fixture.entry;
    let optional = Helper::ALL.map(|helper| lib.get(helper));
    assert_eq!(optional.iter().filter(|id| id.is_some()).count(), 1);
    let function = optional.into_iter().flatten().next().unwrap();
    let left = (BigUint::from(1u8) << 128usize) + BigUint::from(257u32);
    let right = BigUint::from(257u32);
    let left_id = natural::constant(&mut p, conf, &left).unwrap();
    let right_id = natural::constant(&mut p, conf, &right).unwrap();
    let observer = observer(&mut p);
    p.define(entry, |b, _| {
        let value = if op.is_some() {
            let left = Library::constant_handle(b, left_id);
            let right = Library::constant_handle(b, right_id);
            b.call_one(function, &[left, right])
        } else {
            promote(b, &lib, 513)
        };
        observe_and_release(b, &lib, observer, value);
        let zero = b.constant(WORD, 0);
        b.ret(&[zero]);
    });
    let ObservedRun { evaluation, seen } = run(&p, entry, &[], bits);
    assert!(
        evaluation.returned().is_some(),
        "{bits} {op:?}: {:?}",
        evaluation.halted()
    );
    let expected = op.map_or_else(|| BigUint::from(513u32), |op| model(op, &left, &right));
    assert_eq!(seen, [expected]);
    assert_heap_is_free(&p, &evaluation, conf);
}

#[test]
fn includes_dependencies_for_isolated_helpers() {
    for bits in [16, 32, 64] {
        for op in [
            Some(Binary::Sub),
            Some(Binary::Div),
            Some(Binary::Mod),
            Some(Binary::Mul),
            None,
        ] {
            isolated_family(bits, op);
        }
    }
}

#[test]
fn rejects_retain_and_release_of_dead_objects() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        for (step, by) in [
            (Count::Retain, By::Routine),
            (Count::Release, By::Routine),
            (Count::Retain, By::Inline),
            (Count::Release, By::Inline),
        ] {
            let RuntimeFixture {
                program: mut p,
                library: lib,
                entry,
            } = program(conf, Needs::from([Helper::FromWord]));
            p.define(entry, |b, _| {
                let object = object(b, &lib, 1);
                let object = address(b, object);
                let zero = b.constant(WORD, 0);
                b.store(super::Width::Word, object, super::Offset::Words(1), zero);
                by.count(b, &lib, step, object);
                b.ret(&[zero]);
            });
            let ObservedRun { evaluation, seen } = run(&p, entry, &[], bits);
            assert_eq!(evaluation.halted().unwrap(), [BigUint::from(2u8)]);
            assert!(seen.is_empty());
            assert_heap_is_free(&p, &evaluation, conf);
        }
    }
}

/// A freed small block goes on the list for its size, and the next request of
/// that size takes it.
///
/// Before the heap grows, the listed blocks are joined, so that three small
/// ones make room for a large one in the first arena.
#[test]
fn reuses_and_coalesces_blocks_before_growth() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = Config {
            heap: natural::Heap::Requested { first_bytes: 1024 },
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
            ..config(bits)
        };
        let fixture = program(conf, Needs::from([Helper::Allocate]));
        let mut p = fixture.program;
        let lib = fixture.library;
        let allocate = lib.require(Helper::Allocate);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let small = b.constant(WORD, word);
            let first = b.call_one(allocate, &[small]);
            b.call(lib.release, &[first]);
            let again = b.call_one(allocate, &[small]);
            let same = b.compare(Relation::Equal, first, again);
            let second = b.call_one(allocate, &[small]);
            let third = b.call_one(allocate, &[small]);
            for block in [again, second, third] {
                b.call(lib.release, &[block]);
            }
            // Nearly the whole arena, so the request only fits if the three
            // small blocks are joined.
            let large = b.constant(WORD, 1024 - 2 * word - 3 * word - 8 * word);
            let large = b.call_one(allocate, &[large]);
            b.call(lib.release, &[large]);
            b.ret(&[same]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
        let expected = [BigUint::from(1u8)];
        assert_eq!(evaluation.returned().unwrap(), expected, "{bits}");
        let taken = evaluation.globals.len() - p.globals().len();
        assert!(
            taken < 2048,
            "{taken} bytes: a second arena for {bits} bits"
        );
    }
}

/// In a growing heap, new blocks are split from the front of one free block, so
/// consecutive requests are next to each other.
///
/// If the rest would be smaller than the smallest block, the request takes the
/// whole free block.
#[test]
fn splits_blocks_from_one_free_block() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = Config {
            heap: natural::Heap::Requested { first_bytes: 1024 },
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
            ..config(bits)
        };
        let fixture = program(conf, Needs::from([Helper::Allocate]));
        let mut p = fixture.program;
        let lib = fixture.library;
        let allocate = lib.require(Helper::Allocate);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let end_to_end = blocks_end_to_end(b, &lib, allocate, word);
            b.ret(&[end_to_end]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
        assert_eq!(
            evaluation.returned().unwrap(),
            [BigUint::from(1u8)],
            "{bits}"
        );
        let taken = evaluation.globals.len() - p.globals().len();
        assert!(
            taken < 2048,
            "{taken} bytes: a second arena for {bits} bits"
        );
    }
}

/// Returns the configuration of a heap that grows, with a first arena of 4096
/// bytes and size lists.
fn growing_heap(bits: u16) -> Config {
    Config {
        heap: natural::Heap::Requested { first_bytes: 4096 },
        size_classes: true,
        word_access: natural::WordAccess::Anywhere,
        blocks: crate::ir::block::Native::Nothing,
        ..config(bits)
    }
}

/// Returns a program with an allocator, its library and the allocator's
/// routine.
fn allocating(config: Config) -> (Program, Library, FunctionId) {
    let fixture = program(config, Needs::from([Helper::Allocate]));
    let allocate = fixture.library.require(Helper::Allocate);
    (fixture.program, fixture.library, allocate)
}

/// A freed large block is used for the next request that fits, before the free
/// end of the heap.
///
/// A larger request takes the free end. A block with enough room is split, and
/// the next request takes the rest.
#[test]
fn takes_a_freed_large_block_before_the_free_end() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let large = 80;
            let first = block_of(b, allocate, large, word);
            let kept = block_of(b, allocate, 4, word);
            b.call(lib.release, &[first]);
            let again = block_of(b, allocate, large, word);
            let reused = b.compare(Relation::Equal, again, first);
            b.call(lib.release, &[again]);
            let larger = block_of(b, allocate, large + 1, word);
            let (kept_at, larger_at) = (b.convert(WORD, kept), b.convert(WORD, larger));
            let past = b.compare(Relation::Less, kept_at, larger_at);
            b.call(lib.release, &[larger]);
            let front = block_of(b, allocate, large / 2, word);
            let back = block_of(b, allocate, large / 2, word);
            let (front_at, back_at) = (b.convert(WORD, front), b.convert(WORD, back));
            let bytes = b.constant(WORD, large / 2 * word);
            let front_end = b.binary(Binary::Add, front_at, bytes);
            let continued = b.compare(Relation::Equal, front_end, back_at);
            let in_first = b.compare(Relation::Equal, front, first);
            for block in [kept, front, back] {
                b.call(lib.release, &[block]);
            }
            let all = all(b, &[reused, past, in_first, continued]);
            b.ret(&[all]);
        });
        returns_one(&p, check, conf);
    }
}

/// A region gives its chunks back without releasing them. The next requests
/// take them in reverse order.
#[test]
fn takes_again_blocks_given_back() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let large = 60;
            let blocks = [(); 2].map(|()| block_of(b, allocate, large, word));
            block_of(b, allocate, 4, word);
            for block in blocks {
                lib.give(b, block);
            }
            let again = [(); 2].map(|()| block_of(b, allocate, large, word));
            let same = [0, 1].map(|at| b.compare(Relation::Equal, again[at], blocks[1 - at]));
            let both = all(b, &same);
            b.ret(&[both]);
        });
        returns_one(&p, check, conf);
    }
}

/// A block can grow over the whole free block after it, if the rest would be
/// smaller than the smallest block. It can't grow further than that.
#[test]
fn block_grows_over_the_whole_free_block_after_it() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let extend = lib.define_extend(&mut p).unwrap();
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let half = 40;
            let whole = block_of(b, allocate, 2 * half, word);
            let kept = block_of(b, allocate, 4, word);
            // The front of the freed block is used again, and the rest after it
            // is free.
            b.call(lib.release, &[whole]);
            let front = block_of(b, allocate, half, word);
            let grown = [2 * half + 1, 2 * half - 1].map(|words| {
                let bytes = b.constant(WORD, (words - 3) * word);
                extended(b, extend, front, bytes)
            });
            let one = b.constant(WORD, 1);
            let past = b.binary(Binary::Sub, one, grown[0]);
            for block in [front, kept] {
                b.call(lib.release, &[block]);
            }
            let both = b.binary(Binary::And, past, grown[1]);
            b.ret(&[both]);
        });
        returns_one(&p, check, conf);
    }
}

/// A block that fills a new arena can be freed and allocated again. The heap
/// must not count anything after the arena's end as free.
#[test]
fn block_as_large_as_its_arena_is_taken_again() {
    for bits in [16, 32, 64] {
        let word = u64::from(bits / 8);
        let config = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(config);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let large = block_of(b, allocate, 1000, word);
            b.call(lib.release, &[large]);
            let again = block_of(b, allocate, 1000, word);
            let same = b.compare(Relation::Equal, again, large);
            b.ret(&[same]);
        });
        returns_one(&p, check, config);
    }
}

/// A shared block doesn't grow in place, even if it is the last in the heap.
/// Once it is unshared, it does.
#[test]
fn block_held_twice_is_not_grown() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let extend = lib.define_extend(&mut p).unwrap();
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let block = block_of(b, allocate, 40, word);
            let bytes = b.constant(WORD, (50 - 3) * word);
            b.call(lib.retain, &[block]);
            let shared = extended(b, extend, block, bytes);
            b.call(lib.release, &[block]);
            let alone = extended(b, extend, block, bytes);
            b.call(lib.release, &[block]);
            let one = b.constant(WORD, 1);
            let not_shared = b.binary(Binary::Sub, one, shared);
            let both = b.binary(Binary::And, not_shared, alone);
            b.ret(&[both]);
        });
        returns_one(&p, check, conf);
    }
}

/// When a block grows over a free block, the heap must forget the free block.
/// Its old header is now inside the grown block, and this test overwrites it
/// with one that looks free.
#[test]
fn block_grown_over_a_freed_block_is_forgotten() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let extend = lib.define_extend(&mut p).unwrap();
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let (large, later, grown) = (40, 50, 65);
            let whole = block_of(b, allocate, 2 * large, word);
            let second = block_of(b, allocate, later, word);
            let kept = block_of(b, allocate, 4, word);
            // Two blocks take the halves of the freed block. Then the block
            // after them is freed.
            b.call(lib.release, &[whole]);
            let front = block_of(b, allocate, large, word);
            let first = block_of(b, allocate, large, word);
            b.call(lib.release, &[second]);
            let bytes = b.constant(WORD, (grown - 3) * word);
            b.call(extend, &[first, bytes]);
            let at = i32::try_from(large).unwrap();
            for (offset, value) in [(0, later * word), (1, 0)] {
                let value = b.constant(WORD, value);
                b.store(
                    super::Width::Word,
                    first,
                    super::Offset::Words(at + offset),
                    value,
                );
            }
            let other = block_of(b, allocate, large, word);
            let apart = blocks_apart(b, (first, grown), (other, large), word);
            for block in [front, first, kept, other] {
                b.call(lib.release, &[block]);
            }
            b.ret(&[apart]);
        });
        returns_one(&p, check, conf);
    }
}

/// Allocates a block of four words, one of five, and one for the rest of a
/// first arena of 1024 bytes. Returns whether each starts where the one before
/// ends.
fn blocks_end_to_end(
    b: &mut Builder<'_>,
    lib: &Library,
    allocate: FunctionId,
    word: u64,
) -> ValueId {
    // Allocates a block of `words` words, including its header.
    let allocate_words = |b: &mut Builder<'_>, words: u64| {
        let bytes = b.constant(WORD, words * word - (4 * word - 1));
        b.call_one(allocate, &[bytes])
    };
    let first = allocate_words(b, 4);
    let second = allocate_words(b, 5);
    // The rest of the arena, less one word. The arena uses two words before its
    // blocks and two after them.
    let last = allocate_words(b, 1024 / word - 4 - 4 - 5 - 1);
    let end_to_end = |b: &mut Builder<'_>, block: ValueId, next: ValueId, words: u64| {
        let block = b.convert(WORD, block);
        let bytes = b.constant(WORD, words * word);
        let end = b.binary(Binary::Add, block, bytes);
        let next = b.convert(WORD, next);
        b.compare(Relation::Equal, end, next)
    };
    let after_first = end_to_end(b, first, second, 4);
    let after_second = end_to_end(b, second, last, 5);
    for block in [first, second, last] {
        b.call(lib.release, &[block]);
    }
    b.binary(Binary::And, after_first, after_second)
}

struct Region {
    address: ValueId,
    bytes: u64,
}

/// Returns whether two ranges of memory have no byte in common.
fn apart(
    b: &mut Builder<'_>,
    Region {
        address: left,
        bytes: left_bytes,
    }: Region,
    Region {
        address: right,
        bytes: right_bytes,
    }: Region,
) -> ValueId {
    let (left, right) = (b.convert(WORD, left), b.convert(WORD, right));
    let ends = |b: &mut Builder<'_>, at: ValueId, bytes: u64| {
        let bytes = b.constant(WORD, bytes);
        let end = b.binary(Binary::Add, at, bytes);
        let one = b.constant(WORD, 1);
        (end, b.binary(Binary::Add, at, one))
    };
    let (left_end, left_next) = ends(b, left, left_bytes);
    let (right_end, right_next) = ends(b, right, right_bytes);
    let before = b.compare(Relation::Less, right_end, left_next);
    let after = b.compare(Relation::Less, left_end, right_next);
    b.binary(Binary::Or, before, after)
}

/// Makes the allocations for [`a_block_joined_by_a_sweep_is_listed_once`], and
/// returns whether the last two blocks have no byte in common.
fn joined_and_over(b: &mut Builder<'_>, lib: &Library, allocate: FunctionId, word: u64) -> ValueId {
    // Two blocks too large for a size list, three small enough for one, and the
    // rest of the arena. The arena uses two words before its blocks and two
    // after them.
    let (big, small) = (53, 23);
    let rest = 4096 / word - 4 - 2 * big - 3 * small;
    // The first request doesn't fit in the two large blocks together. It fits
    // in the second one and the three small ones, but only a sweep joins those.
    let (requested, over) = (2 * big + 8, 2 * big - 6);
    // Allocates a block of `words` words, including its header.
    let allocate_words = |b: &mut Builder<'_>, words: u64| {
        let bytes = b.constant(WORD, words * word - (4 * word - 1));
        b.call_one(allocate, &[bytes])
    };
    let first = allocate_words(b, big);
    let second = allocate_words(b, big);
    let listed: Vec<_> = (0..3).map(|_| allocate_words(b, small)).collect();
    fill(b, allocate, rest, word);
    b.call(lib.release, &[first]);
    let first = allocate_words(b, big);
    for block in [first, second].into_iter().chain(listed) {
        b.call(lib.release, &[block]);
    }
    let joined = allocate_words(b, requested);
    // Overwrite the old headers inside the block, so that none of them looks
    // free.
    let one = b.constant(WORD, 1);
    for at in 3..requested {
        let at = i32::try_from(at).expect("a few words");
        b.store(super::Width::Word, joined, super::Offset::Words(at), one);
    }
    let other = allocate_words(b, over);
    apart(
        b,
        Region {
            address: joined,
            bytes: requested * word,
        },
        Region {
            address: other,
            bytes: over * word,
        },
    )
}

/// A sweep joins free blocks from the bins and the size lists, and must then
/// list only the joined block. If a block inside it were still listed, the heap
/// would allocate the same memory twice.
#[test]
fn a_block_joined_by_a_sweep_is_listed_once() {
    for bits in [32, 64] {
        let conf = Config {
            heap: natural::Heap::Requested { first_bytes: 4096 },
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
            ..config(bits)
        };
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::Allocate]));
        let allocate = lib.require(Helper::Allocate);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let apart = joined_and_over(b, &lib, allocate, u64::from(bits / 8));
            b.ret(&[apart]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
        assert_eq!(
            evaluation.returned().unwrap(),
            [BigUint::from(1u8)],
            "{bits}"
        );
    }
}

/// The first arena of a heap that is only swept when it pays.
///
/// A heap counts its first request twice, so this one counts as 2 MiB. A sweep
/// then has to free a sixteenth of what is above 1 MiB, which is 64 KiB.
const LARGE_ARENA: u64 = 1 << 20;
const PAYS_FOR_A_SWEEP: u64 = 64 << 10;

fn large_heap(bits: u16) -> Config {
    Config {
        heap: natural::Heap::Requested {
            first_bytes: usize::try_from(LARGE_ARENA).unwrap(),
        },
        ..growing_heap(bits)
    }
}

/// Returns how many bytes the heap of `p` requested from the target.
fn heap_bytes(p: &Program, evaluation: &Evaluation) -> u64 {
    let globals = p.globals().len().next_multiple_of(8);
    u64::try_from(evaluation.globals.len() - globals).unwrap()
}

/// Allocates blocks with `words` words in total. Their size is one that the
/// heap doesn't round.
fn fill(b: &mut Builder<'_>, allocate: FunctionId, words: u64, word: u64) {
    let each = 30;
    repeat(b, words / each - 1, |b| {
        block_of(b, allocate, each, word);
    });
    block_of(b, allocate, each + words % each, word);
}

/// Frees two neighboring blocks in a large heap, `freed` bytes together, and
/// requests one block of that size.
///
/// The rest of the arena is in use, so only a sweep can make room. Returns
/// whether the new block starts where the first one did, and the size of the
/// heap.
fn joins_blocks_in_a_large_heap(bits: u16, freed: u64) -> (bool, u64) {
    let word = u64::from(bits / 8);
    let conf = large_heap(bits);
    let (mut p, lib, allocate) = allocating(conf);
    let check = p.declare("check", &[], &[WORD]);
    p.define(check, |b, _| {
        let (half, left) = (freed / 2 / word, 8);
        let blocks = [(); 2].map(|()| block_of(b, allocate, half, word));
        fill(b, allocate, LARGE_ARENA / word - 4 - 2 * half - left, word);
        for block in blocks {
            b.call(lib.release, &[block]);
        }
        let joined = block_of(b, allocate, 2 * half, word);
        let same = b.compare(Relation::Equal, joined, blocks[0]);
        b.ret(&[same]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
    let same = evaluation.returned().unwrap() == [BigUint::from(1u8)];
    (same, heap_bytes(&p, &evaluation))
}

/// A large heap is only swept if enough was freed to pay for walking all its
/// blocks. Otherwise it grows.
#[test]
fn large_heap_is_swept_only_for_what_pays() {
    for bits in [32, 64] {
        let (joined, bytes) = joins_blocks_in_a_large_heap(bits, PAYS_FOR_A_SWEEP);
        assert!(joined, "{bits}");
        assert_eq!(bytes, LARGE_ARENA, "{bits}");
        let (joined, bytes) = joins_blocks_in_a_large_heap(bits, PAYS_FOR_A_SWEEP / 2);
        assert!(!joined, "{bits}");
        assert!(bytes > LARGE_ARENA, "{bits}");
    }
}

/// Frees `listed` bytes of the smallest blocks in a large heap whose arena is
/// otherwise in use, then requests a larger block and a small one.
///
/// Returns whether the larger block starts where the freed ones did, whether
/// the small one is the block freed last, and the size of the heap.
fn joins_listed_blocks_in_a_large_heap(bits: u16, listed: u64) -> (bool, bool, u64) {
    let word = u64::from(bits / 8);
    let conf = large_heap(bits);
    let (mut p, lib, allocate) = allocating(conf);
    let check = p.declare("check", &[], &[WORD, WORD]);
    p.define(check, |b, _| {
        let (small, kept, left, wanted) = (4, 4, 8, 100);
        let count = listed / (small * word);
        let first = block_of(b, allocate, small, word);
        repeat(b, count - 1, |b| {
            block_of(b, allocate, small, word);
        });
        block_of(b, allocate, kept, word);
        let rest = LARGE_ARENA / word - 4 - count * small - kept - left;
        fill(b, allocate, rest, word);
        let start = b.convert(WORD, first);
        release_end_to_end(b, &lib, start, count, small * word);
        let joined = block_of(b, allocate, wanted, word);
        let joined = b.compare(Relation::Equal, joined, first);
        let smallest = block_of(b, allocate, small, word);
        let smallest = b.convert(WORD, smallest);
        let last = b.constant(WORD, (count - 1) * small * word);
        let last = b.binary(Binary::Add, start, last);
        let listed = b.compare(Relation::Equal, smallest, last);
        b.ret(&[joined, listed]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
    let returned = evaluation.returned().unwrap();
    let one = BigUint::from(1u8);
    (
        returned[0] == one,
        returned[1] == one,
        heap_bytes(&p, &evaluation),
    )
}

/// Releases `count` neighboring blocks of `bytes` bytes, the first at `start`,
/// in order.
fn release_end_to_end(b: &mut Builder<'_>, lib: &Library, start: ValueId, count: u64, bytes: u64) {
    let zero = b.constant(WORD, 0);
    let end = b.constant(WORD, count * bytes);
    let bytes = b.constant(WORD, bytes);
    b.loop_(&[zero], &[], |b, state| {
        let done = b.compare(Relation::Equal, state[0], end);
        b.if_(done, &[], |b| b.break_(&[]), |b| b.yield_(&[]));
        let at = b.binary(Binary::Add, start, state[0]);
        let block = b.convert(ADDRESS, at);
        b.call(lib.release, &[block]);
        let next = b.binary(Binary::Add, state[0], bytes);
        b.continue_(&[next]);
    });
}

/// If the blocks on the size lists are enough to pay for a sweep, a large heap
/// joins them. Otherwise it grows, and they stay on their lists.
#[test]
fn large_heap_joins_listed_blocks_only_where_they_pay() {
    for bits in [32, 64] {
        let (joined, listed, bytes) = joins_listed_blocks_in_a_large_heap(bits, PAYS_FOR_A_SWEEP);
        assert!(joined && !listed, "{bits}");
        assert_eq!(bytes, LARGE_ARENA, "{bits}");
        let (joined, listed, bytes) =
            joins_listed_blocks_in_a_large_heap(bits, PAYS_FOR_A_SWEEP / 2);
        assert!(!joined && listed, "{bits}");
        assert!(bytes > LARGE_ARENA, "{bits}");
    }
}

/// Returns the mask for the size in word 0 of a cell that shares it: the low
/// byte of a 16-bit word, or the low 16 bits of a wider one, without the mark.
const fn size_bits(bits: u16) -> u64 {
    if bits == 16 { 0xfe } else { 0xfffe }
}

/// Returns the rest of word 0 of such a cell: the mark and some bits above the
/// size. A search that reads them as part of the size would leave the heap.
const fn beside_size(bits: u16) -> u64 {
    if bits == 16 { 0x0301 } else { 0x3_0001 }
}

struct SharedHeap {
    program: Program,
    library: Library,
    allocate: FunctionId,
}

fn shared_heap(config: Config) -> SharedHeap {
    let TestProgram { mut program, .. } = test_program();
    let sizes = natural::SizeWord::Shared {
        size: size_bits(config.word_bits),
    };
    let needs = Needs::from([Helper::Allocate]);
    let library = natural::append(&mut program, config, needs, Some(sizes), None).unwrap();
    let allocate = library.require(Helper::Allocate);
    SharedHeap {
        program,
        library,
        allocate,
    }
}

/// Returns the kinds of heap that can hold a cell that shares word 0, for each
/// word size.
fn shared_heaps() -> impl Iterator<Item = Config> {
    [16, 32, 64].into_iter().flat_map(|bits| {
        [
            natural::Heap::Globals { bytes: 1024 },
            natural::Heap::Requested { first_bytes: 1024 },
        ]
        .into_iter()
        .flat_map(move |heap| {
            [false, true].into_iter().map(move |size_classes| Config {
                heap,
                size_classes,
                ..config(bits)
            })
        })
    })
}

/// Allocates a block of `words` words, including its header.
fn block_of(b: &mut Builder<'_>, allocate: FunctionId, words: u64, word: u64) -> ValueId {
    let bytes = b.constant(WORD, (words - 3) * word);
    b.call_one(allocate, &[bytes])
}

fn word_0(b: &mut Builder<'_>, block: ValueId) -> ValueId {
    b.load(super::Width::Word, block, super::Offset::Words(0))
}

fn word_0_is(b: &mut Builder<'_>, block: ValueId, expected: u64) -> ValueId {
    let word = word_0(b, block);
    let expected = b.constant(WORD, expected);
    b.compare(Relation::Equal, word, expected)
}

/// Makes a block a cell's by setting the rest of word 0, as building a cell
/// does.
fn share_word_0(b: &mut Builder<'_>, block: ValueId, beside: u64) {
    let size = word_0(b, block);
    let rest = b.constant(WORD, beside);
    let shared = b.binary(Binary::Or, size, rest);
    b.store(super::Width::Word, block, super::Offset::Words(0), shared);
}

/// Calls `nat.extend` and returns 1 if `block` grew in place.
fn extended(b: &mut Builder<'_>, extend: FunctionId, block: ValueId, bytes: ValueId) -> ValueId {
    let at = b.call_one(extend, &[block, bytes]);
    let block = b.convert(WORD, block);
    let same = b.compare(Relation::Equal, at, block);
    b.convert(WORD, same)
}

fn all(b: &mut Builder<'_>, facts: &[ValueId]) -> ValueId {
    let mut every = b.constant(WORD, 1);
    for &fact in facts {
        every = b.binary(Binary::And, every, fact);
    }
    every
}

fn returns_one(p: &Program, check: FunctionId, config: Config) {
    let ObservedRun { evaluation, .. } = run(p, check, &[], config.word_bits);
    assert_eq!(
        evaluation.returned().unwrap(),
        [BigUint::from(1u8)],
        "{config:?}"
    );
}

/// Returns whether two blocks, each with its size in words, have no byte in
/// common.
fn blocks_apart(
    b: &mut Builder<'_>,
    left: (ValueId, u64),
    right: (ValueId, u64),
    word: u64,
) -> ValueId {
    let region = |(address, words): (ValueId, u64)| Region {
        address,
        bytes: words * word,
    };
    apart(b, region(left), region(right))
}

/// The large request makes the search start again from the first block, which
/// is a cell. If the search read the cell's whole word 0 as a size, it would
/// leave the heap.
#[test]
fn search_passes_a_cell_that_shares_word_0() {
    for config in shared_heaps() {
        let word = u64::from(config.word_bits / 8);
        let beside = beside_size(config.word_bits);
        let SharedHeap {
            mut program,
            allocate,
            ..
        } = shared_heap(config);
        let check = program.declare("check", &[], &[WORD]);
        program.define(check, |b, _| {
            let cell = block_of(b, allocate, 5, word);
            share_word_0(b, cell, beside);
            let next = block_of(b, allocate, 5, word);
            let large = block_of(b, allocate, 40, word);
            let last = block_of(b, allocate, 5, word);
            let kept = word_0_is(b, cell, (5 * word) | beside);
            let large_apart = blocks_apart(b, (large, 40), (next, 5), word);
            let last_apart = blocks_apart(b, (last, 5), (cell, 5), word);
            let every = all(b, &[kept, large_apart, last_apart]);
            b.ret(&[every]);
        });
        returns_one(&program, check, config);
    }
}

/// The search reads the size of a free block without a mask, so releasing a
/// cell must leave only the size in word 0.
#[test]
fn freed_cell_leaves_its_size_alone_in_word_0() {
    for config in shared_heaps() {
        let word = u64::from(config.word_bits / 8);
        let beside = beside_size(config.word_bits);
        let SharedHeap {
            mut program,
            library,
            allocate,
        } = shared_heap(config);
        let check = program.declare("check", &[], &[WORD]);
        program.define(check, |b, _| {
            // The first is small enough for a size list, and the second is too
            // large.
            let facts: Vec<_> = [5, 40]
                .into_iter()
                .map(|words| {
                    let cell = block_of(b, allocate, words, word);
                    // A block in use after the cell keeps the cell from being
                    // joined to the free space.
                    block_of(b, allocate, 6, word);
                    share_word_0(b, cell, beside);
                    b.call(library.release, &[cell]);
                    word_0_is(b, cell, words * word)
                })
                .collect();
            let every = all(b, &facts);
            b.ret(&[every]);
        });
        returns_one(&program, check, config);
    }
}

/// Allocates a cell of `words` words with the library's cell allocator.
fn cell_of(b: &mut Builder<'_>, library: &Library, words: u64, bits: u16) -> ValueId {
    let word = u64::from(bits / 8);
    let beside = beside_size(bits);
    match library.shared_cell.unwrap() {
        natural::CellBlocks::Listed(cell) => {
            let shared = b.constant(WORD, (words * word) | beside);
            b.call_one(cell, &[shared])
        }
        natural::CellBlocks::Marked(cell) => {
            let bytes = b.constant(WORD, (words - 3) * word);
            let rest = b.constant(WORD, beside);
            b.call_one(cell, &[bytes, rest])
        }
        natural::CellBlocks::InPlace(allocate) => {
            let block = block_of(b, allocate, words, word);
            share_word_0(b, block, beside);
            block
        }
    }
}

/// The allocated block has the requested word 0. A freed cell can be allocated
/// again and then has a count of one.
#[test]
fn cell_allocator_answers_a_block_holding_the_shared_word() {
    for config in shared_heaps() {
        let bits = config.word_bits;
        let shared = (5 * u64::from(bits / 8)) | beside_size(bits);
        let SharedHeap {
            mut program,
            library,
            ..
        } = shared_heap(config);
        let check = program.declare("check", &[], &[WORD]);
        program.define(check, |b, _| {
            let first = cell_of(b, &library, 5, bits);
            let held = word_0_is(b, first, shared);
            b.call(library.release, &[first]);
            let again = cell_of(b, &library, 5, bits);
            let again_held = word_0_is(b, again, shared);
            let counted = b.load(super::Width::Word, again, super::Offset::Words(1));
            let one = b.constant(WORD, 1);
            let counted_once = b.compare(Relation::Equal, counted, one);
            let every = all(b, &[held, again_held, counted_once]);
            b.ret(&[every]);
        });
        returns_one(&program, check, config);
    }
}

/// A free block of six words is too small to split for a cell of four.
///
/// The cell gets the whole block, and word 0 keeps the block's size. A heap
/// with a single run finds that block, but a heap that grows splits its front
/// first.
#[test]
fn cell_in_a_block_left_larger_keeps_the_blocks_size() {
    for config in shared_heaps() {
        let bits = config.word_bits;
        let word = u64::from(bits / 8);
        let SharedHeap {
            mut program,
            library,
            allocate,
        } = shared_heap(config);
        let check = program.declare("check", &[], &[WORD]);
        program.define(check, |b, _| {
            block_of(b, allocate, 5, word);
            let six = block_of(b, allocate, 6, word);
            block_of(b, allocate, 40, word);
            b.call(library.release, &[six]);
            let four = cell_of(b, &library, 4, bits);
            let whole = matches!(config.heap, natural::Heap::Globals { .. });
            let granted = if whole { 6 } else { 4 };
            let own_size = word_0_is(b, four, (granted * word) | beside_size(bits));
            b.ret(&[own_size]);
        });
        returns_one(&program, check, config);
    }
}

/// Freed blocks aren't counted, whether the heap or a size list has them.
/// Blocks with a claim when the program ends are.
#[test]
fn counts_blocks_claimed_at_the_end() {
    let heaps = [
        natural::Heap::Globals { bytes: 4096 },
        natural::Heap::Requested { first_bytes: 256 },
    ];
    for bits in [32, 64] {
        for heap in heaps {
            for size_classes in [false, true] {
                for kept in [0, 3] {
                    let conf = Config {
                        heap,
                        size_classes,
                        ..config(bits)
                    };
                    assert_eq!(
                        claimed_at_the_end(conf, kept),
                        Some(kept),
                        "{bits} bits, {heap:?}, size lists {size_classes}"
                    );
                }
            }
        }
    }
}

/// Runs a program that makes and releases 20 products and then makes `kept`
/// more. Returns how many blocks still have a claim at the end.
fn claimed_at_the_end(conf: Config, kept: usize) -> Option<usize> {
    let fixture = program(conf, Needs::from([Helper::Mul]));
    let (mut p, lib) = (fixture.program, fixture.library);
    let large = (BigUint::from(1u8) << 128usize) + BigUint::from(257u32);
    let large = natural::constant(&mut p, conf, &large).unwrap();
    p.define(fixture.entry, |b, _| {
        let multiply = |b: &mut Builder<'_>| {
            let large = Library::constant_handle(b, large);
            b.call_one(lib.require(Helper::Mul), &[large, large])
        };
        repeat(b, 20, |b| {
            let product = multiply(b);
            lib.release_value(b, product);
        });
        for _ in 0..kept {
            multiply(b);
        }
        let zero = b.constant(WORD, 0);
        b.ret(&[zero]);
    });
    let ObservedRun { evaluation, .. } = run(&p, fixture.entry, &[], conf.word_bits);
    natural::live_objects(&p, &evaluation)
}

fn mapped_heap() -> Config {
    Config {
        heap: natural::Heap::Mapped { first_bytes: 4096 },
        ..growing_heap(64)
    }
}

/// A block too large for the heap gets a mapping of its own. It keeps its
/// contents when it grows, even if it moves. Releasing it leaves no block in
/// use.
#[test]
fn large_block_is_mapped_grown_and_kept() {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let extend = lib.define_extend(&mut p).unwrap();
    let check = p.declare("check", &[], &[WORD]);
    p.define(check, |b, _| {
        let bytes = b.constant(WORD, 200_000);
        let block = b.call_one(allocate, &[bytes]);
        let seven = b.constant(WORD, 7);
        b.store(super::Width::Word, block, super::Offset::Words(3), seven);
        let more = b.constant(WORD, 1 << 20);
        let grown = b.call_one(extend, &[block, more]);
        let moved = b.convert(Class::Address, grown);
        let kept = b.load(super::Width::Word, moved, super::Offset::Words(3));
        b.call(lib.release, &[moved]);
        b.ret(&[kept]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), [BigUint::from(7u8)]);
    assert_eq!(evaluation.mappings.len(), 1, "only the kept one");
    assert_eq!(natural::live_objects(&p, &evaluation), Some(0));
}

/// Allocates a block that starts on an odd page. The evaluator leaves a guard
/// page after each mapping, so a first mapping of 32 pages makes the next one
/// start on an odd page.
fn on_odd_page(b: &mut Builder<'_>, allocate: FunctionId, lib: &Library, bytes: u64) -> ValueId {
    let first = block_of(b, allocate, natural::LARGE_BYTES / 8, 8);
    b.call(lib.release, &[first]);
    block_of(b, allocate, bytes / 8, 8)
}

#[test]
fn mapped_prefix_must_fit_in_page_rounding() {
    let whole = natural::LARGE_BYTES + natural::PAGE;
    for (request, usable) in [
        (whole - 64, whole - 64),
        (whole - 56, whole),
        (whole, whole),
        (natural::LARGE_BYTES - 32, natural::LARGE_BYTES),
    ] {
        let (mut p, lib, allocate) = allocating(mapped_heap());
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let block = on_odd_page(b, allocate, &lib, request);
            let size = word_0(b, block);
            b.call(lib.release, &[block]);
            b.ret(&[size]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), [BigUint::from(usable)]);
        assert_eq!(evaluation.mappings.len(), 1, "only the kept one");
        assert_eq!(natural::live_objects(&p, &evaluation), Some(0));
    }
}

#[test]
fn a_live_mapping_is_counted_after_its_prefix() {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[WORD]);
    p.define(check, |b, _| {
        let block = on_odd_page(b, allocate, &lib, natural::LARGE_BYTES + 8);
        let size = word_0(b, block);
        b.ret(&[size]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    assert_eq!(natural::live_objects(&p, &evaluation), Some(1));
}

#[test]
fn growth_reclaims_the_prefix_only_when_needed() {
    let whole = natural::LARGE_BYTES + natural::PAGE;
    for (bytes, prefix) in [(whole, 0), (whole + 8, 64), (whole + natural::PAGE, 0)] {
        let (mut p, lib, allocate) = allocating(mapped_heap());
        let extend = lib.define_extend(&mut p).unwrap();
        let check = p.declare("check", &[], &[WORD, WORD]);
        p.define(check, |b, _| {
            let block = on_odd_page(b, allocate, &lib, whole - 64);
            let seven = b.constant(WORD, 7);
            b.store(super::Width::Word, block, super::Offset::Words(3), seven);
            let more = b.constant(WORD, bytes - 24);
            let grown = b.call_one(extend, &[block, more]);
            let moved = b.convert(ADDRESS, grown);
            let kept = b.load(super::Width::Word, moved, super::Offset::Words(3));
            let size = word_0(b, moved);
            b.call(lib.release, &[moved]);
            b.ret(&[kept, size]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
        let usable = bytes.next_multiple_of(natural::PAGE) - prefix;
        assert_eq!(
            evaluation.returned().unwrap(),
            [BigUint::from(7u8), BigUint::from(usable)]
        );
        assert_eq!(evaluation.counts.copies, u64::from(prefix == 0));
        assert_eq!(evaluation.mappings.len(), 1, "only the kept one");
        assert_eq!(natural::live_objects(&p, &evaluation), Some(0));
    }
}

/// Releases two blocks of the sizes in `released` and then allocates one of
/// `bytes` bytes.
///
/// Returns the address of each block and the size of the last, then how many
/// mappings are left and how many blocks are in use.
fn after_releases(released: [u64; 2], bytes: u64) -> (Vec<BigUint>, usize, Option<usize>) {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[WORD, WORD, WORD, WORD]);
    p.define(check, |b, _| {
        let blocks = released.map(|bytes| block_of(b, allocate, bytes / 8, 8));
        for block in blocks {
            // Overwrite the block, so that old contents could be mistaken for a
            // header.
            for word in 3..12 {
                let seven = b.constant(WORD, 7);
                b.store(super::Width::Word, block, super::Offset::Words(word), seven);
            }
            b.call(lib.release, &[block]);
        }
        let last = block_of(b, allocate, bytes / 8, 8);
        let size = word_0(b, last);
        let [first, second] = blocks.map(|block| b.convert(WORD, block));
        let last = b.convert(WORD, last);
        b.ret(&[first, second, last, size]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    (
        evaluation.returned().unwrap().to_vec(),
        evaluation.mappings.len(),
        natural::live_objects(&p, &evaluation),
    )
}

/// In each round, allocates blocks of `times` twice `LARGE_BYTES` and releases
/// them in order.
///
/// Returns the addresses in each round, and the sizes of the mappings that are
/// left, as multiples of twice `LARGE_BYTES` in increasing order.
fn rounds<const N: usize>(rounds: usize, times: [u64; N]) -> (Vec<Vec<BigUint>>, Vec<u64>) {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let large = 2 * natural::LARGE_BYTES;
    let check = p.declare("check", &[], &vec![WORD; rounds * N]);
    p.define(check, |b, _| {
        let mut at = Vec::new();
        for _ in 0..rounds {
            let blocks = times.map(|times| block_of(b, allocate, times * large / 8, 8));
            at.extend(blocks.map(|block| b.convert(WORD, block)));
            for block in blocks {
                b.call(lib.release, &[block]);
            }
        }
        b.ret(&at);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    assert_eq!(natural::live_objects(&p, &evaluation), Some(0));
    let at = evaluation.returned().unwrap();
    let left = evaluation.mappings.values();
    let mut left: Vec<_> = left
        .map(|bytes| u64::try_from(bytes.len()).unwrap() / large)
        .collect();
    left.sort_unstable();
    (at.chunks(N).map(<[_]>::to_vec).collect(), left)
}

#[test]
fn blocks_of_a_round_take_the_pages_of_the_round_before() {
    let (at, left) = rounds(2, [1, 3, 2, 1]);
    assert_eq!(at[0], at[1]);
    assert_eq!(left, [1, 1, 2, 3]);
}

#[test]
fn the_shortest_run_gives_way_where_every_slot_is_taken() {
    let (_, left) = rounds(1, [2, 1, 3, 4, 5]);
    assert_eq!(left, [2, 3, 4, 5]);
}

#[test]
fn a_block_holds_no_more_of_the_kept_pages_than_it_needs() {
    let large = 2 * natural::LARGE_BYTES;
    for bytes in [large / 2, 4 * large, large + natural::PAGE] {
        let (at, mapped, live) = after_releases([large, 8 * large], bytes);
        assert_eq!(at[2], at[1]);
        assert!(at[3] >= BigUint::from(bytes));
        assert!(at[3] <= BigUint::from(bytes + natural::PAGE));
        assert_eq!((mapped, live), (2, Some(1)), "{bytes} bytes");
    }
}

#[test]
fn a_request_for_more_than_the_kept_pages_replaces_them() {
    let large = 2 * natural::LARGE_BYTES;
    let (at, mapped, live) = after_releases([large, large], 4 * large);
    assert_ne!(at[2], at[1]);
    assert_eq!((mapped, live), (1, Some(1)));
}

/// The most in use at once was six times `large` bytes. The last block uses
/// five, so one may be kept.
#[test]
fn no_more_is_mapped_than_was_in_use_at_once() {
    let large = 2 * natural::LARGE_BYTES;
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[]);
    p.define(check, |b, _| {
        let blocks = [2, 4].map(|times| block_of(b, allocate, times * large / 8, 8));
        for block in blocks {
            b.call(lib.release, &[block]);
        }
        block_of(b, allocate, 5 * large / 8, 8);
        b.ret(&[]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    let mut mapped: Vec<_> = evaluation.mappings.values().map(Vec::len).collect();
    mapped.sort_unstable();
    assert_eq!(
        mapped,
        [1, 5].map(|times| times * usize::try_from(large).unwrap())
    );
    assert_eq!(natural::live_objects(&p, &evaluation), Some(1));
}

/// Releases a block of four times `LARGE_BYTES`, allocates one of `LARGE_BYTES`
/// in its place and grows it to `bytes`. Returns whether it stayed in place,
/// and how many blocks are in use.
fn grown_over_kept_pages(bytes: u64) -> (bool, Option<usize>) {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let extend = lib.define_extend(&mut p).unwrap();
    let check = p.declare("check", &[], &[WORD, WORD, WORD]);
    p.define(check, |b, _| {
        let large = block_of(b, allocate, 4 * natural::LARGE_BYTES / 8, 8);
        b.call(lib.release, &[large]);
        let block = block_of(b, allocate, natural::LARGE_BYTES / 8, 8);
        let seven = b.constant(WORD, 7);
        b.store(super::Width::Word, block, super::Offset::Words(3), seven);
        let more = b.constant(WORD, bytes - 24);
        let grown = b.call_one(extend, &[block, more]);
        let moved = b.convert(ADDRESS, grown);
        let kept = b.load(super::Width::Word, moved, super::Offset::Words(3));
        let block = b.convert(WORD, block);
        b.ret(&[block, grown, kept]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    let at = evaluation.returned().unwrap();
    assert_eq!(at[2], BigUint::from(7u8));
    (at[0] == at[1], natural::live_objects(&p, &evaluation))
}

#[test]
fn a_block_grows_over_the_kept_pages_after_it() {
    let large = natural::LARGE_BYTES;
    assert_eq!(grown_over_kept_pages(2 * large), (true, Some(1)));
    assert_eq!(grown_over_kept_pages(4 * large), (true, Some(1)));
    assert_eq!(grown_over_kept_pages(8 * large), (false, Some(1)));
}

#[test]
fn a_released_block_joins_the_kept_pages_after_it() {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[WORD, WORD]);
    p.define(check, |b, _| {
        let whole = block_of(b, allocate, 4 * natural::LARGE_BYTES / 8, 8);
        b.call(lib.release, &[whole]);
        let front = block_of(b, allocate, natural::LARGE_BYTES / 8, 8);
        b.call(lib.release, &[front]);
        let again = block_of(b, allocate, 4 * natural::LARGE_BYTES / 8, 8);
        let at = [whole, again].map(|block| b.convert(WORD, block));
        b.ret(&at);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    let at = evaluation.returned().unwrap();
    assert_eq!(at[0], at[1]);
    assert_eq!(evaluation.mappings.len(), 1);
}

#[test]
fn the_heap_unmaps_the_kept_pages_before_it_grows() {
    let (mut p, lib, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[WORD]);
    p.define(check, |b, _| {
        let large = [1, 2].map(|times| block_of(b, allocate, times * natural::LARGE_BYTES / 8, 8));
        for block in large {
            b.call(lib.release, &[block]);
        }
        let small = block_of(b, allocate, natural::LARGE_BYTES / 16, 8);
        let size = word_0(b, small);
        b.ret(&[size]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    assert!(evaluation.returned().is_some());
    assert!(evaluation.mappings.is_empty());
}

/// A block just below the least size for a mapping is allocated in the heap.
#[test]
fn block_below_a_mapping_lies_in_the_heap() {
    let (mut p, _, allocate) = allocating(mapped_heap());
    let check = p.declare("check", &[], &[WORD]);
    p.define(check, |b, _| {
        let bytes = b.constant(WORD, 124 * 1024);
        b.call_one(allocate, &[bytes]);
        let one = b.constant(WORD, 1);
        b.ret(&[one]);
    });
    let ObservedRun { evaluation, .. } = run(&p, check, &[], 64);
    assert!(evaluation.mappings.is_empty());
}

/// The last byte of a request picks its size list. The next byte
/// needs another word, even at the end of the last list.
#[test]
fn takes_whole_words_from_the_matching_size_list() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = growing_heap(bits);
        let (mut p, lib, allocate) = allocating(conf);
        let check = p.declare("check", &[], &[WORD]);
        p.define(check, |b, _| {
            let mut checks = Vec::new();
            for words in [1, 2, 32] {
                let first = b.constant(WORD, (words - 1) * word + 1);
                let last = b.constant(WORD, words * word);
                let next = b.constant(WORD, words * word + 1);
                let block = b.call_one(allocate, &[first]);
                b.call(lib.release, &[block]);
                let other = b.call_one(allocate, &[next]);
                let again = b.call_one(allocate, &[last]);
                checks.push(b.compare(Relation::Equal, block, again));
                b.call(lib.release, &[again]);
                b.call(lib.release, &[other]);
            }
            let passed = all(b, &checks);
            b.ret(&[passed]);
        });
        returns_one(&p, check, conf);
    }
}

/// Neither zero nor a request whose block size would wrap has a size list.
#[test]
fn requests_outside_the_size_lists_still_check_the_capacity() {
    for bits in [32, 64] {
        let conf = growing_heap(bits);
        let (p, _, allocate) = allocating(conf);
        let zero = run(&p, allocate, &[BigUint::from(0u8)], bits);
        assert!(zero.evaluation.returned().is_some());
        let max = u64::MAX >> (64 - bits);
        let huge = run(&p, allocate, &[BigUint::from(max)], bits);
        assert_eq!(huge.evaluation.halted().unwrap(), [BigUint::from(2u8)]);
    }
}
