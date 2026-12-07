use num_bigint::BigUint;

use super::evaluate::{self, Evaluation, Host, HostResult, Memory};
use super::natural::{self, Config, Helper, Library, Needs};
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
                // An immediate is twice its number; a handle names its
                // object one past it.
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
                // Each digit is a word, and the last is not zero.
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

fn program(config: Config, needs: Needs) -> RuntimeFixture {
    let TestProgram {
        program: mut p,
        entry,
    } = test_program();
    let lib = natural::append(&mut p, config, needs).unwrap();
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
    // The handle naming the object laid out there.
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
    };
    for conf in [bad(8, 64), bad(16, 7), bad(16, 65536), bad(32, 17)] {
        let (mut p, _) = Program::new("bad");
        assert!(natural::append(&mut p, conf, Needs::default()).is_err());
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
    // Knuth's rare case, as Hacker's Delight tests it: an estimate still one
    // too big after its corrections, so a divisor is added back. Digits
    // from the least: [0, 0, B/2, B/2 - 1] by [1, 0, B/2].
    let digit = n(1) << usize::from(bits);
    let half = &digit >> 1usize;
    let square = &digit * &digit;
    pairs.push((
        &half * &square + (&half - n(1)) * &square * &digit,
        &half * &square + n(1),
    ));
    // A carry and a borrow across whole words of ones, and quotients whose
    // remainders are zero or one either side of a digit.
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
    // Several digits by several, at every word width, each way round: a
    // product's rows are one number's digits, whichever it is.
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
    // Each width both with the digit runs written here and with them left
    // to a target, as the evaluator runs them.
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

/// A program dividing only by words carries no long division: none of the
/// routines it calls are there.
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

/// Dividing by a word answers what dividing by that number does, for every
/// dividend: by zero, across the immediate boundary, and by the largest.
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

/// A check for each division by a word: what it answers, then its dividend,
/// which it borrows.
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

/// One product of two 160-bit numbers takes a block of its own size, and the
/// rest of the heap is not written.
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

/// Check the first and last word of a block, then release it.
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

/// Take blocks of many sizes and release them in any order, and return how
/// many words of them another block wrote.
fn use_randomly(b: &mut Builder<'_>, lib: &Library, random: &mut Random, word: u64) -> ValueId {
    const MOST_HELD_WORDS: u64 = 120;
    let mut held: Vec<Held> = Vec::new();
    let mut wrong = b.constant(WORD, 0);
    for mark in 1..=150 {
        let words = 1 + random.below(24);
        let holding: u64 = held.iter().map(|held| held.words + 3).sum();
        if holding + words + 3 > MOST_HELD_WORDS || (random.below(3) == 0 && !held.is_empty()) {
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

/// About half of the heap is held at most, with and without size lists.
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
            let wrong = use_randomly(b, &lib, &mut random, word);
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

/// Every binary operation the runtime answers for naturals.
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
            // Arithmetic borrows rather than consumes or mutates operands.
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
        };
        let fixture = program(conf, Needs::from([Helper::FromWord, Helper::Mul]));
        let mut p = fixture.program;
        let lib = fixture.library;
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
        // The heap, its two words of state, then the two objects a product
        // writes an immediate operand into.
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

#[test]
fn rejects_reference_count_overflow() {
    for bits in [16, 32, 64] {
        let conf = config(bits);
        let RuntimeFixture {
            program: mut p,
            library: lib,
            ..
        } = program(conf, Needs::from([Helper::FromWord]));
        let check = p.declare("count_overflow", &[], &[WORD]);
        let max = u64::MAX >> (64 - bits);
        p.define(check, |b, _| {
            let one = b.constant(WORD, 1);
            let object = object(b, &lib, 1);
            let object = address(b, object);
            // Test-only injection: no feasible test needs MAX-1 live aliases.
            let count = b.constant(WORD, max - 1);
            b.store(super::Width::Word, object, super::Offset::Words(1), count);
            b.call(lib.retain, &[object]);
            b.ret(&[one]);
        });
        let ObservedRun { evaluation, .. } = run(&p, check, &[], bits);
        assert_eq!(evaluation.halted().unwrap(), [BigUint::from(2u8)]);
        let word = usize::from(bits / 8);
        assert_eq!(read_word(&evaluation.globals[word..2 * word]), max - 1);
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

/// A natural held as an object: `value` past where immediates stop.
fn object(b: &mut Builder<'_>, lib: &Library, value: u64) -> ValueId {
    promote(b, lib, lib.half + value)
}

/// Where the object a natural's handle names lies: one before it.
fn address(b: &mut Builder<'_>, handle: ValueId) -> ValueId {
    let encoded = b.convert(WORD, handle);
    let one = b.constant(WORD, 1);
    let at = b.binary(Binary::Sub, encoded, one);
    b.convert(ADDRESS, at)
}

/// What [`object`] holds.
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
        };
        let TestProgram {
            program: mut p,
            entry,
        } = test_program();
        let sentinel = p.intern(&[0xa5]);
        p.global(&[0x5a]);
        let lib =
            natural::append(&mut p, conf, Needs::from([Helper::FromWord, Helper::Mul])).unwrap();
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
        for retaining in [false, true] {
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
                let function = if retaining { lib.retain } else { lib.release };
                b.call(function, &[object]);
                b.ret(&[zero]);
            });
            let ObservedRun { evaluation, seen } = run(&p, entry, &[], bits);
            assert_eq!(evaluation.halted().unwrap(), [BigUint::from(2u8)]);
            assert!(seen.is_empty());
            assert_heap_is_free(&p, &evaluation, conf);
        }
    }
}

/// A block whose last claim goes is kept on its size's list and passed out
/// again for the next request of that size, and the lists are given back
/// to the search before the heap grows: three small blocks freed and one
/// large enough to want them fits the first arena rather than a second.
#[test]
fn reuses_and_coalesces_blocks_before_growth() {
    for bits in [32, 64] {
        let word = u64::from(bits / 8);
        let conf = Config {
            heap: natural::Heap::Requested { first_bytes: 1024 },
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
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
            // The arena less its header and the rest of what was asked.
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

struct Region {
    address: ValueId,
    bytes: u64,
}

/// Whether the `length` bytes from `left` and those from `right` share
/// none.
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

/// Ask for the blocks [`resumes_free_list_search_after_coalescing`]
/// asks for, `word` bytes a word, and answer whether the last two share no
/// memory.
fn joined_and_over(b: &mut Builder<'_>, lib: &Library, allocate: FunctionId, word: u64) -> ValueId {
    // Two blocks too large for a list, three small enough, and the rest of
    // the arena's blocks, after its header of two words.
    let (big, small) = (53, 23);
    let rest = 4096 / word - 2 - 2 * big - 3 * small;
    // Too large for the two joined, and not for the second and the listed
    // three, which the search may join only once the lists are given back.
    let (requested, over) = (2 * big + 8, 2 * big - 6);
    // A block of `words` words, header and all.
    let allocate_words = |b: &mut Builder<'_>, words: u64| {
        let bytes = b.constant(WORD, words * word - (4 * word - 1));
        b.call_one(allocate, &[bytes])
    };
    let first = allocate_words(b, big);
    let second = allocate_words(b, big);
    let listed: Vec<_> = (0..3).map(|_| allocate_words(b, small)).collect();
    allocate_words(b, rest);
    // The search now begins at the second.
    b.call(lib.release, &[first]);
    let first = allocate_words(b, big);
    for block in [first, second].into_iter().chain(listed) {
        b.call(lib.release, &[block]);
    }
    let joined = allocate_words(b, requested);
    // What lies in it is not a header that says it is free.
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

/// A search that finds no room iterates every arena, joining free blocks
/// as it goes, and may join the block it began at into the one before it.
/// Looking again once the size lists are given back, it begins at the
/// first block, not inside that joined one: a block met there would be
/// passed out while the joined one, which still counts it, is passed out
/// again over it.
#[test]
fn resumes_free_list_search_after_coalescing() {
    for bits in [32, 64] {
        let conf = Config {
            heap: natural::Heap::Requested { first_bytes: 4096 },
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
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
