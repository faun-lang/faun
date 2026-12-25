//! Images run on the emulated board of `board.py`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use faun_machine::ir::evaluate::{Config, RejectHost, evaluate};
use faun_machine::ir::{
    Binary, Builder, Class, FunctionId, Offset, Program, Relation, Returns, ValueId, Width,
};
use faun_machine::programs::{self, abi, arithmetic, control, image};
use faun_machine::targets::{Accepted, SymbolTable, Target, prepare};

use crate::Armv6mMkr1010;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static CREATED: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "faun-mkr1010-{}-{}",
            std::process::id(),
            CREATED.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).expect("somewhere to write images");
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run(programs: &[Program]) -> Vec<String> {
    let scratch = Scratch::new();
    let images: Vec<PathBuf> = programs
        .iter()
        .enumerate()
        .map(|(at, program)| {
            let path = scratch.0.join(at.to_string());
            Armv6mMkr1010
                .image_file()
                .write(&image(&Armv6mMkr1010, program), &path)
                .expect("an image written")
        })
        .collect();
    let output = Command::new("python3")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("board.py"))
        .args(&images)
        .output()
        .expect("python3 on the path");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let said = String::from_utf8(output.stdout).expect("text");
    let said: Vec<String> = said.lines().map(str::to_owned).collect();
    assert_eq!(said.len(), programs.len(), "a line for each image");
    said
}

fn assert_statuses(cases: Vec<(String, Program, u32)>) {
    let mut names = Vec::new();
    let mut programs = Vec::new();
    for (name, program, status) in cases {
        names.push((name, format!("status {status}")));
        programs.push(program);
    }
    let said = run(&programs);
    let wrong: Vec<_> = names
        .iter()
        .zip(&said)
        .filter(|((_, expected), said)| expected != *said)
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn computes_arithmetic_at_boundaries() {
    let mut cases = Vec::new();
    for bits in [0, 1, 7, 8, 9, 15, 16, 31, 32] {
        for op in [
            Binary::Mul,
            Binary::Div,
            Binary::Mod,
            Binary::Monus,
            Binary::And,
            Binary::Or,
            Binary::Xor,
        ] {
            let program = arithmetic::boundaries(bits, op);
            cases.push((format!("{bits} {op:?}"), program, 0));
        }
    }
    for (name, program) in [
        ("byte products", arithmetic::byte_products()),
        ("byte average", arithmetic::widened_byte_average()),
        ("odd conversion", arithmetic::odd_conversion()),
        ("zero conversion", arithmetic::zero_conversion()),
        ("doubling", arithmetic::doubles_across_bytes()),
        ("shifts", arithmetic::shifts_by_powers_of_two()),
    ] {
        cases.push((name.to_owned(), program, 0));
    }
    assert_statuses(cases);
}

/// Frame slots, as written and as preparation leaves them.
#[test]
fn runs_frame_programs() {
    let mut cases = Vec::new();
    for (name, program, status) in programs::frames::all() {
        let prepared = prepare(&Armv6mMkr1010, &program)
            .expect("a program with frame slots")
            .into_program();
        cases.push((format!("{name} as written"), program, u32::from(status)));
        cases.push((format!("{name} prepared"), prepared, u32::from(status)));
    }
    assert_statuses(cases);
}

/// Choices, which preparation writes as short branches.
#[test]
fn runs_select_programs() {
    let mut cases = Vec::new();
    let mut programs = programs::selects::narrow().to_vec();
    programs.push(("frame slots", programs::selects::chooses_frame_slots(), 21));
    for (name, program, status) in programs {
        let refused = Accepted::by(&Armv6mMkr1010, program.clone()).unwrap_err();
        assert!(refused.contains("cannot run Select"), "{name}: {refused}");
        let prepared = prepare(&Armv6mMkr1010, &program)
            .expect("a program that chooses")
            .into_program();
        cases.push((name.to_owned(), prepared, u32::from(status)));
    }
    assert_statuses(cases);
}

/// Far more calls in tail position than the board's stack has frames for.
#[test]
fn runs_tail_calls_in_constant_stack() {
    let cases = programs::tails::all(100_000)
        .into_iter()
        .map(|(name, program, status)| {
            let prepared = prepare(&Armv6mMkr1010, &program)
                .expect("a program that calls")
                .into_program();
            let status = u32::try_from(status).expect("a status below 97");
            (name.to_owned(), prepared, status)
        })
        .collect();
    assert_statuses(cases);
}

#[test]
fn shifts_by_runtime_distances() {
    let mut cases = Vec::new();
    for bits in [1u16, 8, 9, 31, 32] {
        let max = u64::MAX >> (64 - bits);
        for op in [Binary::ShiftUp, Binary::ShiftDown] {
            let pairs: Vec<(u64, u64)> = (0..u64::from(bits))
                .filter(|&by| by <= max)
                .map(|by| match op {
                    Binary::ShiftUp => (max >> by, by),
                    _ => (max, by),
                })
                .collect();
            let program = prepare(&Armv6mMkr1010, &arithmetic::cases(bits, op, &pairs))
                .expect("a supported program")
                .into_program();
            cases.push((format!("{bits} {op:?}"), program, 0));
        }
    }
    assert_statuses(cases);
}

#[test]
fn passes_values_past_the_registers() {
    let mut cases = Vec::new();
    for params in [0, 1, 4, 5, 9, 17] {
        for results in [1, 4, 5, 9] {
            let name = format!("{params} to {results}");
            cases.push((name, abi::function(params, results), 0));
        }
    }
    cases.push(("a pointer twice".to_owned(), abi::pointer_pair(), 0));
    for kind in [
        abi::Transfer::If,
        abi::Transfer::LoopState,
        abi::Transfer::LoopResults,
    ] {
        cases.push((format!("{kind:?}"), abi::region(kind, 12), 0));
    }
    assert_statuses(cases);
}

#[test]
fn runs_control_flow_and_globals() {
    let cases = [
        ("empty", programs::empty(), 0),
        ("two and two", programs::two_and_two(), 4),
        ("a call", programs::calls_a_function(), 42),
        ("recursion", programs::recurses(), 6),
        ("values over a call", programs::values_survive_a_call(), 45),
        ("a global", programs::counts_in_a_global(), 3),
        ("eight bits", programs::wraps_at_eight_bits(), 4),
        ("a total", programs::carries_a_total_into_an_arm(9), 9),
        ("entry returns", control::entry_returns(1), 42),
        ("entry returns otherwise", control::entry_returns(0), 17),
        ("function returns", control::function_returns(1), 42),
    ];
    assert_statuses(
        cases
            .into_iter()
            .map(|(name, program, status)| (name.to_owned(), program, status))
            .collect(),
    );
}

/// An arm of 100, 600 or 3000 instructions is past the reach of a
/// conditional branch, of two and of a jump.
#[test]
fn branches_past_each_reach() {
    let mut cases = Vec::new();
    for steps in [100, 600, 3000] {
        for first in [true, false] {
            let program = programs::a_branch_over_a_long_arm(steps, first);
            let status = u32::try_from(steps).expect("a small count");
            cases.push((format!("{steps} {first}"), program, status));
        }
    }
    assert_statuses(cases);
}

/// A call to this hides a constant from the passes above the target.
fn declare_identity(program: &mut Program) -> FunctionId {
    let identity = program.declare("identity", &[Class::Word], &[Class::Word]);
    program.define(identity, |b, args| {
        let value = args[0];
        b.ret(&[value]);
    });
    identity
}

/// Each sum needs a literal of its own, so the pools come between
/// instructions that run.
#[test]
fn loads_more_literals_than_one_pool_reaches() {
    let (mut program, main) = Program::new("main");
    let identity = declare_identity(&mut program);
    let numbers: Vec<u64> = (0..900).map(|at| 0x1234_5601 + at * 0x101).collect();
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let mut total = b.call_one(identity, &[zero]);
        for &number in &numbers {
            let number = b.constant(Class::Word, number);
            total = b.binary(Binary::Xor, total, number);
        }
        b.ret(&[total]);
    });
    let expected = numbers.iter().fold(0, |total, number| total ^ number);
    let expected = u32::try_from(expected).expect("a word");
    assert_statuses(vec![("literals".to_owned(), program, expected)]);
}

/// Every value is live to the end, so nearly all are in a frame too large
/// for an instruction to address.
#[test]
fn addresses_a_frame_past_an_instructions_reach() {
    let (mut program, main) = Program::new("main");
    let identity = declare_identity(&mut program);
    program.define(main, |b, _| {
        let values: Vec<ValueId> = (0..500)
            .map(|at| {
                let number = b.constant(Class::Word, at);
                b.call_one(identity, &[number])
            })
            .collect();
        let mut total = b.constant(Class::Word, 0);
        for &value in values.iter().rev().chain(&values) {
            let three = b.constant(Class::Word, 3);
            let scaled = b.binary(Binary::Mul, total, three);
            total = b.binary(Binary::Xor, scaled, value);
        }
        b.ret(&[total]);
    });
    let expected = (0..500u32)
        .rev()
        .chain(0..500)
        .fold(0u32, |total, value| total.wrapping_mul(3) ^ value);
    assert_statuses(vec![("a large frame".to_owned(), program, expected)]);
}

/// Each routine touches its own width and nothing beside it.
#[test]
fn registers_are_accessed_at_their_width() {
    let mut cases = Vec::new();
    for (bits, after) in [(8, 0x4433_22DD_u32), (16, 0x4433_CCDD), (32, 0xAABB_CCDD)] {
        let (mut program, main) = Program::new("main");
        let word = Class::Word;
        let poke = format!("poke{bits}!");
        let poke = program.external(&poke, &[word, word], Returns::Values(&[]));
        let peek = format!("peek{bits}!");
        let narrow = Class::fixed(bits);
        let peek = program.external(&peek, &[word], Returns::Values(&[narrow]));
        let peek_word = program.external("peek32!", &[word], Returns::Values(&[word]));
        let register = program.global(&0x4433_2211_u32.to_le_bytes());
        program.define(main, |b, _| {
            let at = b.address_of(register);
            let at = b.convert(Class::Word, at);
            let value = b.constant(Class::Word, 0xAABB_CCDD);
            b.call(poke, &[at, value]);
            let narrow = b.call_one(peek, &[at]);
            let narrow = b.convert(Class::Word, narrow);
            let whole = b.call_one(peek_word, &[at]);
            let both = b.binary(Binary::Xor, whole, narrow);
            b.ret(&[both]);
        });
        let narrow = 0xAABB_CCDD & (u32::MAX >> (32 - bits));
        cases.push((format!("{bits} bits"), program, after ^ narrow));
    }
    assert_statuses(cases);
}

#[test]
fn stops_when_the_stack_runs_out() {
    let (mut program, main) = Program::new("main");
    let deeper = program.declare("deeper", &[Class::Word], &[Class::Word]);
    program.define(deeper, |b, args| {
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, args[0], one);
        let below = b.call_one(deeper, &[next]);
        let sum = b.binary(Binary::Add, below, args[0]);
        b.ret(&[sum]);
    });
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let result = b.call_one(deeper, &[zero]);
        b.ret(&[result]);
    });
    let said = run(&[program]).remove(0);
    assert!(
        said.starts_with("fault at ") && said.ends_with("; status 3"),
        "{said}"
    );
}

#[test]
fn rejects_calls_deeper_than_memory() {
    let (mut program, main) = Program::new("main");
    program.global(&vec![0; 32 * 1024 - 16]);
    let callee = program.declare("callee", &[Class::Word; 12], &[Class::Word]);
    program.define(callee, |b, args| b.ret(&args[11..]));
    program.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let result = b.call_one(callee, &[one; 12]);
        b.ret(&[result]);
    });
    let accepted = Accepted::by(&Armv6mMkr1010, program).expect("only its stack is too deep");
    let error = accepted.emit(SymbolTable::Omitted).expect_err("no room");
    assert!(error.contains("bytes of stack"), "{error}");
}

/// A generator of our own keeps each seed's program the same everywhere.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, limit: usize) -> usize {
        let limit = u64::try_from(limit).expect("a small limit");
        usize::try_from(self.next() % limit).expect("below a small limit")
    }

    fn one_of<T: Copy>(&mut self, values: &[T]) -> T {
        values[self.below(values.len())]
    }

    fn word(&mut self) -> u64 {
        let word = self.next() & 0xFFFF_FFFF;
        self.one_of(&[word, word & 0xFF, word | 0x8000_0000, word & 7, 0xFFFF_FFFF])
    }
}

/// Word arithmetic wraps, so the operations take any words there are.
const WORD_OPS: [Binary; 6] = [
    Binary::Monus,
    Binary::Div,
    Binary::Mod,
    Binary::And,
    Binary::Or,
    Binary::Xor,
];

fn random_step(b: &mut Builder, random: &mut Random, live: &[ValueId]) -> ValueId {
    let (left, right) = (random.one_of(live), random.one_of(live));
    match random.below(7) {
        0 => b.compare(
            random.one_of(&[Relation::Equal, Relation::Less]),
            left,
            right,
        ),
        1 => {
            let number = b.constant(Class::Word, random.word());
            b.binary(random.one_of(&WORD_OPS), left, number)
        }
        2 => {
            let byte = b.convert(Class::fixed(8), left);
            b.convert(Class::Word, byte)
        }
        3 => {
            let most = b.constant(Class::Word, 31);
            let by = b.binary(Binary::And, right, most);
            b.binary(Binary::ShiftDown, left, by)
        }
        4 => {
            let most = b.constant(Class::Word, 15);
            let by = b.binary(Binary::And, right, most);
            let byte = b.convert(Class::fixed(8), left);
            let byte = b.convert(Class::Word, byte);
            b.binary(Binary::ShiftUp, byte, by)
        }
        _ => b.binary(random.one_of(&WORD_OPS), left, right),
    }
}

/// A mixture of `args` through many live values and a loop.
fn mix_randomly(b: &mut Builder, random: &mut Random, args: &[ValueId]) {
    let mut live = args.to_vec();
    for _ in 0..4 + random.below(20) {
        live.push(random_step(b, random, &live));
    }
    let turns = b.constant(Class::Word, 3);
    let first = random.one_of(&live);
    let looped = b.loop_(&[turns, first], &[Class::Word], |b, state| {
        let mut inner = live.clone();
        inner.push(state[1]);
        let next = random_step(b, random, &inner);
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, state[0], zero);
        b.exit_if(done, |b| b.break_(&[next]));
        let one = b.constant(Class::Word, 1);
        let left = b.binary(Binary::Sub, state[0], one);
        b.continue_(&[left, next]);
    });
    live.extend(looped);
    let total = combine(b, &live);
    b.ret(&[total, random.one_of(&live)]);
}

fn combine(b: &mut Builder, values: &[ValueId]) -> ValueId {
    values[1..].iter().fold(values[0], |total, &value| {
        let one = b.constant(Class::Word, 1);
        let total = b.binary(Binary::Monus, total, one);
        b.binary(Binary::Xor, total, value)
    })
}

/// Values stay live across a second call, and some go through memory at
/// narrower widths.
fn random_program(seed: u64) -> Program {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let (mut program, main) = Program::new("main");
    let kept = program.global(&[0; 16]);
    let params = 1 + random.below(7);
    let mix = program.declare("mix", &vec![Class::Word; params], &[Class::Word; 2]);
    program.define(mix, |b, args| mix_randomly(b, &mut random, args));
    program.define(main, |b, _| {
        let args: Vec<ValueId> = (0..params)
            .map(|_| b.constant(Class::Word, random.word()))
            .collect();
        let first = b.call(mix, &args);
        let mut live = first.clone();
        for _ in 0..8 {
            live.push(random_step(b, &mut random, &live));
        }
        let at = b.address_of(kept);
        b.store(Width::Bits16, at, Offset::Bytes(6), first[0]);
        b.store(Width::Byte, at, Offset::Bytes(3), first[1]);
        let again: Vec<ValueId> = (0..params).map(|at| first[at % 2]).collect();
        live.extend(b.call(mix, &again));
        live.push(b.load(Width::Word, at, Offset::Words(1)));
        live.push(b.load(Width::Word, at, Offset::Words(0)));
        let total = combine(b, &live);
        b.ret(&[total]);
    });
    program
}

#[test]
fn agrees_with_the_reference_interpreter() {
    let config = Config {
        word_bits: 32,
        ..Config::default()
    };
    let cases = (1..=400)
        .map(|seed| {
            let program = random_program(seed);
            let evaluation = evaluate(&program, program.entry(), &[], config, &mut RejectHost)
                .unwrap_or_else(|error| panic!("seed {seed}: {error}"));
            let returned = evaluation.returned().expect("a status");
            let status = u32::try_from(&returned[0]).expect("a word");
            (format!("seed {seed}"), program, status)
        })
        .collect();
    assert_statuses(cases);
}
