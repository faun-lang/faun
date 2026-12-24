//! Assertions shared by representation and ownership tests.
use num_bigint::BigUint;

use super::evaluate::{self, Evaluation, RejectHost};
use super::{
    Exit, FunctionId, Op, Origin, Program, RegionId, Termination, ValueId,
    natural::{Config, Heap, ReferenceCounts, WordAccess},
};

/// What `function` answers, called with nothing on a host that answers
/// nothing.
pub(super) fn returned(p: &Program, function: FunctionId) -> Vec<BigUint> {
    evaluate::evaluate(
        p,
        function,
        &[],
        evaluate::Config::default(),
        &mut RejectHost,
    )
    .expect("reference execution")
    .returned()
    .expect("a returning program")
    .to_vec()
}

/// A machine of `word_bits` whose heap, in its globals, can be read after a
/// run.
pub(super) fn config(word_bits: u16) -> Config {
    Config {
        word_bits,
        heap: Heap::Globals { bytes: 1 << 20 },
        inline_small: true,
        reference_counts: ReferenceCounts::Inline,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: WordAccess::Anywhere,
        blocks: super::block::Native::Nothing,
    }
}

pub(super) fn fuel(word_bits: u16) -> evaluate::Config {
    evaluate::Config {
        fuel: 1_000_000_000,
        word_bits,
        ..evaluate::Config::default()
    }
}

/// What `source` returns, which it must return legalized for a 64-bit and
/// a 32-bit word too, with no heap block left claimed. `each` is shown
/// each legalized program.
pub(super) fn settled(source: &Program, mut each: impl FnMut(&Program)) -> Vec<BigUint> {
    super::validate(source).unwrap();
    let evaluation = evaluate::evaluate(source, source.entry(), &[], fuel(64), &mut RejectHost);
    let expected = evaluation.unwrap().returned().unwrap().to_vec();
    for bits in [64, 32] {
        let legalized = super::legalize(source, config(bits)).unwrap();
        let evaluation = evaluate::evaluate(
            &legalized,
            legalized.entry(),
            &[],
            fuel(bits),
            &mut RejectHost,
        )
        .unwrap();
        assert_eq!(evaluation.returned().unwrap(), expected, "at {bits} bits");
        if legalized.runtime_cells {
            no_live_objects(&legalized, &evaluation, config(bits));
        }
        each(&legalized);
    }
    expected
}

pub(super) fn word(bytes: &[u8]) -> usize {
    let mut value = [0; 8];
    value[..bytes.len()].copy_from_slice(bytes);
    usize::try_from(u64::from_le_bytes(value)).expect("test size")
}

pub(super) fn no_live_objects(p: &Program, result: &Evaluation, config: Config) {
    assert_eq!(
        live_objects(p, result, config),
        0,
        "a mortal claim remains after return"
    );
}

/// How many blocks of the private heap still hold a claim after `result`
/// returned.
pub(super) fn live_objects(p: &Program, result: &Evaluation, config: Config) -> usize {
    assert!(
        result.returned().is_some(),
        "unexpected runtime exhaustion: {result:?}"
    );
    let Heap::Globals { .. } = config.heap else {
        panic!("only a heap in the globals can be read");
    };
    super::natural::live_objects(p, result).expect("a heap whose blocks can be walked")
}

pub(super) struct HeapBlock {
    pub(super) size: usize,
    pub(super) references: usize,
}

/// The blocks of a heap in `globals`, as far as it is in use.
pub(super) fn heap_blocks(p: &Program, globals: &[u8], config: Config) -> Vec<HeapBlock> {
    let Heap::Globals { bytes } = config.heap else {
        panic!("only a heap in the globals can be read");
    };
    let width = usize::from(config.word_bits / 8);
    let spans: Vec<(usize, usize)> = p
        .spans
        .iter()
        .filter(|span| span.origin == Origin::Globals)
        .map(|span| {
            let size = |at| usize::try_from(at).expect("a test's size");
            (size(span.start), size(span.len))
        })
        .collect();
    // The allocator's two words of state follow its heap.
    let &[(start, _), (state, _)] = spans
        .windows(2)
        .find(|pair| pair[0].1 == bytes && pair[1].1 == 2 * width)
        .expect("runtime private heap")
    else {
        unreachable!("a window of two")
    };
    let used = word(&globals[state + width..state + 2 * width]);
    let (mut at, end) = (start, start + used);
    let mut blocks = Vec::new();
    while at < end {
        let size = word(&globals[at..at + width]);
        assert!(
            size >= 4 * width && size.is_multiple_of(width),
            "bad block at {at}"
        );
        assert!(size <= end - at, "block escapes heap");
        blocks.push(HeapBlock {
            size,
            references: word(&globals[at + width..at + 2 * width]),
        });
        at += size;
    }
    blocks
}

pub(super) use crate::programs::{BUFFERS, CELLS, program, program_with_params};

/// How many loops that go round `pass` and the sweep after it leave of `p`, where
/// every loop is marked `termination` and nothing reads what `main` returned.
pub(super) fn left_unread(
    mut p: Program,
    termination: Termination,
    pass: impl FnOnce(Program) -> Program,
) -> usize {
    for body in loops(&p) {
        p.regions[body].termination = termination;
    }
    let main = p.function(p.entry()).body().expect("a program");
    let number = first_number(&p, main);
    let mut end = p.region(main).terminator.expect("main returns");
    assert_eq!(end.exit, Exit::Return);
    end.values = p.store_operands(&[number]);
    p.regions[main].terminator = Some(end);
    super::validate(&p).unwrap();
    let swept = super::prune::prune(pass(p));
    super::validate(&swept).unwrap();
    let mut left = loops(&swept);
    left.retain(|&body| !swept.exits(body, Exit::Continue).is_empty());
    left.len()
}

fn first_number(p: &Program, region: RegionId) -> ValueId {
    let mut numbers = p
        .walk(region)
        .filter(|(op, _)| matches!(op, Op::Constant { .. }))
        .map(|(_, results)| results[0]);
    numbers.next().expect("main counts from a number")
}

fn loops(p: &Program) -> Vec<RegionId> {
    let main = p.function(p.entry()).body().expect("a program");
    let bodies = p.every(main).filter_map(|op| match *op {
        Op::Loop { body, .. } => Some(body),
        _ => None,
    });
    bodies.collect()
}
