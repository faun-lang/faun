//! Assertions shared by representation and ownership tests.
use num_bigint::BigUint;

use super::evaluate::{self, Evaluation};
use super::{
    FunctionId, Origin, Program,
    natural::{Config, Heap},
};

/// What `function` answers, called with nothing on a host that answers
/// nothing.
pub(super) fn returned(p: &Program, function: FunctionId) -> Vec<BigUint> {
    evaluate::evaluate(
        p,
        function,
        &[],
        evaluate::Config::default(),
        &mut evaluate::RejectHost,
    )
    .expect("reference execution")
    .returned()
    .expect("a returning program")
    .to_vec()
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
