use num_bigint::BigUint;

use super::*;
use crate::ir::natural::{self, Config, Heap, Helper, ReferenceCounts, WordAccess};
use crate::ir::{block, test_support};

#[test]
fn takes_a_swept_cell_from_its_size() {
    let (mut program, main) = test_support::program("main");
    let (runs, sweep) = runs_runtime(&mut program);
    program.define(main, |b, _| {
        let first = runs.allocate(b, 16);
        let second = runs.allocate(b, 16);
        let other = runs.allocate(b, 24);
        let payload = number(b, 41);
        b.store(Width::Word, other, Offset::Words(2), payload);
        runs.free(b, first, 16);
        b.call(sweep, &[]);
        let reused = runs.allocate(b, 16);
        let same = b.compare(Relation::Equal, reused, first);
        let separate = b.compare(Relation::Less, first, second);
        let sound = b.binary(Binary::And, same, separate);
        let count = b.load(Width::Word, reused, Offset::Words(1));
        let payload = b.load(Width::Word, other, Offset::Words(2));
        let total = b.binary(Binary::Add, count, payload);
        let result = b.binary_at(W, Binary::Mul, total, sound);
        b.ret(&[result]);
    });
    assert_eq!(
        test_support::returned(&program, main),
        [BigUint::from(42u8)]
    );
}

fn runs_runtime(program: &mut Program) -> (Runs, FunctionId) {
    let sweep = program.declare("cell.sweep", &[], &[W]);
    let library =
        natural::append(program, HEAP, [Helper::Allocate].into(), None, Some(sweep)).unwrap();
    let heap = RunsHeap {
        allocate: library.require(Helper::Allocate),
        sweep,
        run: RunsHeap::run_count(u64::MAX),
        most_run: 65536,
    };
    (Runs::append(program, vec![16, 24], 64, heap), sweep)
}

const HEAP: Config = Config {
    word_bits: 64,
    heap: Heap::Globals { bytes: 4096 },
    inline_small: true,
    reference_counts: ReferenceCounts::Inline,
    join_routines: false,
    digit_runs: false,
    size_classes: true,
    word_access: WordAccess::Anywhere,
    blocks: block::Native::Nothing,
};
