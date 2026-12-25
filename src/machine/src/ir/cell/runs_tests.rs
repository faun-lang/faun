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
        free: library.free,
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
    blocks: block::Native::NOTHING,
};

#[test]
fn packing_keeps_slots_only_the_sweep_visits() {
    let (mut p, main) = test_support::program("main");
    let (runs, sweep) = runs_runtime(&mut p);
    let (slots, count, stride) = runs.table();
    p.kept_heap = p
        .kept_heap
        .map(|heap| heap.with_runs(natural::KeptRuns::new(slots, count, stride)));
    let following = p.global(&[0; 40]);
    p.define(main, |b, _| {
        let addr = b.address_of(following);
        let one = b.constant(W, 1);
        b.store(Width::Word, addr, Offset::Words(0), one);
        b.call(sweep, &[]);
        let result = b.load(Width::Word, addr, Offset::Words(0));
        b.ret(&[result]);
    });
    let packed = crate::ir::prune(p);
    assert_eq!(packed.datum(runs.slots[1].data).len, 40);
    assert_eq!(test_support::returned(&packed, main), [BigUint::from(1u8)]);
}

#[test]
fn packing_leaves_no_padding_between_slots() {
    for before in [8, 16] {
        let (mut p, main) = test_support::program("main");
        let unread = p.global(&vec![1; before]);
        let (runs, sweep) = runs_runtime(&mut p);
        let (slots, count, stride) = runs.table();
        p.kept_heap = p
            .kept_heap
            .map(|heap| heap.with_runs(natural::KeptRuns::new(slots, count, stride)));
        p.define(main, |b, _| {
            let given = b.call_one(sweep, &[]);
            b.ret(&[given]);
        });
        let packed = crate::ir::prune(p);
        assert_eq!(packed.datum(unread).len, 0);
        let [first, second] = [0, 1].map(|at| packed.datum(runs.slots[at].data).start);
        assert_eq!(u64::from(second - first), stride, "after {before} bytes");
    }
}
