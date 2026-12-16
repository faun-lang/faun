use super::*;
use crate::ir::{
    Layout,
    evaluate::{Config, Evaluation, RejectHost, evaluate},
    validate,
};

#[derive(Clone, Copy, Debug)]
enum Input {
    Adjacent,
    Wrapped,
    TooWide,
}

fn copy(input: Input, count: u64, dest: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let bytes: [u8; 128] = std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_mul(197));
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let from = b.constant(W, 17);
        let to = b.constant(W, dest);
        let read = b.binary(Binary::Add, base, from);
        let write = b.binary(Binary::Add, base, to);
        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let limit = b.constant(W, count);
        b.loop_(&[zero], &[], |b, args| {
            let at = args[0];
            let next = b.binary(Binary::Add, at, one);
            let value = average(b, read, at, input);
            let pointer = b.binary(Binary::Add, write, at);
            let pointer = b.convert(Class::Address, pointer);
            b.store(Width::Byte, pointer, Offset::Bytes(0), value);
            let done = b.compare(Relation::Equal, next, limit);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
        });
        b.ret(&[zero]);
    });
    p
}

fn average(b: &mut Builder, read: ValueId, at: ValueId, input: Input) -> ValueId {
    let index = if matches!(input, Input::Wrapped) {
        b.convert(Class::fixed(3), at)
    } else {
        at
    };
    let address = b.binary(Binary::Add, read, index);
    let one = b.constant(W, 1);
    let second = b.binary(Binary::Add, address, one);
    let [a, c] = [address, second].map(|word| {
        let ptr = b.convert(Class::Address, word);
        b.load(Width::Byte, ptr, Offset::Bytes(0))
    });
    let sum = b.binary(Binary::Add, a, c);
    let shift = if matches!(input, Input::TooWide) {
        8
    } else {
        1
    };
    let twice = b.shift(W, Direction::Up, sum, shift);
    b.shift(W, Direction::Down, twice, shift + 1)
}

fn run(p: &Program) -> Evaluation {
    validate(p).unwrap();
    evaluate(p, p.entry(), &[], Config::default(), &mut RejectHost).unwrap()
}

#[test]
fn respects_overlaps_and_tail_lengths() {
    for batch in [Batch::Eight, Batch::Sixteen] {
        for count in 1..=35 {
            for dest in [0, 16, 17, 18, 19, 24, 25, 26, 32, 33, 34, 68] {
                let p = copy(Input::Adjacent, count, dest);
                let original = run(&p);
                let held = run(&widen(p, batch));
                assert_eq!(original.globals, held.globals, "{count} {dest}");
                let safe = !(18..=17 + batch.bytes()).contains(&dest);
                assert_eq!(
                    held.counts.stores < count,
                    count > batch.bytes() && safe,
                    "{count} {dest}"
                );
            }
        }
    }
}
#[test]
fn falls_back_for_wrapping_indices_and_carries_between_lanes() {
    for kind in [Input::Wrapped, Input::TooWide] {
        let p = copy(kind, 25, 68);
        let original = run(&p);
        let held = run(&widen(p, Batch::Eight));
        assert_eq!(original.globals, held.globals);
        assert_eq!(original.counts.stores, held.counts.stores);
    }
}
