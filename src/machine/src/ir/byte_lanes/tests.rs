use super::*;
use crate::ir::{
    Layout, Termination,
    evaluate::{Config, Evaluation, RejectHost, evaluate},
    test_support::left_unread,
    validate,
};

#[derive(Clone, Copy, Debug)]
enum Input {
    Adjacent,
    Wrapped,
    TooWide,
}

fn copy(input: Input, count: u64, dest: u64, test: Relation) -> Program {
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
            let tested = b.compare(test, next, limit);
            if test == Relation::Less {
                b.if_(tested, &[], |b| b.continue_(&[next]), |b| b.break_(&[]));
            } else {
                b.if_(tested, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
            }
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
    let config = Config {
        fuel: 10_000_000,
        ..Config::default()
    };
    evaluate(p, p.entry(), &[], config, &mut RejectHost).unwrap()
}

#[test]
fn respects_overlaps_and_tail_lengths() {
    for batch in [Batch::Eight, Batch::Sixteen] {
        for count in 1..=35 {
            for dest in [0, 16, 17, 18, 19, 24, 25, 26, 32, 33, 34, 68] {
                let p = copy(Input::Adjacent, count, dest, Relation::Equal);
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
fn batches_loops_that_go_round_while_below_the_end() {
    for batch in [Batch::Eight, Batch::Sixteen] {
        for count in 0..=35 {
            let p = copy(Input::Adjacent, count, 68, Relation::Less);
            let original = run(&p);
            let held = run(&widen(p, batch));
            assert_eq!(original.globals, held.globals, "{count}");
            assert_eq!(
                held.counts.stores < original.counts.stores,
                count > batch.bytes(),
                "{count}"
            );
        }
    }
}

#[test]
fn falls_back_for_wrapping_indices_and_carries_between_lanes() {
    for kind in [Input::Wrapped, Input::TooWide] {
        let p = copy(kind, 25, 68, Relation::Equal);
        let original = run(&p);
        let held = run(&widen(p, Batch::Eight));
        assert_eq!(original.globals, held.globals);
        assert_eq!(original.counts.stores, held.counts.stores);
    }
}

/// What a map makes of a byte and a number the program does not know.
type Each = fn(&mut Builder, ValueId, ValueId) -> ValueId;

/// Every byte, and what `each` makes of it with 100.
fn map(each: Each) -> Program {
    const COUNT: u64 = 259;
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let mut bytes = [0; 640];
    for (at, byte) in bytes[..260].iter_mut().enumerate() {
        *byte = u8::try_from(at % 256).unwrap();
    }
    bytes[639] = 100;
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let past = b.constant(W, 300);
        let output = b.binary(Binary::Add, base, past);
        let known = b.load_as(Width::Byte, address, Offset::Bytes(639), Class::fixed(8));
        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let end = b.constant(W, COUNT);
        b.loop_(&[zero], &[], |b, args| {
            let next = b.binary(Binary::Add, args[0], one);
            let read = b.binary(Binary::Add, base, args[0]);
            let read = b.convert(Class::Address, read);
            let byte = b.load(Width::Byte, read, Offset::Bytes(0));
            let value = each(b, byte, known);
            let value = b.convert(Class::fixed(8), value);
            let write = b.binary(Binary::Add, output, args[0]);
            let write = b.convert(Class::Address, write);
            b.store(Width::Byte, write, Offset::Bytes(0), value);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
        });
        b.ret(&[zero]);
    });
    p
}

/// `op` of a byte and `by`, held exactly.
fn with(b: &mut Builder, op: Binary, byte: ValueId, by: u64) -> ValueId {
    let by = b.constant(W, by);
    b.binary_at(W, op, byte, by)
}

/// `then` where `left` is related to `right`, and otherwise `other`.
fn choose(
    b: &mut Builder,
    relation: Relation,
    [left, right]: [ValueId; 2],
    [then, other]: [ValueId; 2],
) -> ValueId {
    let test = b.compare(relation, left, right);
    let test = b.convert(Class::fixed(1), test);
    b.select_at(W, test, then, other)
}

const MAPS: [(&str, Each); 11] = [
    ("add", |b, byte, _| with(b, Binary::Add, byte, 200)),
    ("and", |b, byte, _| with(b, Binary::And, byte, 0x5a)),
    ("or", |b, byte, _| with(b, Binary::Or, byte, 0x5a)),
    ("xor", |b, byte, _| with(b, Binary::Xor, byte, 0x15a)),
    ("scale", |b, byte, _| {
        let scaled = with(b, Binary::Mul, byte, 77);
        b.shift(W, Direction::Down, scaled, 8)
    }),
    ("invert", |b, byte, _| {
        let most = b.constant(W, 255);
        b.binary_at(W, Binary::Sub, most, byte)
    }),
    ("unknown", |b, byte, known| {
        let sum = b.binary_at(W, Binary::Add, known, byte);
        b.binary_at(W, Binary::Xor, sum, known)
    }),
    ("below", |b, byte, known| {
        let ends = [b.constant(W, 7), b.constant(W, 250)];
        choose(b, Relation::Less, [byte, known], ends)
    }),
    ("above", |b, byte, known| {
        let zero = b.constant(W, 0);
        choose(b, Relation::Less, [known, byte], [byte, zero])
    }),
    ("equal", |b, byte, known| {
        let one = b.constant(W, 1);
        choose(b, Relation::Equal, [byte, known], [one, byte])
    }),
    ("capped", |b, byte, _| {
        let sum = with(b, Binary::Add, byte, 90);
        let most = b.constant(W, 255);
        choose(b, Relation::Less, [sum, most], [sum, most])
    }),
];

#[test]
fn a_map_of_operations_on_lanes_batches_every_byte() {
    for (name, each) in MAPS {
        let p = map(each);
        let original = run(&p);
        for batch in [Batch::Eight, Batch::Sixteen] {
            let wide = run(&widen(p.clone(), batch));
            assert_eq!(wide.globals, original.globals, "{name}");
            assert!(wide.counts.stores < 50, "{name}");
        }
    }
}

/// Each would carry or borrow between lanes, or needs a product of two.
#[test]
fn a_map_that_leaves_its_lane_is_not_batched() {
    let maps: [Each; 4] = [
        |b, byte, _| with(b, Binary::Mul, byte, 258),
        |b, byte, _| b.binary_at(W, Binary::Mul, byte, byte),
        |b, byte, known| b.binary_at(W, Binary::Sub, known, byte),
        |b, byte, _| {
            let high = b.shift(W, Direction::Up, byte, 8);
            let limit = b.constant(W, 1000);
            choose(b, Relation::Less, [high, limit], [byte, limit])
        },
    ];
    for each in maps {
        assert!(widen(map(each), Batch::Sixteen).byte_chunks().is_empty());
    }
}

fn sum(count: u64, bits: u16) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let mask = (1_u16 << bits) - 1;
    let data = p.global(&mask.to_le_bytes().repeat(600));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let start = b.constant(W, 1);
        let end = b.constant(W, count + 1);
        let seed = b.constant(W, u64::MAX - 5);
        let result = b.loop_(&[start, seed], &[W], |b, args| {
            let step = b.shift(W, Direction::Up, args[0], 1);
            let base = b.convert(W, address);
            let pos = b.binary(Binary::Add, base, step);
            let ptr = b.convert(Class::Address, pos);
            let x = b.load_as(Width::Bits16, ptr, Offset::Bytes(2), Class::fixed(bits));
            let total = b.binary(Binary::Add, args[1], x);
            let one = b.constant(W, 1);
            let next = b.binary(Binary::Add, args[0], one);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[total]),
                |b| b.continue_(&[next, total]),
            );
        });
        b.ret(&result);
    });
    p
}

#[test]
fn packed_sums_keep_carries_out_of_neighbouring_lanes() {
    for bits in [9, 10, 11, 12, 13] {
        let group = 4 << (15 - bits);
        for count in [1, group - 1, group, group + 1, 2 * group + 3] {
            let p = sum(count, bits);
            let original = run(&p);
            let wide = widen(p, Batch::Eight);
            let packed = run(&wide);
            assert_eq!(packed.returned(), original.returned(), "{bits} {count}");
            let words = wide.ops.iter().any(|op| {
                matches!(
                    op,
                    Op::Load {
                        width: Width::Word,
                        ..
                    }
                )
            });
            assert_eq!(words, bits <= 12);
        }
    }
}

fn count_flags(count: u64, step: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&[1; 600]);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let start = b.constant(W, 1);
        let end = b.constant(W, count + 1);
        let seed = b.constant(W, u64::MAX - 5);
        let result = b.loop_(&[start, seed], &[W], |b, args| {
            let base = b.convert(W, address);
            let pos = b.binary(Binary::Add, base, args[0]);
            let ptr = b.convert(Class::Address, pos);
            let flag = b.load_as(Width::Byte, ptr, Offset::Bytes(2), Class::fixed(1));
            let one = b.constant(W, 1);
            let mut total = args[1];
            for _ in 0..step {
                total = b.binary(Binary::Add, total, flag);
            }
            let next = b.binary(Binary::Add, args[0], one);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[total]),
                |b| b.continue_(&[next, total]),
            );
        });
        b.ret(&result);
    });
    p
}

#[test]
fn counts_flags_without_carries_at_batch_boundaries() {
    for count in [1, 127, 128, 129, 255, 256, 257, 513] {
        for step in [1, 2] {
            let p = count_flags(count, step);
            let expected = run(&p);
            let wide = widen(p, Batch::Eight);
            assert_eq!(run(&wide).returned(), expected.returned());
            assert_eq!(
                wide.ops.iter().any(|op| matches!(
                    op,
                    Op::Load {
                        width: Width::Word,
                        ..
                    }
                )),
                step == 1
            );
        }
    }
}

fn patterns(format: Format) -> [u8; 256] {
    let mut bytes = std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_mul(197));
    let width = usize::from(format.bits() / 8);
    let sign = 1_u64 << (format.bits() - 1);
    let infinity = match format {
        Format::Binary32 => u64::from(f32::INFINITY.to_bits()),
        Format::Binary64 => f64::INFINITY.to_bits(),
    };
    for (slot, value) in bytes.chunks_exact_mut(width).zip([
        0,
        sign,
        1,
        infinity,
        infinity | sign,
        infinity | 1,
        sign | 1,
    ]) {
        slot.copy_from_slice(&value.to_le_bytes()[..width]);
    }
    bytes
}

fn float_map(
    format: Format,
    count: u64,
    destination: u64,
    operation: barb::float::Operation,
) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&patterns(format));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let start = b.constant(W, 0);
        let end = b.constant(W, count);
        let one = b.constant(W, 1);
        let offset = b.constant(W, destination);
        let dst = b.binary(Binary::Add, base, offset);
        let (width, scale, constant) = match format {
            Format::Binary32 => (Width::Bits32, 2, u64::from(0.2f32.to_bits())),
            Format::Binary64 => (Width::Word, 3, 0.2f64.to_bits()),
        };
        let class = Class::fixed(format.bits());
        let factor = b.constant(class, constant);
        b.loop_(&[start], &[], |b, args| {
            let next = b.binary(Binary::Add, args[0], one);
            let bytes = b.shift(W, Direction::Up, args[0], scale);
            let read = b.binary(Binary::Add, base, bytes);
            let read = b.convert(Class::Address, read);
            let value = b.load_as(width, read, Offset::Bytes(0), class);
            let result = b.float(Float { format, operation }, &[factor, value]);
            let write = b.binary(Binary::Add, dst, bytes);
            let write = b.convert(Class::Address, write);
            b.store(width, write, Offset::Bytes(0), result);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
        });
        b.ret(&[start]);
    });
    p
}

#[test]
fn floating_maps_preserve_partial_overlaps_in_place_updates_and_tails() {
    use barb::float::Operation::{Add, Div, Mul, Sub};
    for format in [Format::Binary32, Format::Binary64] {
        for operation in [Add, Sub, Mul, Div] {
            for count in 1..=17 {
                for dest in [0, 1, 4, 8, 16, 24, 31, 32, 96] {
                    let p = float_map(format, count, dest, operation);
                    let original = run(&p);
                    let wide = widen(p, Batch::Sixteen);
                    assert_eq!(wide.byte_chunks().len(), 1);
                    assert_eq!(
                        original.globals,
                        run(&wide).globals,
                        "{format:?} {operation:?} {count} {dest}"
                    );
                }
            }
        }
    }
}

/// The index `ahead` past `at`, or `limit` where that is less.
fn clamped(b: &mut Builder, at: ValueId, ahead: u64, limit: u64) -> ValueId {
    let ahead = b.constant(W, ahead);
    let limit = b.constant(W, limit);
    let index = b.binary(Binary::Add, at, ahead);
    let past = b.compare(Relation::Less, limit, index);
    b.if_(past, &[W], |b| b.yield_(&[limit]), |b| b.yield_(&[index]))[0]
}

/// The sum of each number and the one `ahead` of it, or the one at `limit`.
fn clamped_map(count: u64, ahead: u64, limit: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&patterns(Format::Binary64));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let [zero, one, end, offset] = [0, 1, count, 128].map(|value| b.constant(W, value));
        let dst = b.binary(Binary::Add, base, offset);
        b.loop_(&[zero], &[], |b, args| {
            let at = args[0];
            let next = b.binary(Binary::Add, at, one);
            let index = clamped(b, at, ahead, limit);
            let [near, far, write] = [(base, at), (base, index), (dst, at)].map(|(base, at)| {
                let bytes = b.shift(W, Direction::Up, at, 3);
                let address = b.binary(Binary::Add, base, bytes);
                b.convert(Class::Address, address)
            });
            let values = [near, far]
                .map(|at| b.load_as(Width::Word, at, Offset::Bytes(0), Class::fixed(64)));
            let sum = b.float(folds::add(Format::Binary64), &values);
            b.store(Width::Word, write, Offset::Bytes(0), sum);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
        });
        b.ret(&[zero]);
    });
    p
}

#[test]
fn floating_maps_stop_batching_where_an_index_is_clamped() {
    for count in 1..=16 {
        for ahead in 0..=5 {
            for limit in 0..16 {
                let p = clamped_map(count, ahead, limit);
                let original = run(&p);
                let wide = widen(p, Batch::Sixteen);
                assert_eq!(wide.byte_chunks().len(), 1);
                let case = format!("{count} {ahead} {limit}");
                assert_eq!(original.globals, run(&wide).globals, "{case}");
            }
        }
    }
}

#[test]
fn floating_maps_require_wide_vectors_and_separate_rounding_steps() {
    use barb::float::Operation::{Mul, ProductError};
    for (batch, op) in [(Batch::Eight, Mul), (Batch::Sixteen, ProductError)] {
        let p = float_map(Format::Binary64, 11, 0, op);
        assert!(widen(p, batch).byte_chunks().is_empty());
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "keep the complete test loop in scalar execution order"
)]
fn rows(width: u64, count: u64, dest: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let bytes: [u8; 256] = std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_mul(197));
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let start = b.constant(W, dest);
        let width = b.constant(W, width);
        let end = b.constant(W, count);
        let zero = b.constant(W, 0);
        let small = Class::fixed(32);
        let start_index = b.constant(small, 0);
        let end = b.convert(small, end);
        let read = b.constant(W, 1);
        let read = b.binary(Binary::Add, base, read);
        b.loop_(&[start_index, zero, zero], &[], |b, args| {
            let (i, x, y) = (args[0], args[1], args[2]);
            let done = b.compare(Relation::Equal, i, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[]),
                |b| {
                    let written = |b: &mut Builder| {
                        let at = b.convert(W, i);
                        let pos = b.binary(Binary::Add, start, at);
                        let pointer = b.binary(Binary::Add, base, pos);
                        b.convert(Class::Address, pointer)
                    };
                    let ptr = written(b);
                    let old = b.load(Width::Byte, ptr, Offset::Bytes(0));
                    let inc = b.constant(small, 1);
                    let next = b.binary_at(small, Binary::Add, i, inc);
                    let one = b.constant(W, 1);
                    let col = b.binary(Binary::Add, x, one);
                    let inside = b.compare(Relation::Less, col, width);
                    let value = b.if_(
                        inside,
                        &[W],
                        |b| {
                            let pixel = average(b, read, i, Input::Adjacent);
                            b.yield_(&[pixel]);
                        },
                        |b| b.yield_(&[old]),
                    )[0];
                    let ptr = written(b);
                    b.store(Width::Byte, ptr, Offset::Bytes(0), value);
                    let last = b.compare(Relation::Equal, col, width);
                    let coords = b.if_(
                        last,
                        &[W, W],
                        |b| {
                            let down = b.binary(Binary::Add, y, one);
                            b.yield_(&[zero, down]);
                        },
                        |b| b.yield_(&[col, y]),
                    );
                    b.continue_(&[next, coords[0], coords[1]]);
                },
            );
        });
        b.ret(&[zero]);
    });
    p
}

#[test]
fn batches_only_inside_a_row_and_without_forward_dependencies() {
    for batch in [Batch::Eight, Batch::Sixteen] {
        for width in [1, 8, 9, 16, 17, 33] {
            for dest in [3, 128] {
                let p = rows(width, 71, dest);
                let original = run(&p);
                let wide = widen(p, batch);
                assert_eq!(wide.byte_chunks().len(), 1);
                let held = run(&wide);
                assert_eq!(held.globals, original.globals);
                assert_eq!(
                    held.counts.stores < 71,
                    width > batch.bytes() && dest == 128
                );
            }
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "keep the complete test loop in scalar execution order"
)]
fn checked_copy(limit: u64, varying_limit: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&[37; 160]);
    p.define(main, |b, _| {
        let src = b.address_of(data);
        let base = b.convert(W, src);
        let offset = b.constant(W, 80);
        let dest = b.binary(Binary::Add, base, offset);
        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let start = b.constant(W, 5);
        let end = b.constant(W, 72);
        let limit = b.constant(W, limit);
        let width = b.constant(W, 100);
        b.loop_(&[zero, zero], &[], |b, args| {
            let (i, x) = (args[0], args[1]);
            let done = b.compare(Relation::Equal, i, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[]),
                |b| {
                    let next = b.binary(Binary::Add, i, one);
                    let before = b.compare(Relation::Less, x, start);
                    let value = b.if_(
                        before,
                        &[W],
                        |b| b.yield_(&[zero]),
                        |b| {
                            let at = b.binary(Binary::Sub, i, start);
                            let bound = if varying_limit { i } else { limit };
                            let valid = b.compare(Relation::Less, at, bound);
                            let sample = b.if_(
                                valid,
                                &[W],
                                |b| {
                                    let ptr = b.binary(Binary::Add, base, at);
                                    let ptr = b.convert(Class::Address, ptr);
                                    let byte = b.load(Width::Byte, ptr, Offset::Bytes(0));
                                    b.yield_(&[byte]);
                                },
                                |b| b.yield_(&[one]),
                            )[0];
                            let half = b.shift(W, Direction::Down, sample, 1);
                            b.yield_(&[half]);
                        },
                    )[0];
                    let ptr = b.binary(Binary::Add, dest, i);
                    let ptr = b.convert(Class::Address, ptr);
                    b.store(Width::Byte, ptr, Offset::Bytes(0), value);
                    let column = b.binary(Binary::Add, x, one);
                    let last = b.compare(Relation::Equal, column, width);
                    let column =
                        b.if_(last, &[W], |b| b.yield_(&[zero]), |b| b.yield_(&[column]))[0];
                    b.continue_(&[next, column]);
                },
            );
        });
        b.ret(&[zero]);
    });
    p
}

#[test]
fn checks_the_entire_source_range_before_batching() {
    for batch in [Batch::Eight, Batch::Sixteen] {
        // After each scalar step the loop retries with a shorter run.
        // The last round is the scalar loop's, and at most lanes - 1 missing
        // samples can fit in the tail.
        let minimum = 67 - batch.bytes();
        for limit in [0, 15, minimum - 1, minimum, 63, 64, 67] {
            let p = checked_copy(limit, false);
            let expected = run(&p);
            let wide = widen(p, batch);
            assert_eq!(wide.byte_chunks().len(), 1);
            let actual = run(&wide);
            assert_eq!(actual.globals, expected.globals);
            assert_eq!(actual.counts.stores < 72, limit >= minimum);
        }
        assert!(
            widen(checked_copy(67, true), batch)
                .byte_chunks()
                .is_empty()
        );
    }
}

#[derive(Clone, Copy)]
enum Stencil {
    Plain,
    Guarded,
    GuardedStore,
    Clamped(u64),
    Narrow(u64),
    Column,
    DoubleColumn,
    Pretested,
    Positive(usize),
    WrongSign,
    Pairs,
    Expand,
    WrongNeighbor,
    Mixed,
    WrongArm,
    ExtraStore,
}

// A row walk with a distinct output index. Read two
// neighbouring values before writing the sum, preserving lane order.
#[expect(
    clippy::too_many_lines,
    reason = "keep the full scalar loop in execution order"
)]
fn stencil(format: Format, width: u64, count: u64, dest: u64, kind: Stencil) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&patterns(format));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let offset = b.constant(W, dest);
        let output = b.binary(Binary::Add, base, offset);
        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let end = b.constant(W, count);
        let columns = b.constant(W, width);
        let edge = b.constant(W, 13);
        let (memory, shift) = if format == Format::Binary64 {
            (Width::Word, 3)
        } else {
            (Width::Bits32, 2)
        };
        b.loop_(&[zero, zero, zero, zero], &[], |b, args| {
            let [index, write, column, row] = *args else {
                unreachable!()
            };
            let pre = matches!(kind, Stencil::Pretested);
            let step = |b: &mut Builder| {
                let next = b.binary(Binary::Add, index, one);
                let store = |b: &mut Builder| {
                    let load = |b: &mut Builder, at| {
                        let delta = b.shift(W, Direction::Up, at, shift);
                        let base = b.convert(W, address);
                        let ptr = b.binary(Binary::Add, base, delta);
                        let ptr = b.convert(Class::Address, ptr);
                        b.load_as(memory, ptr, Offset::Bytes(0), Class::fixed(format.bits()))
                    };
                    let at = match kind {
                        Stencil::DoubleColumn => {
                            let doubled = b.shift(W, Direction::Up, column, 1);
                            b.convert(Class::fixed(4), doubled)
                        }
                        Stencil::Pairs | Stencil::Mixed => b.shift(W, Direction::Up, column, 1),
                        Stencil::Expand | Stencil::WrongNeighbor => {
                            b.shift(W, Direction::Down, column, 1)
                        }
                        Stencil::Column => b.convert(Class::fixed(3), column),
                        Stencil::Narrow(high) => {
                            b.convert(Class::Bounded(barb::Bounds::new(0, Some(high))), index)
                        }
                        _ => index,
                    };
                    let bound = matches!(kind, Stencil::Narrow(_)).then(|| b.constant(W, 12));
                    let checked = |b: &mut Builder, pos, limit| {
                        if matches!(kind, Stencil::DoubleColumn) {
                            let high = b.compare(Relation::Less, edge, pos);
                            let at =
                                b.if_(high, &[W], |b| b.yield_(&[edge]), |b| b.yield_(&[pos]))[0];
                            return load(b, at);
                        }
                        let Some(end) = limit else {
                            return load(b, pos);
                        };
                        let valid = b.compare(Relation::Less, pos, end);
                        let class = Class::fixed(format.bits());
                        b.if_(
                            valid,
                            &[class],
                            |b| {
                                let v = load(b, pos);
                                b.yield_(&[v]);
                            },
                            |b| {
                                let fallback = b.constant(class, 0);
                                b.yield_(&[fallback]);
                            },
                        )[0]
                    };
                    let left = checked(b, at, bound);
                    let right = if matches!(
                        kind,
                        Stencil::Clamped(_) | Stencil::WrongArm | Stencil::Pretested
                    ) {
                        let first = b.compare(Relation::Equal, row, zero);
                        let offset =
                            b.if_(first, &[W], |b| b.yield_(&[one]), |b| b.yield_(&[zero]))[0];
                        let at = b.binary(Binary::Monus, column, offset);
                        let cap = b.constant(W, 9);
                        let high = b.compare(Relation::Less, cap, at);
                        let edge = if matches!(kind, Stencil::WrongArm) {
                            zero
                        } else {
                            cap
                        };
                        let pos = b.if_(high, &[W], |b| b.yield_(&[edge]), |b| b.yield_(&[at]))[0];
                        let limit = b.constant(
                            W,
                            if let Stencil::Clamped(n) = kind {
                                n
                            } else {
                                10
                            },
                        );
                        checked(b, pos, Some(limit))
                    } else {
                        let other = if matches!(kind, Stencil::Expand | Stencil::WrongNeighbor) {
                            let low = b.convert(Class::fixed(1), column);
                            let odd = b.compare(Relation::Equal, low, one);
                            b.if_(
                                odd,
                                &[W],
                                |b| {
                                    let amount = if matches!(kind, Stencil::WrongNeighbor) {
                                        b.constant(W, 2)
                                    } else {
                                        one
                                    };
                                    let hi = b.binary(Binary::Add, at, amount);
                                    b.yield_(&[hi]);
                                },
                                |b| {
                                    let lo = b.binary(Binary::Monus, at, one);
                                    b.yield_(&[lo]);
                                },
                            )[0]
                        } else if matches!(kind, Stencil::Narrow(_)) {
                            // Add in a class that holds the sum, then truncate
                            // explicitly when the neighbor crosses the edge.
                            let unit = b.constant(Class::fixed(5), 1);
                            let range = Class::Bounded(barb::Bounds::new(0, Some(17)));
                            let sum = b.binary_at(range, Binary::Add, at, unit);
                            if matches!(kind, Stencil::Narrow(7)) {
                                b.convert(Class::fixed(3), sum)
                            } else {
                                sum
                            }
                        } else if matches!(kind, Stencil::Pairs | Stencil::DoubleColumn) {
                            b.binary_at(W, Binary::Add, at, one)
                        } else {
                            next
                        };
                        checked(b, other, bound)
                    };
                    let sum = b.float(
                        Float {
                            format,
                            operation: barb::float::Operation::Add,
                        },
                        &[left, right],
                    );
                    let sum = match kind {
                        Stencil::Positive(n) => rectify(b, format, sum, n, format.sign()),
                        Stencil::WrongSign => rectify(b, format, sum, 0, format.sign() - 1),
                        _ => sum,
                    };
                    let delta = b.shift(W, Direction::Up, write, shift);
                    let ptr = b.binary(Binary::Add, output, delta);
                    let ptr = b.convert(Class::Address, ptr);
                    b.store(memory, ptr, Offset::Bytes(0), sum);
                    if matches!(kind, Stencil::ExtraStore) {
                        b.store(memory, ptr, Offset::Bytes(0), left);
                    }
                };
                if matches!(kind, Stencil::Guarded) {
                    let first = b.compare(Relation::Less, column, one);
                    b.if_(
                        first,
                        &[W],
                        |b| b.yield_(&[zero]),
                        |b| {
                            store(b);
                            b.yield_(&[one]);
                        },
                    );
                } else if matches!(kind, Stencil::GuardedStore) {
                    let first = b.compare(Relation::Less, column, one);
                    b.unless(first, store);
                } else {
                    store(b);
                }
                let advance = b.binary(Binary::Add, write, one);
                let x = b.binary(Binary::Add, column, one);
                let last = b.compare(Relation::Equal, x, columns);
                let coords = b.if_(
                    last,
                    &[W, W],
                    |b| {
                        let down = b.binary(Binary::Add, row, one);
                        b.yield_(&[zero, down]);
                    },
                    |b| b.yield_(&[x, row]),
                );
                if pre {
                    b.continue_(&[next, advance, coords[0], coords[1]]);
                    return;
                }
                let done = b.compare(Relation::Equal, next, end);
                b.if_(
                    done,
                    &[],
                    |b| b.break_(&[]),
                    |b| b.continue_(&[next, advance, coords[0], coords[1]]),
                );
            };
            if pre {
                let done = b.compare(Relation::Equal, index, end);
                b.if_(done, &[], |b| b.break_(&[]), step);
            } else {
                step(b);
            }
        });
        b.ret(&[zero]);
    });
    p
}

#[test]
fn floating_rows_keep_borders_tails_and_forward_dependencies() {
    for format in [Format::Binary32, Format::Binary64] {
        for kind in [
            Stencil::Plain,
            Stencil::Guarded,
            Stencil::GuardedStore,
            Stencil::Clamped(10),
            Stencil::Clamped(6),
            Stencil::Pretested,
            Stencil::Positive(0),
            Stencil::Positive(3),
        ] {
            for width in [1, 5, 10, 15] {
                for dest in [8, 128] {
                    let p = stencil(format, width, 15, dest, kind);
                    let expected = run(&p);
                    let wide = widen(p, Batch::Sixteen);
                    assert_eq!(wide.byte_chunks().len(), 1);
                    let actual = run(&wide);
                    assert_eq!(actual.globals, expected.globals);
                }
            }
        }
        for kind in [Stencil::WrongArm, Stencil::ExtraStore, Stencil::WrongSign] {
            let p = stencil(format, 10, 15, 128, kind);
            assert!(widen(p, Batch::Sixteen).byte_chunks().is_empty());
        }
    }
}

/// A limit at zero that was written as a choice of values batches as its
/// branch does.
#[test]
fn floating_rows_batch_a_chosen_limit() {
    for format in [Format::Binary32, Format::Binary64] {
        for (kind, chunks) in [(Stencil::Positive(0), 1), (Stencil::WrongSign, 0)] {
            let p = stencil(format, 10, 15, 128, kind);
            let p = crate::ir::choose(&p);
            assert!(p.ops.iter().any(|op| matches!(op, Op::Select { .. })));
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert_eq!(wide.byte_chunks().len(), chunks);
            assert_eq!(run(&wide).globals, expected.globals);
        }
    }
}

fn rectify(b: &mut Builder, format: Format, x: ValueId, squares: usize, sign: u64) -> ValueId {
    let class = Class::fixed(format.bits());
    let mask = b.constant(class, sign);
    let flipped = b.binary(Binary::Xor, x, mask);
    let end = b.constant(class, format.infinity() + 1);
    let clear = b.compare(Relation::Less, flipped, end);
    b.if_(
        clear,
        &[class],
        |b| {
            let zero = b.constant(class, 0);
            b.yield_(&[zero]);
        },
        |b| {
            let mut result = x;
            for _ in 0..squares {
                result = b.float(
                    Float {
                        format,
                        operation: barb::float::Operation::Mul,
                    },
                    &[result, result],
                );
            }
            b.yield_(&[result]);
        },
    )[0]
}

#[test]
fn alternating_reads_require_a_common_stride_and_check_later_batches() {
    for format in [Format::Binary32, Format::Binary64] {
        for dest in [0, 8, 32, 48, 56, 64, 88, 96, 128] {
            let p = stencil(format, 15, 15, dest, Stencil::Pairs);
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert!(wide.byte_chunks()[0].paired);
            assert_eq!(run(&wide).globals, expected.globals);
        }
        let p = stencil(format, 15, 15, 128, Stencil::Mixed);
        assert!(widen(p, Batch::Sixteen).byte_chunks().is_empty());
    }
}

#[test]
fn expanding_pairs_keep_alternating_neighbors_and_decline_a_wider_gap() {
    for width in [6, 7, 10, 15] {
        for dest in [0, 8, 16, 24, 32, 40, 56, 64, 96, 128] {
            let p = stencil(Format::Binary64, width, 15, dest, Stencil::Expand);
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            let steps = &wide.byte_chunks()[0].steps;
            assert!(matches!(steps[0], Step::Expand(_, Pairing::Centers)));
            assert!(matches!(steps[1], Step::Expand(_, Pairing::Neighbors)));
            assert_eq!(run(&wide).globals, expected.globals);
        }
    }
    for (f, kind) in [
        (Format::Binary64, Stencil::WrongNeighbor),
        (Format::Binary32, Stencil::Expand),
    ] {
        let p = stencil(f, 15, 15, 128, kind);
        assert!(widen(p, Batch::Sixteen).byte_chunks().is_empty());
    }
}

#[test]
fn narrow_coordinates_and_near_writes_keep_every_element() {
    // Three bits wrap in the second batch, and a grid of no width never
    // rolls over. A store one batch ahead conflicts with the second read
    // only.
    for (kind, width) in [
        (Stencil::Narrow(16), 15),
        (Stencil::Narrow(7), 15),
        (Stencil::Column, 8),
        (Stencil::Column, 0),
        (Stencil::Column, 15),
        (Stencil::DoubleColumn, 8),
        (Stencil::DoubleColumn, 15),
    ] {
        for dest in [0, 8, 32, 40, 128] {
            let p = stencil(Format::Binary64, width, 15, dest, kind);
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert_eq!(wide.byte_chunks().len(), 1);
            assert_eq!(run(&wide).globals, expected.globals);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Folded {
    /// Each term over the round's number, both ways round.
    Ramp {
        start: f64,
        total_first: bool,
    },
    /// Each term over a number the loop keeps.
    Steady,
    /// What a batch cannot work out apart: a term that reads the total, a
    /// count that skips numbers, and a sum with nothing to wait for.
    ReadsTotal,
    Skips,
    Undivided,
}

/// A fold of `count` floats in memory in a loop over an index, the round's
/// number as a float and the total.
#[expect(
    clippy::too_many_lines,
    reason = "keep the full scalar loop in execution order"
)]
fn float_fold(count: u64, kind: Folded) -> Program {
    use barb::float::Operation::{Add, Div, Mul};
    let number = Class::fixed(64);
    let floats: Vec<u8> = (0..=count)
        .flat_map(|at| {
            let value = (f64::from(u32::try_from(at * 7 % 13).unwrap()) - 5.0) / 10.0;
            value.to_bits().to_le_bytes()
        })
        .collect();
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&floats);
    p.define(main, |b, _| {
        let base = b.address_of(data);
        let base = b.convert(W, base);
        let zero = b.constant(W, 0);
        let end = b.constant(W, count);
        let float = |b: &mut Builder, operation, left, right| {
            let format = Format::Binary64;
            b.float(Float { format, operation }, &[left, right])
        };
        let start = match kind {
            Folded::Ramp { start, .. } => start,
            _ => 1.0,
        };
        let start = b.constant(number, start.to_bits());
        let none = b.constant(number, 0);
        let total = b.loop_(&[zero, start, none], &[number], |b, args| {
            let &[index, round, total] = args else {
                unreachable!("three parameters")
            };
            let one = b.constant(W, 1);
            let next = b.binary(Binary::Add, index, one);
            let bytes = b.shift(W, Direction::Up, index, 3);
            let at = b.binary(Binary::Add, base, bytes);
            let at = b.convert(Class::Address, at);
            let read = b.load_as(Width::Word, at, Offset::Bytes(8), number);
            let term = match kind {
                Folded::Steady => float(b, Div, read, start),
                Folded::ReadsTotal => float(b, Div, read, total),
                Folded::Undivided => float(b, Mul, read, round),
                Folded::Ramp { .. } | Folded::Skips => {
                    // The round's number is read twice.
                    let square = float(b, Mul, round, round);
                    let mut under = float(b, Add, square, round);
                    for _ in 0..2 {
                        let one = b.constant(number, 1.0f64.to_bits());
                        under = float(b, Add, under, one);
                    }
                    float(b, Div, read, under)
                }
            };
            let step = if kind == Folded::Skips { 2.0_f64 } else { 1.0 };
            let step = b.constant(number, step.to_bits());
            let after = float(b, Add, round, step);
            let sum = match kind {
                Folded::Ramp {
                    total_first: false, ..
                } => float(b, Add, term, total),
                _ => float(b, Add, total, term),
            };
            let done = b.compare(Relation::Equal, next, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[sum]),
                |b| b.continue_(&[next, after, sum]),
            );
        });
        let total = b.convert(W, total[0]);
        b.ret(&[total]);
    });
    p
}

#[test]
fn folds_terms_worked_out_in_lanes_in_their_order() {
    let kinds = [
        Folded::Ramp {
            start: 1.0,
            total_first: true,
        },
        Folded::Ramp {
            start: 4096.0,
            total_first: false,
        },
        Folded::Steady,
    ];
    for kind in kinds {
        for count in [1, 32, 33, 34, 64, 65, 100] {
            let p = float_fold(count, kind);
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            let [chunk] = wide.byte_chunks() else {
                panic!("one batch");
            };
            // The round a batch starts at, and one for every equal constant.
            let filled = chunk.steps.iter();
            let filled = filled.filter(|step| matches!(step, Step::Broadcast(_)));
            assert_eq!(filled.count(), if kind == Folded::Steady { 1 } else { 2 });
            assert_eq!(
                run(&wide).returned(),
                expected.returned(),
                "{kind:?} {count}"
            );
        }
    }
}

#[test]
fn leaves_folds_whose_terms_wait_for_one_another_or_for_nothing() {
    let uneven = Folded::Ramp {
        start: 0.5,
        total_first: true,
    };
    for kind in [Folded::ReadsTotal, Folded::Skips, Folded::Undivided, uneven] {
        let wide = widen(float_fold(100, kind), Batch::Sixteen);
        assert!(wide.byte_chunks().is_empty(), "{kind:?}");
    }
}

/// The rounds a batch leaves are the loop's own, and say what it said.
#[test]
fn a_batched_loop_that_may_hang_stays_unread() {
    let ramp = Folded::Ramp {
        start: 1.0,
        total_first: true,
    };
    for (p, batch) in [
        (sum(100, 9), Batch::Eight),
        (count_flags(200, 1), Batch::Eight),
        (float_fold(100, ramp), Batch::Sixteen),
        (float_fold(100, Folded::Steady), Batch::Sixteen),
    ] {
        let left = |termination| {
            left_unread(p.clone(), termination, |p| {
                let before = p.ops.len();
                let wide = widen(p, batch);
                assert_ne!(wide.ops.len(), before, "nothing was batched");
                wide
            })
        };
        assert_eq!(left(Termination::MayHang), left(Termination::Ends) + 1);
    }
}

/// What a round makes of its state, from a byte and its index.
type Next = fn(&mut Builder, ValueId, ValueId, &[ValueId]) -> Vec<ValueId>;

/// A fold over `count` bytes from a state of `classes`, each at first close
/// to where it wraps.
fn total(bytes: &[u8], count: u64, classes: &'static [Class], next: Next) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(bytes);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let one = b.constant(W, 1);
        let end = b.constant(W, count);
        let mut initial = vec![b.constant(W, 0)];
        initial.extend((classes.iter()).map(|&class| b.constant(class, word_limit(class) - 9)));
        let result = b.loop_(&initial, classes, |b, args| {
            let done = b.compare(Relation::Equal, args[0], end);
            b.if_(
                done,
                &[],
                |b| b.break_(&args[1..]),
                |b| {
                    let at = b.binary(Binary::Add, base, args[0]);
                    let at = b.convert(Class::Address, at);
                    let byte = b.load(Width::Byte, at, Offset::Bytes(0));
                    let mut state = vec![b.binary(Binary::Add, args[0], one)];
                    state.extend(next(b, args[0], byte, &args[1..]));
                    b.continue_(&state);
                },
            );
        });
        let mut joined = b.constant(W, 0);
        let prime = b.constant(W, 0x0100_0000_01b3);
        for value in result {
            let value = b.convert(W, value);
            joined = b.binary(Binary::Mul, joined, prime);
            joined = b.binary(Binary::Xor, joined, value);
        }
        b.ret(&[joined]);
    });
    p
}

const U32: Class = Class::fixed(32);

/// The sum of two numbers, wrapped to `class`.
fn add(b: &mut Builder, class: Class, left: ValueId, right: ValueId) -> ValueId {
    let sum = b.binary_at(W, Binary::Add, left, right);
    b.convert(class, sum)
}

const TOTALS: [(&str, &[Class], Next); 9] = [
    ("sum", &[W], |b, _, byte, s| vec![add(b, W, s[0], byte)]),
    ("squares", &[W], |b, _, byte, s| {
        let square = b.binary_at(W, Binary::Mul, byte, byte);
        vec![add(b, W, s[0], square)]
    }),
    ("sums after", &[U32, U32], |b, _, byte, s| {
        let low = add(b, U32, s[0], byte);
        vec![low, add(b, U32, s[1], low)]
    }),
    ("sums before", &[U32, U32], |b, _, byte, s| {
        vec![add(b, U32, s[0], byte), add(b, U32, s[1], s[0])]
    }),
    (
        "sums narrower than what they add",
        &[W, U32],
        |b, _, byte, s| {
            let low = add(b, W, s[0], byte);
            vec![low, add(b, U32, s[1], low)]
        },
    ),
    ("least and most", &[W, W], |b, _, byte, s| {
        let byte = b.convert(W, byte);
        vec![
            choose(b, Relation::Less, [byte, s[0]], [byte, s[0]]),
            choose(b, Relation::Less, [s[1], byte], [byte, s[1]]),
        ]
    }),
    ("bits", &[W, W, W], |b, _, byte, s| {
        [Binary::And, Binary::Or, Binary::Xor]
            .iter()
            .zip(s)
            .map(|(&op, &state)| b.binary(op, state, byte))
            .collect()
    }),
    ("some", &[W], |b, _, byte, s| {
        let more = add(b, W, s[0], byte);
        let limit = b.constant(W, 100);
        vec![choose(b, Relation::Less, [byte, limit], [more, s[0]])]
    }),
    ("counted outside a range", &[W], |b, _, byte, s| {
        let first = b.constant(W, 48);
        let one = b.constant(W, 1);
        let past = b.binary_at(W, Binary::Sub, byte, first);
        let digits = b.constant(W, 10);
        let more = add(b, W, s[0], one);
        vec![choose(b, Relation::Less, [past, digits], [s[0], more])]
    }),
];

fn mixed(count: usize) -> Vec<u8> {
    (0..count)
        .map(|at| u8::try_from(at * at * 31 / 7 % 256).unwrap())
        .collect()
}

#[test]
fn totals_are_those_of_a_byte_at_a_time() {
    for (name, classes, next) in TOTALS {
        for count in (0..=50).chain([127, 128, 129]) {
            let p = total(&mixed(130), count, classes, next);
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert_eq!(wide.byte_chunks().len(), 1, "{name}");
            assert_eq!(run(&wide).returned(), expected.returned(), "{name} {count}");
        }
    }
}

/// A lane of 32 bits holds the sums of the sums of 4096 batches of the
/// greatest byte, and the state takes them from there.
#[test]
fn totals_go_on_past_the_longest_run() {
    let (_, classes, next) = TOTALS[2];
    for count in [65_535, 65_536, 65_553, 131_072 + 40] {
        let p = total(&vec![255; 131_200], count, classes, next);
        let expected = run(&p);
        let wide = widen(p, Batch::Sixteen);
        assert_eq!(run(&wide).returned(), expected.returned(), "{count}");
    }
}

/// Each depends on the order of its terms, or on what lanes do not hold.
#[test]
fn a_fold_that_is_no_total_is_not_batched() {
    let folds: [(&str, &[Class], Next); 7] = [
        ("turned", &[W], |b, _, byte, s| {
            let turned = b.shift(W, Direction::Up, s[0], 1);
            vec![b.binary(Binary::Xor, turned, byte)]
        }),
        ("doubled", &[W], |b, _, byte, s| {
            let twice = b.binary(Binary::Add, s[0], s[0]);
            vec![add(b, W, twice, byte)]
        }),
        ("sums of sums of sums", &[W, W, W], |b, _, byte, s| {
            let low = add(b, W, s[0], byte);
            let high = add(b, W, s[1], low);
            vec![low, high, add(b, W, s[2], high)]
        }),
        ("a sum that wrapped sooner", &[U32, W], |b, _, byte, s| {
            let low = add(b, U32, s[0], byte);
            vec![low, add(b, W, s[1], low)]
        }),
        ("chosen by the state", &[W], |b, _, byte, s| {
            let more = add(b, W, s[0], byte);
            let limit = b.constant(W, 1000);
            vec![choose(b, Relation::Less, [s[0], limit], [more, s[0]])]
        }),
        ("the index", &[W], |b, at, byte, s| {
            let term = b.binary(Binary::Mul, at, byte);
            vec![add(b, W, s[0], term)]
        }),
        ("a range past a byte", &[W], |b, _, byte, s| {
            let first = b.constant(W, 200);
            let one = b.constant(W, 1);
            let past = b.binary_at(W, Binary::Sub, byte, first);
            let limit = b.constant(W, 1000);
            let more = add(b, W, s[0], one);
            vec![choose(b, Relation::Less, [past, limit], [more, s[0]])]
        }),
    ];
    for (name, classes, next) in folds {
        let wide = widen(total(&mixed(64), 64, classes, next), Batch::Sixteen);
        assert!(wide.byte_chunks().is_empty(), "{name}");
    }
}

/// Stores the bits of the bytes at `at` and 100 past it, joined, 200 past it.
fn store_joined(b: &mut Builder, at: ValueId) {
    let [x, y, to] = [0, 100, 200].map(|by| {
        let by = b.constant(W, by);
        let at = b.binary(Binary::Add, at, by);
        b.convert(Class::Address, at)
    });
    let [x, y] = [x, y].map(|from| b.load(Width::Byte, from, Offset::Bytes(0)));
    let value = b.binary_at(W, Binary::Xor, x, y);
    let value = b.convert(Class::fixed(8), value);
    b.store(Width::Byte, to, Offset::Bytes(0), value);
}

/// A walk of two lists that asks at the head of a round where each ends,
/// the second of them after `other` elements.
fn zipped(count: u64, other: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&mixed(300));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let [zero, one, end, other] = [0, 1, count, other].map(|value| b.constant(W, value));
        b.loop_(&[zero], &[], |b, args| {
            let inside = b.compare(Relation::Less, args[0], end);
            b.if_(
                inside,
                &[],
                |b| {
                    let done = b.compare(Relation::Equal, args[0], other);
                    b.if_(
                        done,
                        &[],
                        |b| b.break_(&[]),
                        |b| {
                            let next = b.binary(Binary::Add, args[0], one);
                            let at = b.binary(Binary::Add, base, args[0]);
                            store_joined(b, at);
                            b.continue_(&[next]);
                        },
                    );
                },
                |b| b.break_(&[]),
            );
        });
        b.ret(&[zero]);
    });
    p
}

#[test]
fn a_walk_of_two_lists_stops_at_the_end_of_the_shorter() {
    for (count, other) in [
        (0, 0),
        (90, 0),
        (0, 90),
        (16, 17),
        (17, 16),
        (18, 90),
        (90, 40),
        (50, 50),
    ] {
        let p = zipped(count, other);
        let original = run(&p);
        let wide = run(&widen(p, Batch::Sixteen));
        assert_eq!(wide.globals, original.globals, "{count} {other}");
        let batched = count.min(other) > 16;
        assert_eq!(
            wide.counts.stores < original.counts.stores,
            batched,
            "{count} {other}"
        );
    }
}
