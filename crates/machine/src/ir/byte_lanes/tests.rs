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
    evaluate(p, p.entry(), &[], Config::default(), &mut RejectHost).unwrap()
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

fn sum(count: u64, bits: u16, change: Option<Binary>) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let mask = (1_u16 << bits) - 1;
    let data = p.global(&mask.to_le_bytes().repeat(600));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let start = b.constant(W, 1);
        let end = b.constant(W, count + 1);
        let seed = b.constant(W, u64::MAX - 5);
        let mix = b.constant(Class::fixed(bits), 3);
        let result = b.loop_(&[start, seed], &[W], |b, args| {
            let step = b.shift(W, Direction::Up, args[0], 1);
            let base = b.convert(W, address);
            let pos = b.binary(Binary::Add, base, step);
            let ptr = b.convert(Class::Address, pos);
            let x = b.load_as(Width::Bits16, ptr, Offset::Bytes(2), Class::fixed(bits));
            let item = change.map_or(x, |op| b.binary(op, x, mix));
            let total = b.binary(Binary::Add, args[1], item);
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
            for op in [None, Some(Binary::Xor), Some(Binary::Or), Some(Binary::And)] {
                let p = sum(count, bits, op);
                let original = run(&p);
                let wide = widen(p, Batch::Eight);
                let packed = run(&wide);
                assert_eq!(
                    packed.returned(),
                    original.returned(),
                    "{bits} {count} {op:?}"
                );
                assert_eq!(
                    wide.ops.iter().any(|op| matches!(
                        op,
                        Op::Load {
                            width: Width::Word,
                            ..
                        }
                    )),
                    bits <= 12
                );
            }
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
            let zero = b.constant(W, 0);
            let clear = b.compare(Relation::Equal, flag, zero);
            let clear = b.convert(Class::fixed(1), clear);
            let amount = b.constant(W, step);
            let added = b.binary(Binary::Add, args[1], amount);
            let total = b.select(clear, args[1], added);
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

#[test]
fn floating_maps_require_wide_vectors_and_separate_rounding_steps() {
    use barb::float::Operation::{Mul, ProductError};
    for (batch, op) in [(Batch::Eight, Mul), (Batch::Sixteen, ProductError)] {
        let p = float_map(Format::Binary64, 11, 0, op);
        assert!(widen(p, batch).byte_chunks().is_empty());
    }
}

fn floating_cursor(count: u64, stride: u64) -> Program {
    use barb::float::Operation;
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let format = Format::Binary64;
    let data = p.global(&patterns(format));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let length = b.constant(W, count * stride);
        let end = b.binary(Binary::Add, base, length);
        let step = b.constant(W, stride);
        let result = b.loop_(&[base], &[W], |b, args| {
            let ptr = b.convert(Class::Address, args[0]);
            let done = b.compare(Relation::Equal, args[0], end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[args[0]]),
                |b| {
                    let bits = b.load_as(Width::Word, ptr, Offset::Bytes(0), Class::fixed(64));
                    let op = Float {
                        format,
                        operation: Operation::Mul,
                    };
                    let square = b.float(op, &[bits, bits]);
                    b.store(Width::Word, ptr, Offset::Bytes(0), square);
                    let next = b.binary(Binary::Add, args[0], step);
                    b.continue_(&[next]);
                },
            );
        });
        b.ret(&result);
    });
    p
}

#[test]
fn floating_cursors_keep_empty_inputs_and_return_the_final_address() {
    for count in 0..=15 {
        for stride in [8, 16] {
            let p = floating_cursor(count, stride);
            let original = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert_eq!(wide.byte_chunks().len(), usize::from(stride == 8));
            let held = run(&wide);
            assert_eq!(original.globals, held.globals);
            assert_eq!(original.returned(), held.returned());
        }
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
                    let at = b.convert(W, i);
                    let pos = b.binary(Binary::Add, start, at);
                    let pointer = b.binary(Binary::Add, base, pos);
                    let ptr = b.convert(Class::Address, pointer);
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
        b.loop_(&[zero], &[], |b, args| {
            let i = args[0];
            let done = b.compare(Relation::Equal, i, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[]),
                |b| {
                    let next = b.binary(Binary::Add, i, one);
                    let before = b.compare(Relation::Less, i, start);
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
                    b.continue_(&[next]);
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
        // At most lanes - 1 missing samples can fit in the tail.
        let minimum = 68 - batch.bytes();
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
                        Stencil::Narrow(high) => b.convert(
                            Class::Bounded(barb::Bounds {
                                low: 0,
                                high: Some(high),
                            }),
                            index,
                        ),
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
                            let range = Class::Bounded(barb::Bounds {
                                low: 0,
                                high: Some(17),
                            });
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
                        Stencil::WrongSign => rectify(b, format, sum, 1, format.sign() - 1),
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

fn pretested_map(count: u64, stride: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let data = p.global(&patterns(Format::Binary64));
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let base = b.convert(W, address);
        let zero = b.constant(W, 0);
        let end = b.constant(W, count);
        let step = b.constant(W, stride);
        let first = b.constant(W, 1);
        let result = b.loop_(&[zero], &[W], |b, args| {
            let i = args[0];
            let at = b.binary(Binary::Add, first, i);
            let more = b.compare(Relation::Less, i, end);
            let values = b.if_(
                more,
                &[W],
                |b| {
                    let delta = b.shift(W, Direction::Up, at, 3);
                    let ptr = b.binary(Binary::Add, base, delta);
                    let ptr = b.convert(Class::Address, ptr);
                    let value = b.load_as(Width::Word, ptr, Offset::Bytes(0), Class::fixed(64));
                    let next = b.binary(Binary::Add, i, step);
                    let plus = Float {
                        format: Format::Binary64,
                        operation: barb::float::Operation::Add,
                    };
                    let doubled = b.float(plus, &[value, value]);
                    b.store(Width::Word, ptr, Offset::Bytes(0), doubled);
                    b.continue_(&[next]);
                },
                |b| b.yield_(&[i]),
            );
            b.break_(&values);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn pretested_float_maps_preserve_the_exit_value_and_require_unit_stride() {
    for count in 0..=13 {
        let p = pretested_map(count, 1);
        let expected = run(&p);
        let wide = widen(p, Batch::Sixteen);
        assert_eq!(wide.byte_chunks().len(), 1);
        let actual = run(&wide);
        assert_eq!(actual.globals, expected.globals);
        assert_eq!(actual.returned(), expected.returned());
    }
    assert!(
        widen(pretested_map(12, 2), Batch::Sixteen)
            .byte_chunks()
            .is_empty()
    );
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
fn row_limit_discharges_only_proven_wrap_checks() {
    // A five-bit coordinate bounded by 16 has room for a whole row.
    // The three-bit coordinate actually wraps in the second batch.
    for (kind, width, mask, guarded) in [
        (Stencil::Narrow(16), 15, 31, false),
        (Stencil::Narrow(7), 15, 7, true),
        // A three-bit column can reach the last pixel of width eight.
        (Stencil::Column, 8, 7, false),
        // A zero-width grid never rolls over. Even a nonzero column
        // must get an empty vector run.
        (Stencil::Column, 0, 7, false),
        (Stencil::Column, 15, 7, true),
        (Stencil::DoubleColumn, 8, 15, false),
        (Stencil::DoubleColumn, 15, 15, true),
    ] {
        let p = stencil(Format::Binary64, width, 15, 128, kind);
        let expected = run(&p);
        let wide = widen(p, Batch::Sixteen);
        assert_eq!(wide.byte_chunks().len(), 1);
        assert_eq!(
            wide.ops.iter().any(|op| matches!(op,
                Op::Binary {op: Binary::Sub, left, ..} if wide.constant_value(*left) == Some(mask)
            )),
            guarded
        );
        assert_eq!(run(&wide).globals, expected.globals);
    }
}

#[test]
fn adjacent_reads_share_only_nonwrapping_overlap_guards() {
    // A store one batch ahead conflicts with the second read only.
    for (high, limits) in [(16, vec![39]), (7, vec![31, 31])] {
        for dest in [0, 8, 32, 40, 128] {
            let p = stencil(Format::Binary64, 15, 15, dest, Stencil::Narrow(high));
            let expected = run(&p);
            let wide = widen(p, Batch::Sixteen);
            assert_eq!(wide.byte_chunks().len(), 1);
            let guards: Vec<_> = wide
                .ops
                .iter()
                .filter_map(|op| {
                    let Op::Compare {
                        relation: Relation::Less,
                        right,
                        ..
                    } = op
                    else {
                        return None;
                    };
                    wide.constant_value(*right).filter(|n| matches!(n, 31 | 39))
                })
                .collect();
            assert_eq!(guards, limits);
            // Each exclusive endpoint is tested against the common length.
            let checks = wide
                .ops
                .iter()
                .filter(|op| {
                    matches!(op,
                        Op::Compare {relation: Relation::Less, left, ..}
                        if wide.constant_value(*left) == Some(12)
                    )
                })
                .count();
            assert_eq!(checks, limits.len());
            assert_eq!(run(&wide).globals, expected.globals);
        }
    }
}

#[test]
fn different_strides_share_one_extended_overlap_interval() {
    for (kind, format, extra) in [
        (Stencil::Pairs, Format::Binary32, 4),
        (Stencil::Pairs, Format::Binary64, 8),
        (Stencil::Expand, Format::Binary64, 8),
    ] {
        let p = stencil(format, 15, 15, 128, kind);
        let wide = widen(p, Batch::Sixteen);
        let defs = wide.definitions();
        let extended = wide
            .ops
            .iter()
            .filter(|op| {
                let Op::Compare {
                    relation: Relation::Less,
                    right,
                    ..
                } = op
                else {
                    return false;
                };
                matches!(defs.op(*right), Some(Op::Binary {op:Binary::Add,right,..})
                if wide.constant_value(right)==Some(extra))
            })
            .count();
        assert_eq!(extended, 1);
    }
}

#[test]
fn only_ordered_taps_share_the_upper_clamp() {
    for (width, expected) in [(8, 1), (15, 2)] {
        let p = stencil(Format::Binary64, width, 15, 128, Stencil::DoubleColumn);
        let wide = widen(p, Batch::Sixteen);
        let caps = wide
            .ops
            .iter()
            .filter(|op| {
                matches!(op,
                    Op::Binary {op:Binary::Monus, left,..} if wide.constant_value(*left) == Some(13)
                )
            })
            .count();
        assert_eq!(caps, expected);
    }
}
