use super::evaluate::{Config, Error, RejectHost, evaluate};
use super::*;
use crate::programs::frames;
use num_bigint::BigUint;

const OWN: Class = Class::Frame(Slot::Own);
const BORROWED: Class = Class::Frame(Slot::Borrowed);

fn align(bytes: u32) -> Alignment {
    Alignment::new(bytes).expect("a power of two")
}

/// A program whose entry returns zero after `build` writes the rest of it,
/// with its error, if validation finds one.
fn checked(build: impl FnOnce(&mut Builder)) -> Result<(), String> {
    let (mut p, main) = crate::programs::program("main");
    p.define(main, |b, _| {
        build(b);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&p)
}

/// A program with a function `f` of `params` and `returns` beside an entry
/// that never calls it.
fn function(
    params: &[Class],
    returns: &[Class],
    build: impl FnOnce(&mut Builder, &[ValueId]),
) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let f = p.declare("f", params, returns);
    p.define(f, build);
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&p)
}

#[test]
fn validates_every_frame_program() {
    for (name, p, _) in frames::all() {
        validate(&p).unwrap_or_else(|error| panic!("{name}: {error}"));
    }
}

#[test]
fn accepts_frame_addresses_offset_yielded_carried_and_lent() {
    let offset_and_yielded = checked(|b| {
        let at = b.frame(8, align(4));
        let four = b.constant(Class::Word, 4);
        let later = b.binary(Binary::Sub, at, four);
        let flag = b.constant(Class::Word, 1);
        let chosen = b.if_(flag, &[OWN], |b| b.yield_(&[at]), |b| b.yield_(&[later]));
        let zero = b.constant(Class::Word, 0);
        b.store(Width::Byte, chosen[0], Offset::Bytes(0), zero);
    });
    let carried = checked(|b| {
        let at = b.frame(4, Alignment::BYTE);
        b.loop_(&[at], &[OWN], |b, carried| b.break_(&[carried[0]]));
    });
    let passed_on = function(&[BORROWED, Class::Word], &[], |b, args| {
        let later = b.binary(Binary::Add, args[0], args[1]);
        let f = FunctionId::at(1);
        b.call(f, &[later, args[1]]);
        b.ret(&[]);
    });
    for (case, result) in [
        ("offset and yielded", offset_and_yielded),
        ("carried", carried),
        ("borrowed and passed on", passed_on),
    ] {
        result.unwrap_or_else(|error| panic!("{case}: {error}"));
    }
}

fn assert_rejected(cases: &[(&str, Result<(), String>)]) {
    for (case, result) in cases {
        assert!(result.is_err(), "{case} was accepted");
    }
}

#[test]
fn rejects_frame_addresses_returned_or_taken_as_own() {
    let word = Class::Word;
    assert_rejected(&[
        (
            "returned",
            function(&[], &[word], |b, _| {
                let at = b.frame(4, Alignment::BYTE);
                b.ret(&[at]);
            }),
        ),
        (
            "declared as a result",
            function(&[], &[OWN], |b, _| b.ret(&[])),
        ),
        (
            "declared as a borrowed result",
            function(&[], &[BORROWED], |b, _| b.ret(&[])),
        ),
        (
            "declared as an own parameter",
            function(&[OWN], &[], |b, _| b.ret(&[])),
        ),
    ]);
}

#[test]
fn rejects_frame_addresses_put_in_memory() {
    let word = Class::Word;
    assert_rejected(&[
        (
            "stored",
            checked(|b| {
                let at = b.frame(8, align(4));
                b.store(Width::Word, at, Offset::Bytes(0), at);
            }),
        ),
        (
            "a cell's field",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                let shape = b.shape(&[OWN]);
                b.cell(crate::programs::CELLS, 0, shape, &[at]);
            }),
        ),
        (
            "a field of a word",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                let shape = b.shape(&[word]);
                b.cell(crate::programs::CELLS, 0, shape, &[at]);
            }),
        ),
    ]);
}

#[test]
fn rejects_frame_addresses_converted_claimed_or_compared() {
    let word = Class::Word;
    assert_rejected(&[
        (
            "converted to a word",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                b.convert(Class::Address, at);
            }),
        ),
        (
            "converted from a word",
            checked(|b| {
                let four = b.constant(word, 4);
                let sum = b.binary(Binary::Add, four, four);
                b.convert(OWN, sum);
            }),
        ),
        (
            "claimed",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                b.claim(at);
            }),
        ),
        (
            "kept",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                b.keep(at);
            }),
        ),
        (
            "compared",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                b.compare(Relation::Equal, at, at);
            }),
        ),
    ]);
}

#[test]
fn rejects_frame_addresses_made_otherwise() {
    let word = Class::Word;
    assert_rejected(&[
        (
            "made by a constant",
            checked(|b| {
                b.constant(OWN, 64);
            }),
        ),
        (
            "made by a load",
            checked(|b| {
                let at = b.frame(8, align(4));
                b.load_as(Width::Word, at, Offset::Bytes(0), OWN);
            }),
        ),
        (
            "multiplied",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                let two = b.constant(word, 2);
                b.binary(Binary::Mul, at, two);
            }),
        ),
        (
            "added to a frame address",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                b.binary(Binary::Add, at, at);
            }),
        ),
    ]);
}

#[test]
fn keeps_own_and_borrowed_frame_addresses_apart() {
    let word = Class::Word;
    assert_rejected(&[
        (
            "an own slot yielded as borrowed",
            checked(|b| {
                let at = b.frame(4, Alignment::BYTE);
                let flag = b.constant(word, 1);
                b.if_(flag, &[BORROWED], |b| b.yield_(&[at]), |b| b.yield_(&[at]));
            }),
        ),
        (
            "a borrowed address offset as own",
            function(&[BORROWED], &[], |b, args| {
                let one = b.constant(Class::Word, 1);
                b.binary_at(OWN, Binary::Add, args[0], one);
                b.ret(&[]);
            }),
        ),
    ]);
}

#[test]
fn rejects_slots_of_no_size_too_large_or_overaligned() {
    assert_rejected(&[
        (
            "too many bytes",
            checked(|b| {
                b.frame(FRAME_LIMIT, Alignment::BYTE);
                b.frame(1, Alignment::BYTE);
            }),
        ),
        (
            "no bytes",
            checked(|b| {
                b.frame(0, Alignment::BYTE);
            }),
        ),
        (
            "aligned past a word",
            checked(|b| {
                b.frame(16, align(16));
            }),
        ),
    ]);
}

#[test]
fn rejects_alignments_that_are_no_power_of_two() {
    let alignments: Vec<_> = (0..=8)
        .map(|bytes| Alignment::new(bytes).map(Alignment::bytes))
        .collect();
    assert_eq!(
        alignments,
        [
            None,
            Some(1),
            Some(2),
            None,
            Some(4),
            None,
            None,
            None,
            Some(8)
        ]
    );
}

#[test]
fn lays_slots_out_in_order_and_aligned() {
    let (mut p, main) = Program::new("main");
    let mut slots = Vec::new();
    p.define(main, |b, _| {
        slots.push(b.frame(3, Alignment::BYTE));
        slots.push(b.frame(8, align(4)));
        slots.push(b.frame(1, align(2)));
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let body = p.function(main).body().expect("a body");
    let layout = FrameLayout::of(&p, body);
    let offsets: Vec<_> = slots.iter().map(|&slot| layout.offset(slot)).collect();
    assert_eq!((offsets, layout.bytes()), (vec![0, 4, 12], 13));
}

fn run(p: &Program, bits: u16) -> Result<Vec<BigUint>, Error> {
    let config = Config {
        word_bits: bits,
        ..Config::default()
    };
    let evaluation = evaluate(p, p.entry(), &[], config, &mut RejectHost)?;
    Ok(evaluation.returned().expect("a return").to_vec())
}

#[test]
fn interprets_every_frame_program() {
    for bits in [32, 64] {
        for (name, p, status) in frames::all() {
            assert_eq!(
                run(&p, bits),
                Ok(vec![BigUint::from(status)]),
                "{name} at {bits} bits"
            );
        }
    }
}

/// `leak` writes its slot and returns, and `main` moves its own slot's
/// address down to where `leak`'s was and reads it.
#[test]
fn reports_reads_of_slots_that_are_gone_or_unwritten() {
    let stale = {
        let (mut p, main) = Program::new("main");
        let leak = p.declare("leak", &[], &[]);
        p.define(leak, |b, _| {
            let at = b.frame(8, align(4));
            let seven = b.constant(Class::Word, 7);
            b.store(Width::Word, at, Offset::Bytes(0), seven);
            b.ret(&[]);
        });
        p.define(main, |b, _| {
            b.call(leak, &[]);
            let at = b.frame(8, align(4));
            let eight = b.constant(Class::Word, 8);
            let below = b.binary(Binary::Sub, at, eight);
            let read = b.load(Width::Word, below, Offset::Bytes(0));
            b.ret(&[read]);
        });
        p
    };
    let unwritten = {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let at = b.frame(8, align(4));
            let read = b.load(Width::Byte, at, Offset::Bytes(0));
            b.ret(&[read]);
        });
        p
    };
    for (case, p) in [("stale", stale), ("unwritten", unwritten)] {
        validate(&p).unwrap_or_else(|error| panic!("{case}: {error}"));
        assert_eq!(run(&p, 64), Err(Error::InvalidMemory), "{case}");
    }
}

#[test]
fn prints_slots_and_their_classes() {
    let text = frames::returns_what_a_borrower_returns().render();
    for expected in ["frame 16 align 4", "borrowed frame"] {
        assert!(text.contains(expected), "{expected} in {text}");
    }
}

#[test]
fn a_choice_keeps_the_frames_lifetime() {
    assert_rejected(&[
        (
            "selected frame returned as an address",
            function(&[Class::fixed(1)], &[Class::Address], |b, args| {
                let data = b.data(&[1]);
                let raw = b.address_of(data);
                let frame = b.frame(1, Alignment::BYTE);
                let selected = b.select(args[0], raw, frame);
                b.ret(&[selected]);
            }),
        ),
        (
            "selected frame tail-called as a borrowed address",
            function(&[BORROWED, Class::fixed(1)], &[], |b, args| {
                let data = b.data(&[1]);
                let raw = b.address_of(data);
                let frame = b.frame(1, Alignment::BYTE);
                let selected = b.select(args[1], frame, raw);
                b.tail_call(FunctionId::at(1), &[selected, args[1]]);
            }),
        ),
    ]);
}

#[test]
fn a_managed_buffer_address_requires_an_owner_before_selection() {
    let result = checked(|b| {
        let shape = b.shape(&[Class::fixed(8)]);
        let buffer = b.buffer_empty(crate::programs::BUFFERS, shape);
        let zero = b.constant(Class::Word, 0);
        let address = b.buffer_at(BufferPosition::new(buffer, zero), shape);
        let condition = b.constant(Class::fixed(1), 0);
        let frame = b.frame(1, Alignment::BYTE);
        let selected = b.select(condition, frame, address);
        b.load(Width::Byte, selected, Offset::Bytes(0));
    });
    assert!(result.unwrap_err().contains("Frame"));
}

#[test]
fn a_known_heap_choice_retains_the_result_class() {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let data = b.data(&[7]);
        let raw = b.address_of(data);
        let frame = b.frame(1, Alignment::BYTE);
        let no = b.constant(Class::fixed(1), 0);
        let selected = b.select(no, frame, raw);
        let offset = b.constant(Class::Word, 0);
        let selected = b.binary(Binary::Add, selected, offset);
        let n = b.load(Width::Byte, selected, Offset::Bytes(0));
        let n = b.convert(Class::Word, n);
        b.ret(&[n]);
    });
    let optimized = optimize(&program);
    validate(&optimized).unwrap();
    let body = optimized.function(main).body().unwrap();
    assert!(optimized.walk_within(body).any(|(op, results)| {
        matches!(op, Op::Select { .. }) && optimized.class(results[0]) == OWN
    }));
}

#[test]
fn a_raw_address_keeps_its_lifetime_in_an_expanded_select() {
    let expanded = expand_selects(&frames::chooses_a_view());
    validate(&expanded).unwrap();
}
