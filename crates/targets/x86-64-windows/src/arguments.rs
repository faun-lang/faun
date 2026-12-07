//! Splits a Windows command line into arguments.
//!
//! Windows passes a program one string of UTF-16, and each program splits it.
//! This follows the rules of Microsoft's C runtime, which a program that
//! starts another quotes for:
//!
//! - Spaces and tabs separate arguments, except between quotes.
//! - Backslashes are themselves, except before a quote. There, each pair is
//!   one backslash, and one left over makes the quote itself a character.
//! - Between quotes, two quotes are one, and the quotes go on.
//! - In the first argument, the program's own name, a backslash is always
//!   itself.

use faun_core::ir::{
    Binary, Builder, Class, Direction, FunctionId, Offset, Program, Relation, ValueId, Width,
};

const W: Class = Class::Word;
const A: Class = Class::Address;

const TAB: u64 = 9;
const SPACE: u64 = 32;
const QUOTE: u64 = 34;
const BACKSLASH: u64 = 92;

/// Where the splitting is: between arguments, in one, or between its quotes.
const BETWEEN: u64 = 0;
const INSIDE: u64 = 1;
const QUOTED: u64 = 2;

/// Defines `split(command, addresses, text) -> count`.
///
/// It writes each argument as UTF-8 that ends with a zero byte to `text`, and
/// its address to `addresses`. An unpaired surrogate, which a file's name may
/// hold, is written as if it were a character.
pub(crate) fn define(program: &mut Program) -> FunctionId {
    let write = define_write(program);
    let split = program.declare("arguments.split", &[A, A, A], &[W]);
    program.mark_cold(split);
    program.define(split, |b, args| {
        let [command, addresses, text] = [args[0], args[1], args[2]];
        let none = number(b, 0);
        let between = number(b, BETWEEN);
        let state = [command, text, none, between];
        let count = b.loop_(&state, &[W], |b, state| {
            let at = At {
                source: state[0],
                text: state[1],
                count: state[2],
                mode: state[3],
            };
            step(b, at, addresses, write);
        });
        b.ret(&[count[0]]);
    });
    split
}

#[derive(Clone, Copy)]
struct At {
    source: ValueId,
    text: ValueId,
    count: ValueId,
    mode: ValueId,
}

impl At {
    fn go_on(self, b: &mut Builder<'_>) {
        b.continue_(&[self.source, self.text, self.count, self.mode]);
    }
}

fn step(b: &mut Builder<'_>, at: At, addresses: ValueId, write: FunctionId) {
    let unit = b.load(Width::Bits16, at.source, Offset::Bytes(0));
    let unit = b.convert(W, unit);
    let is_between = is(b, at.mode, BETWEEN);
    let is_end = is(b, unit, 0);
    b.exit_if(is_end, |b| {
        b.unless(is_between, |b| {
            let zero = b.constant(Class::fixed(8), 0);
            b.store(Width::Byte, at.text, Offset::Bytes(0), zero);
        });
        b.break_(&[at.count]);
    });
    let is_blank = {
        let space = is(b, unit, SPACE);
        let tab = is(b, unit, TAB);
        b.binary(Binary::Or, space, tab)
    };
    b.exit_if(is_between, |b| {
        b.exit_if(is_blank, |b| {
            let source = plus(b, at.source, 2);
            At { source, ..at }.go_on(b);
        });
        start_argument(b, at, addresses);
    });
    let is_inside = is(b, at.mode, INSIDE);
    let ends = b.binary(Binary::And, is_blank, is_inside);
    b.exit_if(ends, |b| end_argument(b, at));
    let is_name = is(b, at.count, 1);
    let is_quote = is(b, unit, QUOTE);
    b.exit_if(is_quote, |b| quote(b, at, is_name));
    let is_backslash = is(b, unit, BACKSLASH);
    let is_special = b.compare(Relation::Less, is_name, is_backslash);
    b.exit_if(is_special, |b| backslashes(b, at));
    let moved = b.call(write, &[at.source, at.text]);
    At {
        source: moved[0],
        text: moved[1],
        ..at
    }
    .go_on(b);
}

fn start_argument(b: &mut Builder<'_>, at: At, addresses: ValueId) {
    let offset = b.shift(W, Direction::Up, at.count, 3);
    let slot = offset_by(b, addresses, offset);
    let start = b.convert(W, at.text);
    b.store(Width::Word, slot, Offset::Bytes(0), start);
    let count = add(b, at.count, 1);
    let mode = number(b, INSIDE);
    At { count, mode, ..at }.go_on(b);
}

fn end_argument(b: &mut Builder<'_>, at: At) {
    let text = write_byte(b, at.text, 0);
    let source = plus(b, at.source, 2);
    let mode = number(b, BETWEEN);
    let count = at.count;
    At {
        source,
        text,
        count,
        mode,
    }
    .go_on(b);
}

fn quote(b: &mut Builder<'_>, at: At, is_name: ValueId) {
    let next = b.load(Width::Bits16, at.source, Offset::Bytes(2));
    let next = b.convert(W, next);
    let is_pair = is(b, next, QUOTE);
    let is_quoted = is(b, at.mode, QUOTED);
    let is_pair = b.binary(Binary::And, is_pair, is_quoted);
    let is_one = b.compare(Relation::Less, is_name, is_pair);
    b.exit_if(is_one, |b| {
        let text = write_byte(b, at.text, QUOTE);
        let source = plus(b, at.source, 4);
        At { source, text, ..at }.go_on(b);
    });
    let both = number(b, INSIDE + QUOTED);
    let mode = b.binary(Binary::Sub, both, at.mode);
    let source = plus(b, at.source, 2);
    At { source, mode, ..at }.go_on(b);
}

fn backslashes(b: &mut Builder<'_>, at: At) {
    let none = number(b, 0);
    let run = b.loop_(&[at.source, none], &[A, W, W], |b, state| {
        let unit = b.load(Width::Bits16, state[0], Offset::Bytes(0));
        let unit = b.convert(W, unit);
        let is_backslash = is(b, unit, BACKSLASH);
        b.exit_unless(is_backslash, |b| b.break_(&[state[0], state[1], unit]));
        let next = plus(b, state[0], 2);
        let count = add(b, state[1], 1);
        b.continue_(&[next, count]);
    });
    let [end, length, unit] = [run[0], run[1], run[2]];
    let before_quote = is(b, unit, QUOTE);
    let written = b.if_(
        before_quote,
        &[W],
        |b| {
            let half = b.shift(W, Direction::Down, length, 1);
            b.yield_(&[half]);
        },
        |b| b.yield_(&[length]),
    )[0];
    let text = write_backslashes(b, at.text, written);
    let one = number(b, 1);
    let odd = b.binary(Binary::And, length, one);
    let is_character = b.binary(Binary::And, odd, before_quote);
    b.exit_if(is_character, |b| {
        let text = write_byte(b, text, QUOTE);
        let source = plus(b, end, 2);
        At { source, text, ..at }.go_on(b);
    });
    At {
        source: end,
        text,
        ..at
    }
    .go_on(b);
}

fn write_backslashes(b: &mut Builder<'_>, text: ValueId, count: ValueId) -> ValueId {
    b.loop_(&[text, count], &[A], |b, state| {
        let is_done = is(b, state[1], 0);
        b.exit_if(is_done, |b| b.break_(&[state[0]]));
        let text = write_byte(b, state[0], BACKSLASH);
        let one = number(b, 1);
        let left = b.binary(Binary::Sub, state[1], one);
        b.continue_(&[text, left]);
    })[0]
}

/// Defines `write(source, text) -> (source, text)`, which moves one character
/// from UTF-16 to UTF-8.
fn define_write(program: &mut Program) -> FunctionId {
    let write = program.declare("arguments.write", &[A, A], &[A, A]);
    program.mark_cold(write);
    program.define(write, |b, args| {
        let [source, text] = [args[0], args[1]];
        let first = b.load(Width::Bits16, source, Offset::Bytes(0));
        let first = b.convert(W, first);
        let second = b.load(Width::Bits16, source, Offset::Bytes(2));
        let second = b.convert(W, second);
        let is_high = is_surrogate(b, first, 0xD800);
        let is_low = is_surrogate(b, second, 0xDC00);
        let is_pair = b.binary(Binary::And, is_high, is_low);
        b.exit_if(is_pair, |b| {
            let high = bits(b, first, 0, 0x3FF);
            let high = b.shift(W, Direction::Up, high, 10);
            let low = bits(b, second, 0, 0x3FF);
            let offset = b.binary(Binary::Or, high, low);
            let point = add(b, offset, 0x1_0000);
            let text = write_points(
                b,
                text,
                point,
                &[(18, 0xF0), (12, 0x80), (6, 0x80), (0, 0x80)],
            );
            let source = plus(b, source, 4);
            b.ret(&[source, text]);
        });
        let source = plus(b, source, 2);
        for (limit, parts) in [(0x80, &[(0, 0)][..]), (0x800, &[(6, 0xC0), (0, 0x80)])] {
            let limit = number(b, limit);
            let is_short = b.compare(Relation::Less, first, limit);
            b.exit_if(is_short, |b| {
                let text = write_points(b, text, first, parts);
                b.ret(&[source, text]);
            });
        }
        let text = write_points(b, text, first, &[(12, 0xE0), (6, 0x80), (0, 0x80)]);
        b.ret(&[source, text]);
    });
    write
}

/// Writes a byte for each part: the bits of `point` above a distance, under a
/// marker.
fn write_points(
    b: &mut Builder<'_>,
    mut text: ValueId,
    point: ValueId,
    parts: &[(u16, u64)],
) -> ValueId {
    for &(distance, marker) in parts {
        let mask = if marker == 0 { 0x7F } else { 0x3F };
        let value = bits(b, point, distance, mask);
        let marker = number(b, marker);
        let value = b.binary(Binary::Or, value, marker);
        let value = b.convert(Class::fixed(8), value);
        b.store(Width::Byte, text, Offset::Bytes(0), value);
        text = plus(b, text, 1);
    }
    text
}

fn bits(b: &mut Builder<'_>, value: ValueId, distance: u16, mask: u64) -> ValueId {
    let value = if distance == 0 {
        value
    } else {
        b.shift(W, Direction::Down, value, distance)
    };
    let mask = number(b, mask);
    b.binary(Binary::And, value, mask)
}

fn is_surrogate(b: &mut Builder<'_>, unit: ValueId, first: u64) -> ValueId {
    let mask = number(b, 0xFC00);
    let kind = b.binary(Binary::And, unit, mask);
    is(b, kind, first)
}

fn write_byte(b: &mut Builder<'_>, text: ValueId, byte: u64) -> ValueId {
    let byte = b.constant(Class::fixed(8), byte);
    b.store(Width::Byte, text, Offset::Bytes(0), byte);
    plus(b, text, 1)
}

fn number(b: &mut Builder<'_>, value: u64) -> ValueId {
    b.constant(W, value)
}

fn is(b: &mut Builder<'_>, value: ValueId, expected: u64) -> ValueId {
    let expected = number(b, expected);
    b.compare(Relation::Equal, value, expected)
}

fn add(b: &mut Builder<'_>, value: ValueId, more: u64) -> ValueId {
    let more = number(b, more);
    b.binary(Binary::Add, value, more)
}

fn plus(b: &mut Builder<'_>, address: ValueId, bytes: u64) -> ValueId {
    let bytes = number(b, bytes);
    offset_by(b, address, bytes)
}

fn offset_by(b: &mut Builder<'_>, address: ValueId, offset: ValueId) -> ValueId {
    let base = b.convert(W, address);
    let sum = b.binary(Binary::Add, base, offset);
    b.convert(A, sum)
}
