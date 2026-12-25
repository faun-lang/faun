//! Programs that select a value without a branch. Each doc comment gives the
//! exit status.

use crate::ir::Class::Word;
use crate::ir::{Alignment, Binary, Builder, Class, Offset, Program, Relation, ValueId, Width};

/// Adds 10 in each round of a loop while the count is below 3, and then 1, for
/// six rounds. Exits with 33.
#[must_use]
pub fn chooses_words() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let zero = b.constant(Word, 0);
        let sum = b.loop_(&[zero, zero], &[Word], |b, carried| {
            let [count, sum] = [carried[0], carried[1]];
            let three = b.constant(Word, 3);
            let early = below(b, count, three);
            let ten = b.constant(Word, 10);
            let one = b.constant(Word, 1);
            let chosen = b.select(early, ten, one);
            let sum = b.binary(Binary::Add, sum, chosen);
            let next = b.binary(Binary::Add, count, one);
            let six = b.constant(Word, 6);
            let more = b.compare(Relation::Less, next, six);
            b.if_(
                more,
                &[],
                |b| b.continue_(&[next, sum]),
                |b| b.break_(&[sum]),
            );
        });
        b.ret(&sum);
    });
    program
}

/// Selects one of two 64-bit numbers with equal low words, and returns its high
/// word. Exits with 2.
#[must_use]
pub fn chooses_wide_numbers() -> Program {
    let (mut program, main) = Program::new("main");
    let wide = Class::fixed(64);
    let pick = program.declare("pick", &[Word], &[Word]);
    program.define(pick, |b, args| {
        let zero = b.constant(Word, 0);
        let none = b.compare(Relation::Equal, args[0], zero);
        let none = b.convert(Class::fixed(1), none);
        let one = b.constant(wide, (1 << 32) | 5);
        let two = b.constant(wide, (2 << 32) | 5);
        let chosen = b.select(none, one, two);
        let high = b.shift(wide, crate::ir::Direction::Down, chosen, 32);
        let high = b.convert(Word, high);
        b.ret(&[high]);
    });
    program.define(main, |b, _| {
        let three = b.constant(Word, 3);
        let high = b.call(pick, &[three]);
        b.ret(&high);
    });
    program
}

/// Selects one of two addresses in the data and loads from it. Exits with 7.
#[must_use]
pub fn chooses_addresses() -> Program {
    let (mut program, main) = Program::new("main");
    let five = program.intern(&[5]);
    let seven = program.intern(&[7]);
    let read = program.declare("read", &[Word], &[Word]);
    program.define(read, |b, args| {
        let four = b.constant(Word, 4);
        let low = below(b, args[0], four);
        let (five, seven) = (b.address_of(five), b.address_of(seven));
        let chosen = b.select(low, five, seven);
        let read = b.load(Width::Byte, chosen, Offset::Bytes(0));
        b.ret(&[read]);
    });
    program.define(main, |b, _| {
        let nine = b.constant(Word, 9);
        let read = b.call(read, &[nine]);
        b.ret(&read);
    });
    program
}

/// Selects one of two frame slots, writes 20 to it, and adds up both. The other
/// slot holds 1, so this exits with 21.
#[must_use]
pub fn chooses_frame_slots() -> Program {
    let (mut program, main) = Program::new("main");
    let write = program.declare("write", &[Word], &[Word]);
    program.define(write, |b, args| {
        let slot = |b: &mut Builder| b.frame(8, Alignment::BYTE);
        let (first, second) = (slot(b), slot(b));
        let one = b.constant(Word, 1);
        let two = b.constant(Word, 2);
        for at in [first, second] {
            b.store(Width::Bits32, at, Offset::Bytes(0), one);
        }
        let low = below(b, args[0], two);
        let chosen = b.select(low, first, second);
        let twenty = b.constant(Word, 20);
        b.store(Width::Bits32, chosen, Offset::Bytes(0), twenty);
        let [a, b_] = [first, second].map(|at| b.load(Width::Bits32, at, Offset::Bytes(0)));
        let sum = b.binary(Binary::Add, a, b_);
        b.ret(&[sum]);
    });
    program.define(main, |b, _| {
        let five = b.constant(Word, 5);
        let sum = b.call(write, &[five]);
        b.ret(&sum);
    });
    program
}

/// Compares two values, in the one-bit class that a select reads.
fn below(b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
    let less = b.compare(Relation::Less, left, right);
    b.convert(Class::fixed(1), less)
}

/// The programs that every target runs, with their exit statuses.
#[must_use]
pub fn narrow() -> [(&'static str, Program, u8); 2] {
    [
        ("chooses words", chooses_words(), 33),
        ("chooses addresses", chooses_addresses(), 7),
    ]
}

/// All programs. The ones not in [`narrow`] need a target that selects without
/// a branch.
#[must_use]
pub fn all() -> [(&'static str, Program, u8); 4] {
    let [words, addresses] = narrow();
    [
        words,
        addresses,
        ("chooses wide numbers", chooses_wide_numbers(), 2),
        ("chooses frame slots", chooses_frame_slots(), 21),
    ]
}
