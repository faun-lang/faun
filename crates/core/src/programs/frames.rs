//! Frame slots: memory a function reserves in its own frame, written,
//! lent to a callee and read back. Each program exits with the status its
//! name gives.

use crate::ir::Class::Word;
use crate::ir::{
    Alignment, Binary, Builder, Class, FunctionId, Offset, Program, Relation, Slot, ValueId, Width,
};

/// Two words on every target that has frame slots.
const BYTES: u32 = 16;

fn slot(b: &mut Builder) -> ValueId {
    b.frame(BYTES, Alignment::new(4).expect("a power of two"))
}

/// `add(slot, n)` adds `n` to the word at `slot`.
fn declare_add(program: &mut Program) -> FunctionId {
    let add = program.declare("add", &[Class::Frame(Slot::Borrowed), Word], &[]);
    program.define(add, |b, args| {
        let held = b.load(Width::Word, args[0], Offset::Words(0));
        let sum = b.binary(Binary::Add, held, args[1]);
        b.store(Width::Word, args[0], Offset::Words(0), sum);
        b.ret(&[]);
    });
    add
}

/// A slot holding 40, lent to a callee that adds 2 to it: 42.
#[must_use]
pub fn lends_a_slot() -> Program {
    let (mut program, main) = Program::new("main");
    let add = declare_add(&mut program);
    program.define(main, |b, _| {
        let at = slot(b);
        let forty = b.constant(Word, 40);
        b.store(Width::Word, at, Offset::Words(0), forty);
        let two = b.constant(Word, 2);
        b.call(add, &[at, two]);
        let sum = b.load(Width::Word, at, Offset::Words(0));
        b.ret(&[sum]);
    });
    program
}

/// Two slots of one function, and the second word of one reached by moving
/// its address: 1, 2 and 3 read back as 123.
#[must_use]
pub fn keeps_slots_apart() -> Program {
    let (mut program, main) = Program::new("main");
    let add = declare_add(&mut program);
    program.define(main, |b, _| {
        let first = slot(b);
        let second = slot(b);
        let word = b.constant(Word, u64::from(BYTES / 2));
        let later = b.binary(Binary::Add, second, word);
        for (at, number) in [(first, 1), (second, 2), (later, 3)] {
            let number = b.constant(Word, number);
            b.store(Width::Word, at, Offset::Bytes(0), number);
        }
        let zero = b.constant(Word, 0);
        b.call(add, &[later, zero]);
        let [one, two, three] =
            [first, second, later].map(|at| b.load(Width::Word, at, Offset::Bytes(0)));
        let hundred = b.constant(Word, 100);
        let ten = b.constant(Word, 10);
        let hundreds = b.binary(Binary::Mul, one, hundred);
        let tens = b.binary(Binary::Mul, two, ten);
        let sum = b.binary(Binary::Add, hundreds, tens);
        let all = b.binary(Binary::Add, sum, three);
        b.ret(&[all]);
    });
    program
}

/// A slot reserved in each of five rounds of a loop: 10.
///
/// Each round writes its count through the address it reserved and reads it
/// through the one the round before reserved, so the sum is 1 + 2 + 3 + 4
/// only where every round's slot is the same.
#[must_use]
pub fn reuses_a_slot_in_a_loop() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let before = slot(b);
        let zero = b.constant(Word, 0);
        b.store(Width::Word, before, Offset::Words(0), zero);
        let sum = b.loop_(&[zero, zero, before], &[Word], |b, carried| {
            let [count, sum, previous] = [carried[0], carried[1], carried[2]];
            let at = slot(b);
            b.store(Width::Word, at, Offset::Words(0), count);
            let read = b.load(Width::Word, previous, Offset::Words(0));
            let sum = b.binary(Binary::Add, sum, read);
            let one = b.constant(Word, 1);
            let next = b.binary(Binary::Add, count, one);
            let five = b.constant(Word, 5);
            let more = b.compare(Relation::Less, next, five);
            b.if_(
                more,
                &[],
                |b| b.continue_(&[next, sum, at]),
                |b| b.break_(&[sum]),
            );
        });
        b.ret(&sum);
    });
    program
}

/// `sum(n)` keeps `n` in a slot across its call of `sum(n - 1)`, so every
/// activation needs its own: 1 + 2 + 3 + 4 + 5 = 15.
#[must_use]
pub fn keeps_a_slot_across_recursion() -> Program {
    let (mut program, main) = Program::new("main");
    let sum = program.declare("sum", &[Word], &[Word]);
    program.define(sum, |b, args| {
        let at = slot(b);
        b.store(Width::Word, at, Offset::Words(1), args[0]);
        let zero = b.constant(Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let rest = b.if_(
            done,
            &[Word],
            |b| {
                let zero = b.constant(Word, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let one = b.constant(Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let rest = b.call_one(sum, &[less]);
                b.yield_(&[rest]);
            },
        );
        let kept = b.load(Width::Word, at, Offset::Words(1));
        let total = b.binary(Binary::Add, rest[0], kept);
        b.ret(&[total]);
    });
    program.define(main, |b, _| {
        let five = b.constant(Word, 5);
        let total = b.call(sum, &[five]);
        b.ret(&total);
    });
    program
}

/// `outer` returns what `read` returns, where a call whose result is
/// returned is a jump on some targets. `read` reads `outer`'s own slot, so
/// that call must stay a call, and the slot hold 7.
#[must_use]
pub fn returns_what_a_borrower_returns() -> Program {
    let (mut program, main) = Program::new("main");
    let read = program.declare("read", &[Class::Frame(Slot::Borrowed)], &[Word]);
    program.define(read, |b, args| {
        let held = b.load(Width::Word, args[0], Offset::Words(0));
        b.ret(&[held]);
    });
    let outer = program.declare("outer", &[Word], &[Word]);
    program.define(outer, |b, args| {
        let at = slot(b);
        b.store(Width::Word, at, Offset::Words(0), args[0]);
        let held = b.call(read, &[at]);
        b.ret(&held);
    });
    program.define(main, |b, _| {
        let seven = b.constant(Word, 7);
        let held = b.call(outer, &[seven]);
        b.ret(&held);
    });
    program
}

/// As [`returns_what_a_borrower_returns`], through `forward`: 9.
///
/// The slot lies in `outer`'s frame, so `forward`'s call of `read` may be a
/// jump, and `outer`'s call of `forward` may not.
#[must_use]
pub fn passes_on_a_borrowed_slot() -> Program {
    let (mut program, main) = Program::new("main");
    let read = program.declare("read", &[Class::Frame(Slot::Borrowed)], &[Word]);
    program.define(read, |b, args| {
        let held = b.load(Width::Word, args[0], Offset::Words(0));
        b.ret(&[held]);
    });
    let forward = program.declare("forward", &[Class::Frame(Slot::Borrowed)], &[Word]);
    program.define(forward, |b, args| {
        let held = b.call(read, &[args[0]]);
        b.ret(&held);
    });
    let outer = program.declare("outer", &[Word], &[Word]);
    program.define(outer, |b, args| {
        let at = slot(b);
        b.store(Width::Word, at, Offset::Words(0), args[0]);
        let held = b.call(forward, &[at]);
        b.ret(&held);
    });
    program.define(main, |b, _| {
        let nine = b.constant(Word, 9);
        let held = b.call(outer, &[nine]);
        b.ret(&held);
    });
    program
}

/// A slot past a large one, further from the stack pointer than an
/// instruction's immediate reaches on some targets, lent and read back: 5.
#[must_use]
pub fn reaches_a_far_slot() -> Program {
    let (mut program, main) = Program::new("main");
    let add = declare_add(&mut program);
    program.define(main, |b, _| {
        b.frame(crate::ir::FRAME_LIMIT / 2, Alignment::BYTE);
        let at = slot(b);
        let two = b.constant(Word, 2);
        b.store(Width::Word, at, Offset::Words(0), two);
        let three = b.constant(Word, 3);
        b.call(add, &[at, three]);
        let sum = b.load(Width::Word, at, Offset::Words(0));
        b.ret(&[sum]);
    });
    program
}

/// `deeper` keeps the most bytes of slots a frame may have and calls itself
/// without end, so the stack runs out: a target reports it as it reports any
/// deep stack.
#[must_use]
pub fn recurses_without_end() -> Program {
    let (mut program, main) = Program::new("main");
    let deeper = program.declare("deeper", &[Word], &[Word]);
    program.define(deeper, |b, args| {
        let at = b.frame(crate::ir::FRAME_LIMIT, Alignment::BYTE);
        b.store(Width::Word, at, Offset::Words(0), args[0]);
        let one = b.constant(Word, 1);
        let next = b.binary(Binary::Add, args[0], one);
        let rest = b.call_one(deeper, &[next]);
        let kept = b.load(Width::Word, at, Offset::Words(0));
        let total = b.binary(Binary::Add, kept, rest);
        b.ret(&[total]);
    });
    program.define(main, |b, _| {
        let zero = b.constant(Word, 0);
        let total = b.call(deeper, &[zero]);
        b.ret(&total);
    });
    program
}

/// A view selected between a stack slot and static bytes: 11 + 31.
#[must_use]
pub fn chooses_a_view() -> Program {
    let (mut program, main) = Program::new("main");
    let read = program.declare("read", &[Class::Frame(Slot::Borrowed)], &[Word]);
    program.define(read, |b, args| {
        let byte = b.load(Width::Byte, args[0], Offset::Bytes(0));
        let byte = b.convert(Word, byte);
        b.ret(&[byte]);
    });
    let choose = program.declare("choose", &[Class::fixed(1)], &[Word]);
    program.define(choose, |b, args| {
        let frame = slot(b);
        let eleven = b.constant(Word, 11);
        b.store(Width::Byte, frame, Offset::Bytes(0), eleven);
        let data = b.data(&[31]);
        let image = b.address_of(data);
        let view = b.select(args[0], frame, image);
        let result = b.call_one(read, &[view]);
        b.ret(&[result]);
    });
    program.define(main, |b, _| {
        let yes = b.constant(Class::fixed(1), 1);
        let no = b.constant(Class::fixed(1), 0);
        let from_frame = b.call_one(choose, &[yes]);
        let from_image = b.call_one(choose, &[no]);
        let sum = b.binary(Binary::Add, from_frame, from_image);
        b.ret(&[sum]);
    });
    program
}

/// Every program here, with the status it exits with.
#[must_use]
pub fn all() -> [(&'static str, Program, u8); 7] {
    [
        ("lends a slot", lends_a_slot(), 42),
        ("keeps slots apart", keeps_slots_apart(), 123),
        ("reuses a slot in a loop", reuses_a_slot_in_a_loop(), 10),
        (
            "keeps a slot across recursion",
            keeps_a_slot_across_recursion(),
            15,
        ),
        (
            "returns what a borrower returns",
            returns_what_a_borrower_returns(),
            7,
        ),
        ("passes on a borrowed slot", passes_on_a_borrowed_slot(), 9),
        ("reaches a far slot", reaches_a_far_slot(), 5),
    ]
}
