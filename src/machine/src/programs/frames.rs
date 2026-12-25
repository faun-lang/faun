//! Programs with frame slots, which are memory that a function reserves in its
//! own frame, writes, lends to a callee and reads back. [`all`] lists each one
//! that returns with its exit status.

use crate::ir::Class::Word;
use crate::ir::{
    Alignment, Binary, Builder, Class, FunctionId, Offset, Program, Relation, Slot, ValueId, Width,
};

/// At least two words on every target that has frame slots.
const BYTES: u32 = 16;

fn slot(b: &mut Builder) -> ValueId {
    slot_of(b, BYTES)
}

fn slot_of(b: &mut Builder, bytes: u32) -> ValueId {
    b.frame(bytes, Alignment::new(4).expect("a power of two"))
}

/// Defines `add(slot, n)`, which adds `n` to the word at `slot`.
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

/// Returns 42: a slot holds 40, and a callee adds 2 to it.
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

/// Returns 123, from the numbers 1, 2 and 3 in two slots. The third number is
/// in the second half of the second slot, at an address computed from the
/// slot's.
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

/// Returns 10 by reserving a slot in each of five rounds.
///
/// Each round writes its count through its own address and reads it through the
/// address from the round before. The sum is only 0 + 1 + 2 + 3 + 4 if every
/// round gets the same slot.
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

/// Returns 15. `sum(n)` keeps `n` in a slot while it calls `sum(n - 1)`, so
/// every call needs a slot of its own.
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

/// Returns 7. `outer` returns the result of `read`, and some targets compile
/// such a call to a jump. `read` uses a slot in the frame of `outer`, so here
/// it has to stay a call.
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

/// Returns 9, like [`returns_what_a_borrower_returns`] but through `forward`.
///
/// The slot is in the frame of `outer`. The call to `read` in `forward` may be
/// a jump, but the call to `forward` in `outer` may not.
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

/// Returns 5, from a slot behind a large one. On some targets it is further
/// from the stack pointer than an instruction's immediate can reach.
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

/// Each arm of a branch fills a slot of its own with the most bytes that fit beside one of
/// before it, which both leave alone: 40 + 1 + 40 + 2.
#[must_use]
pub fn shares_a_slot_between_arms() -> Program {
    let (mut program, main) = Program::new("main");
    let add = declare_add(&mut program);
    let choose = program.declare("choose", &[Word], &[Word]);
    program.define(choose, |b, args| {
        let kept = slot(b);
        let forty = b.constant(Word, 40);
        b.store(Width::Word, kept, Offset::Words(0), forty);
        let large = crate::ir::FRAME_LIMIT - BYTES;
        let arm = |b: &mut Builder, number| {
            let at = slot_of(b, large);
            let zero = b.constant(Word, 0);
            b.store(Width::Word, at, Offset::Words(0), zero);
            let number = b.constant(Word, number);
            b.call(add, &[at, number]);
            let sum = b.load(Width::Word, at, Offset::Words(0));
            b.yield_(&[sum]);
        };
        let sum = b.if_(args[0], &[Word], |b| arm(b, 1), |b| arm(b, 2))[0];
        let kept = b.load(Width::Word, kept, Offset::Words(0));
        let total = b.binary(Binary::Add, kept, sum);
        b.ret(&[total]);
    });
    program.define(main, |b, _| {
        let one = b.constant(Word, 1);
        let zero = b.constant(Word, 0);
        let first = b.call_one(choose, &[one]);
        let second = b.call_one(choose, &[zero]);
        let total = b.binary(Binary::Add, first, second);
        b.ret(&[total]);
    });
    program
}

/// A loop whose rounds take one arm and then the other, each with a slot whose address the
/// loop carries on, so the second must not write where the first did: 7.
#[must_use]
pub fn keeps_a_slot_that_leaves_its_arm() -> Program {
    let (mut program, main) = Program::new("main");
    let own = Class::Frame(Slot::Own);
    program.define(main, |b, _| {
        let before = slot(b);
        let zero = b.constant(Word, 0);
        let one = b.constant(Word, 1);
        b.store(Width::Word, before, Offset::Words(0), zero);
        let held = b.loop_(&[zero, before], &[Word], |b, state| {
            let [round, last] = [state[0], state[1]];
            let arm = |b: &mut Builder, number| {
                let at = slot(b);
                let number = b.constant(Word, number);
                b.store(Width::Word, at, Offset::Words(0), number);
                b.yield_(&[at]);
            };
            let at = b.if_(round, &[own], |b| arm(b, 9), |b| arm(b, 7))[0];
            let first = b.compare(Relation::Equal, round, zero);
            b.exit_unless(first, |b| {
                let held = b.load(Width::Word, last, Offset::Words(0));
                b.break_(&[held]);
            });
            b.continue_(&[one, at]);
        });
        b.ret(&[held[0]]);
    });
    program
}

/// Runs out of stack. `deeper` uses the largest frame allowed and calls itself
/// without end. The target must report it like any other stack overflow.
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

/// Returns every program here that finishes, with its exit status.
#[must_use]
pub fn all() -> [(&'static str, Program, u8); 9] {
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
        (
            "shares a slot between arms",
            shares_a_slot_between_arms(),
            83,
        ),
        (
            "keeps a slot that leaves its arm",
            keeps_a_slot_that_leaves_its_arm(),
            7,
        ),
    ]
}
