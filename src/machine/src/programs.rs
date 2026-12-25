//! Programs at the tier a target reads, for the things a language cannot
//! say yet.
//!
//! Faun programs in `src/machine/tests/support/` are what somebody wrote,
//! and everything in one of those is something the language has a spelling
//! for. These are the rest: the heap, a global counted in place, a byte
//! stored and read back, an arm that leaves. A target has to lay all of it out whether or not anything
//! above can ask for it.
//!
//! The programs are the same for every target.

#[path = "programs/abi.rs"]
pub mod abi;
#[path = "programs/arithmetic.rs"]
pub mod arithmetic;
#[path = "programs/blocks.rs"]
pub mod blocks;
#[path = "programs/comparisons.rs"]
pub mod comparisons;
#[path = "programs/control.rs"]
pub mod control;
#[path = "programs/external.rs"]
pub mod external;
#[path = "programs/frames.rs"]
pub mod frames;
#[path = "programs/selects.rs"]
pub mod selects;
#[path = "programs/tails.rs"]
pub mod tails;

use crate::ir::Class::Word;
use crate::ir::{
    Binary, Builder, Class, FunctionId, Offset, Program, Relation, Returns, TypeId, ValueId, Width,
};
use crate::targets::{Accepted, SymbolTable, Target};
use barb::constructor;
use barb::parameter;

const MESSAGE: &[u8] = b"Hello, World!\n";

/// The type of every cell a test builds by hand.
pub const CELLS: TypeId = TypeId(0);

/// The type of every buffer a test builds by hand.
pub const BUFFERS: TypeId = TypeId(1);

/// The image of `program`, without preparing it first.
///
/// # Panics
/// If `target` rejects the program or it is too large.
#[must_use]
pub fn image(target: &dyn Target, program: &Program) -> Vec<u8> {
    Accepted::by(target, program.clone())
        .expect("a program the target accepts")
        .emit(SymbolTable::Omitted)
        .expect("a program that fits the target")
}

/// A program of an entry named `entry`, whose cells are of [`CELLS`] and
/// whose buffers are of [`BUFFERS`].
#[must_use]
pub fn program(entry: &str) -> (Program, FunctionId) {
    program_with_params(entry, &[])
}

/// [`program`], with an entry taking `params`.
///
/// # Panics
/// Never: a new program has no types before these.
#[must_use]
pub fn program_with_params(entry: &str, params: &[(&str, Class)]) -> (Program, FunctionId) {
    let (mut program, entry) = Program::new_with_params(entry, params);
    assert_eq!(
        program.declare_type("Cells", crate::ir::Holds::Cells),
        CELLS
    );
    assert_eq!(
        program.declare_type(
            "List(Cells)",
            crate::ir::Holds::Elements(crate::ir::ListForm::Slice)
        ),
        BUFFERS
    );
    (program, entry)
}

/// Declare the target's `write!`: a descriptor, and an address and a length.
pub fn declare_write(program: &mut Program) -> FunctionId {
    program.external(
        "write!",
        &[Word, Class::Address, Word],
        Returns::Values(&[Word]),
    )
}

/// Write to standard output.
pub fn write_out(b: &mut Builder, write: FunctionId, address: ValueId, length: ValueId) {
    let output = b.constant(Word, 1);
    b.call(write, &[output, address, length]);
}

/// Declare the target's count of arguments, which no compiler can predict.
pub fn declare_argument_count(program: &mut Program) -> FunctionId {
    program.external("argument_count!", &[], Returns::Values(&[Word]))
}

#[must_use]
pub fn hello_world() -> Program {
    let (mut program, main) = Program::new("main");
    let message = program.intern(MESSAGE);
    let write = declare_write(&mut program);

    program.define(main, |b, _| {
        let buf = b.address_of(message);
        let len = b.data_len(message);
        write_out(b, write, buf, len);

        let status = b.constant(Word, 0);
        b.ret(&[status]);
    });

    program
}

/// `2 + 2`, written in barb.
///
/// `Nat` is the inductive type it is, so addition recurses on its second
/// argument and the literal is a known value. Nothing here says a number is
/// a word; the machine tier decides that when it lowers this.
///
/// # Panics
/// If the fixture's declarations do not describe a natural-number type.
#[must_use]
pub fn two_and_two_in_barb() -> barb::Program {
    let mut program = barb::Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );

    let add = program.declare("add", &[nat, nat], nat);
    program.define(add, |b, args| {
        let (left, right) = (args[0], args[1]);
        b.match_(right, nat, |b, ctor, fields| match fields {
            [] => left,
            [k] => {
                let rest = b.call(add, &[left, *k]);
                b.con(ctor, &[rest])
            }
            _ => unreachable!("Nat takes at most one field"),
        })
    });

    let two = program
        .intern_number(nat, 2)
        .expect("the declared natural shape");
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let value = b.known(two);
        b.call(add, &[value, value])
    });
    program.set_entry(main);
    program
}

/// A function answering a number from one arm and leaving from the other.
///
/// Barb can say this and Faun cannot: `pick!(n)` exits with 1 at zero and
/// answers `n - 1` otherwise, and `main!` exits with one more than what it
/// answered. Picking zero leaves from inside `pick!`.
///
/// # Panics
/// If the fixture's declarations do not describe the shapes it builds.
#[must_use]
pub fn match_with_exit(select_exit: bool) -> barb::Program {
    let mut program = barb::Program::default();
    let host = program.declare_type("Host");
    program.define_type(host, &[constructor("Host", &[])]);
    let never = program.declare_type("Never");
    program.define_type(never, &[]);
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let (zero, succ) = (program.ctor_at(nat, 0), program.ctor_at(nat, 1));
    let exit = program.declare("exit!", &[host, nat], never);
    let one = program.intern_number(nat, 1).expect("a natural");
    let which = program
        .intern_number(nat, if select_exit { 0 } else { 2 })
        .expect("a natural");

    let pick = program.declare_named(
        "pick!",
        &[parameter("host", host), parameter("n", nat)],
        nat,
    );
    program.define(pick, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                let one = b.known(one);
                b.call(exit, &[args[0], one])
            } else {
                fields[0]
            }
        })
    });
    let main = program.declare_named("main!", &[parameter("host", host)], never);
    program.define(main, |b, args| {
        let which = b.known(which);
        let picked = b.call(pick, &[args[0], which]);
        let status = b.con(succ, &[picked]);
        b.call(exit, &[args[0], status])
    });
    program.set_entry(main);
    program
}

/// An arm too long to reach over with a byte of displacement.
///
/// Which is the one
/// thing that makes a layout take more than a guess and a confirmation.
/// Which arm is long decides which branch cannot reach: the one jumping
/// over it to the join, or the one testing the condition.
///
/// The long arm is the arm that runs, so the result is `steps` either way
/// and a branch landing anywhere else answers something else.
#[must_use]
pub fn a_branch_over_a_long_arm(steps: u64, first: bool) -> Program {
    fn counts(b: &mut Builder, steps: u64) {
        let mut total = b.constant(Word, 0);
        for _ in 0..steps {
            let one = b.constant(Word, 1);
            total = b.binary(Binary::Add, total, one);
        }
        b.yield_(&[total]);
    }
    fn nothing(b: &mut Builder) {
        let zero = b.constant(Word, 0);
        b.yield_(&[zero]);
    }

    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        // Evaluated rather than written, so no target folds the branch away
        // and lays the arms out as one run.
        let zero = b.constant(Word, 0);
        let flag = b.constant(Word, u64::from(!first));
        let is_zero = b.compare(Relation::Equal, zero, flag);
        let result = if first {
            b.if_(is_zero, &[Word], |b| counts(b, steps), nothing)
        } else {
            b.if_(is_zero, &[Word], nothing, |b| counts(b, steps))
        };
        b.ret(&result);
    });
    program
}

/// A condition that is not the comparison just made: a flag read back out
/// of storage, which a target has to test for itself.
#[must_use]
pub fn branches_on_a_flag_it_read() -> Program {
    let (mut program, main) = Program::new("main");
    let flag = program.global(&[1, 0, 0, 0, 0, 0, 0, 0]);

    program.define(main, |b, _| {
        let at = b.address_of(flag);
        let flag = b.load(Width::Word, at, Offset::Words(0));
        let result = b.if_(
            flag,
            &[Word],
            |b| {
                let value = b.constant(Word, 7);
                b.yield_(&[value]);
            },
            |b| {
                let value = b.constant(Word, 9);
                b.yield_(&[value]);
            },
        );
        b.ret(&result);
    });
    program
}

/// "hi\n" again, with the length evaluated as well as the bytes.
///
/// Neither of the routine's arguments is then a constant a target can lay
/// down.
///
/// # Panics
///
/// If the message outgrew what a word on the smallest target holds.
#[must_use]
pub fn writes_computed_length() -> Program {
    let (mut program, main) = Program::new("main");
    let page = program.global(&[0; 8]);
    let write = declare_write(&mut program);

    program.define(main, |b, _| {
        let page = b.address_of(page);
        for (index, byte) in b"hi\n".iter().copied().enumerate() {
            let value = b.constant(Word, u64::from(byte));
            let offset = Offset::Bytes(i32::try_from(index).expect("a short greeting"));
            b.store(Width::Byte, page, offset, value);
        }

        let one = b.constant(Word, 1);
        let two = b.constant(Word, 2);
        let length = b.binary(Binary::Add, one, two);
        write_out(b, write, page, length);
        let status = b.constant(Word, 0);
        b.ret(&[status]);
    });
    program
}

/// A loop carrying a total that nothing in the body itself reads.
///
/// Both the
/// arm that leaves with it and the arm that adds to it are inside the `if`,
/// so whether it is still wanted is a question about the arms.
#[must_use]
pub fn carries_a_total_into_an_arm(times: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let start = b.constant(Word, times);
        let total = b.constant(Word, 0);
        let result = b.loop_(&[start, total], &[Word], |b, params| {
            let (n, total) = (params[0], params[1]);
            let zero = b.constant(Word, 0);
            let done = b.compare(Relation::Equal, n, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[total]),
                |b| {
                    let one = b.constant(Word, 1);
                    let next = b.binary(Binary::Sub, n, one);
                    let more = b.binary(Binary::Add, total, one);
                    b.continue_(&[next, more]);
                },
            );
        });
        b.ret(&result);
    });
    program
}

/// The countdown again, with the step evaluated in the body.
///
/// Rather than in
/// the arm that iterates. Nothing in the body reads it -- the `if` sits
/// between the step and the `continue` carrying it -- so whether the step
/// may be left until last is a question about what the arms read.
#[must_use]
pub fn counts_down_before_it_branches(times: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let tick = program.intern(b"tick\n".as_slice());
    let write = declare_write(&mut program);

    program.define(main, |b, _| {
        let start = b.constant(Word, times);
        b.loop_(&[start], &[], |b, params| {
            let n = params[0];
            let one = b.constant(Word, 1);
            let next = b.binary(Binary::Sub, n, one);
            let zero = b.constant(Word, 0);
            let done = b.compare(Relation::Equal, n, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[]),
                |b| {
                    let buf = b.address_of(tick);
                    let len = b.constant(Word, 5);
                    write_out(b, write, buf, len);
                    b.yield_(&[]);
                },
            );
            b.continue_(&[next]);
        });

        let status = b.constant(Word, 0);
        b.ret(&[status]);
    });
    program
}

/// An entry that returns zero rather than leaving through the exit
/// routine.
///
/// Not the smallest program: `exit!(Zero)` is, and is what the ladder
/// measures. This is the same answer reached the other way, kept because on
/// a target where returning and leaving are the same thing it has to compile
/// to the same module, and on one where they are not it is the floor of the
/// returning shape.
#[must_use]
pub fn empty() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let status = b.constant(Word, 0);
        b.ret(&[status]);
    });
    program
}

#[must_use]
pub fn two_and_two() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let two = b.constant(Word, 2);
        let sum = b.binary(Binary::Add, two, two);
        b.ret(&[sum]);
    });
    program
}

/// `main` calls `double(21)` and exits with it. The point is the call, so
/// the result is the exit status rather than anything printed.
#[must_use]
pub fn calls_a_function() -> Program {
    let (mut program, main) = Program::new("main");
    let double = program.declare("double", &[Word], &[Word]);
    program.define(double, |b, params| {
        let n = params[0];
        let doubled = b.binary(Binary::Add, n, n);
        b.ret(&[doubled]);
    });

    program.define(main, |b, _| {
        let twenty_one = b.constant(Word, 21);
        let result = b.call(double, &[twenty_one]);
        b.ret(&result);
    });
    program
}

/// `sum(n)` recurses, so the call graph has a cycle and the callee needs a
/// frame that survives its own recursive call. 1 + 2 + 3 = 6.
#[must_use]
pub fn recurses() -> Program {
    let (mut program, main) = Program::new("main");
    let sum = program.declare("sum", &[Word], &[Word]);
    program.define(sum, |b, params| {
        let n = params[0];
        let zero = b.constant(Word, 0);
        let done = b.compare(Relation::Equal, n, zero);
        let result = b.if_(
            done,
            &[Word],
            |b| {
                let zero = b.constant(Word, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let one = b.constant(Word, 1);
                let less = b.binary(Binary::Sub, n, one);
                let rest = b.call(sum, &[less]);
                let total = b.binary(Binary::Add, n, rest[0]);
                b.yield_(&[total]);
            },
        );
        b.ret(&result);
    });

    program.define(main, |b, _| {
        let three = b.constant(Word, 3);
        let result = b.call(sum, &[three]);
        b.ret(&result);
    });
    program
}

/// Several values still wanted after a call, and a callee greedy enough to
/// take every pair it can. Anything the caller fails to hand back shows up
/// in the result.
///
/// `clobber(x)` is `x + 2` through three intermediates; `outer(10, 3)` is
/// `13 + 7 + 12 + 10 + 3`.
#[must_use]
pub fn values_survive_a_call() -> Program {
    let (mut program, main) = Program::new("main");
    let clobber = program.declare("clobber", &[Word], &[Word]);
    let outer = program.declare("outer", &[Word, Word], &[Word]);

    program.define(clobber, |b, params| {
        let x = params[0];
        let one = b.constant(Word, 1);
        let two = b.constant(Word, 2);
        let three = b.constant(Word, 3);
        let up = b.binary(Binary::Add, x, one);
        let down = b.binary(Binary::Sub, up, two);
        let back = b.binary(Binary::Add, down, three);
        b.ret(&[back]);
    });

    program.define(outer, |b, params| {
        let (a, second) = (params[0], params[1]);
        let p = b.binary(Binary::Add, a, second);
        let q = b.binary(Binary::Sub, a, second);
        let r = b.call_one(clobber, &[a]);
        // Every one of these was computed before the call.
        let total = b.binary(Binary::Add, p, q);
        let total = b.binary(Binary::Add, total, r);
        let total = b.binary(Binary::Add, total, a);
        let total = b.binary(Binary::Add, total, second);
        b.ret(&[total]);
    });

    program.define(main, |b, _| {
        let ten = b.constant(Word, 10);
        let three = b.constant(Word, 3);
        let result = b.call(outer, &[ten, three]);
        b.ret(&result);
    });
    program
}

/// Two bytes stored after a byte and read back, and four the same way on a
/// machine whose word holds them.
///
/// Each is read back as it was, zero-extended, and the byte before it is
/// untouched. 6 where every one holds, the four counted twice, and counted
/// as holding where the word is too narrow to ask.
///
/// # Panics
/// If `word_bits` is not a width a machine has.
#[must_use]
pub fn stores_narrower_than_a_word(word_bits: u16) -> Program {
    let (mut program, main) = Program::new("main");
    let page = program.global(&[0; 16]);
    program.define(main, |b, _| {
        let page = b.address_of(page);
        let check_store = |b: &mut Builder, width, at, value, fill| {
            let before = b.constant(Word, fill);
            b.store(Width::Byte, page, Offset::Bytes(at - 1), before);
            let stored = b.constant(Word, value);
            b.store(width, page, Offset::Bytes(at), stored);
            let back = b.load(width, page, Offset::Bytes(at));
            let expected = b.constant(Word, value);
            let same = b.compare(Relation::Equal, back, expected);
            let neighbour = b.load(Width::Byte, page, Offset::Bytes(at - 1));
            let fill = b.constant(Word, fill);
            let neighbour_matches = b.compare(Relation::Equal, neighbour, fill);
            b.binary(Binary::Add, same, neighbour_matches)
        };
        let result = check_store(b, Width::Bits16, 2, 0xBEEF, 0xAA);
        let result = if word_bits >= 32 {
            let wider = check_store(b, Width::Bits32, 8, 0xDEAD_BEEF, 0x55);
            let wider = b.binary(Binary::Add, wider, wider);
            b.binary(Binary::Add, result, wider)
        } else {
            let four = b.constant(Word, 4);
            b.binary(Binary::Add, result, four)
        };
        b.ret(&[result]);
    });
    program
}

/// A counter in a writable datum, bumped by a function called three times.
/// Nothing but storage outliving a call can answer 3.
#[must_use]
pub fn counts_in_a_global() -> Program {
    let (mut program, main) = Program::new("main");
    let counter = program.global(&[0; 8]);

    let bump = program.declare("bump", &[], &[]);
    program.define(bump, |b, _| {
        let at = b.address_of(counter);
        let seen = b.load(Width::Word, at, Offset::Words(0));
        let one = b.constant(Word, 1);
        let next = b.binary(Binary::Add, seen, one);
        b.store(Width::Word, at, Offset::Words(0), next);
        b.ret(&[]);
    });

    program.define(main, |b, _| {
        b.call(bump, &[]);
        b.call(bump, &[]);
        b.call(bump, &[]);
        let at = b.address_of(counter);
        let result = b.load(Width::Word, at, Offset::Words(0));
        b.ret(&[result]);
    });
    program
}

/// `fixed(8)` is arithmetic in Z/256, so 250 + 10 is 4 on every
/// target: free on a machine with eight-bit registers, a mask on the two
/// that are wider.
#[must_use]
pub fn wraps_at_eight_bits() -> Program {
    let byte = Class::fixed(8);
    let wide = Class::fixed(9);
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let left = b.constant(wide, 250);
        let right = b.constant(wide, 10);
        let sum = b.binary(Binary::Add, left, right);
        // Fixed is a fit requirement. Only this explicit conversion wraps.
        let wrapped = b.convert(byte, sum);
        let result = b.convert(Word, wrapped);
        b.ret(&[result]);
    });
    program
}

/// Every program here that writes, and what it writes.
#[must_use]
pub fn printing() -> Vec<(&'static str, Program, String)> {
    vec![
        ("hello world", hello_world(), "Hello, World!\n".to_owned()),
        (
            "a computed length",
            writes_computed_length(),
            "hi\n".to_owned(),
        ),
        (
            "ticks",
            counts_down_before_it_branches(3),
            "tick\n".repeat(3),
        ),
    ]
}
