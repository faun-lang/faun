use crate::rows::rows;
use crate::{Atom, Builder, CtorId, FnId, Program, TypeId, Value, constructor, validate};

use super::run;

/// Lists of numbers beside the library, and a record holding one.
struct Lists {
    nat: TypeId,
    list: TypeId,
    held: TypeId,
    zero: CtorId,
    succ: CtorId,
    nil: CtorId,
    cons: CtorId,
    hold: CtorId,
    add: FnId,
    /// `total(list, sum)` adds a list up.
    total: FnId,
    /// `drop(list, n)` is a list from `n` on.
    drop: FnId,
    /// `at(list, n)` is the element at `n`, or zero.
    at: FnId,
    /// `double(list, done)` puts twice each element before `done`.
    double: FnId,
}

fn lists() -> (Program, Lists) {
    let library = crate::fixture::Library::new();
    let (nat, zero, succ, add) = (library.nat, library.zero, library.succ, library.add);
    let mut p = library.program;
    let list = p.declare_type("List");
    p.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let held = p.declare_type("Held");
    p.define_type(held, &[constructor("Held", &[list, nat])]);
    let lists = Lists {
        nat,
        list,
        held,
        zero,
        succ,
        nil: p.ctor_at(list, 0),
        cons: p.ctor_at(list, 1),
        hold: p.ctor_at(held, 0),
        add,
        total: p.declare("total", &[list, nat], nat),
        drop: p.declare("drop", &[list, nat], list),
        at: p.declare("at", &[list, nat], nat),
        double: p.declare("double", &[list, list], list),
    };
    define_total(&mut p, &lists);
    define_at(&mut p, &lists);
    define_double(&mut p, &lists);
    (p, lists)
}

fn define_total(p: &mut Program, w: &Lists) {
    p.define(w.total, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                args[1]
            } else {
                let sum = b.call(w.add, &[args[1], fields[0]]);
                b.call(w.total, &[fields[1], sum])
            }
        })
    });
}

fn define_at(p: &mut Program, w: &Lists) {
    p.define(w.drop, |b, args| {
        b.match_(args[1], w.nat, |b, ctor, less| {
            if ctor == w.zero {
                return args[0];
            }
            b.match_(args[0], w.list, |b, ctor, fields| {
                if ctor == w.nil {
                    b.con(w.nil, &[])
                } else {
                    b.call(w.drop, &[fields[1], less[0]])
                }
            })
        })
    });
    p.define(w.at, |b, args| {
        let rest = b.call(w.drop, args);
        b.match_(rest, w.list, |b, ctor, fields| {
            if ctor == w.nil {
                b.con(w.zero, &[])
            } else {
                fields[0]
            }
        })
    });
}

fn define_double(p: &mut Program, w: &Lists) {
    p.define(w.double, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                args[1]
            } else {
                let twice = b.call(w.add, &[fields[0], fields[0]]);
                let done = b.con(w.cons, &[twice, args[1]]);
                b.call(w.double, &[fields[1], done])
            }
        })
    });
}

/// A list of `len` numbers counting up from `first`.
fn counted(b: &mut Builder<'_>, w: &Lists, first: Atom, len: usize) -> Atom {
    let mut numbers = vec![first];
    while numbers.len() < len {
        let last = *numbers.last().unwrap();
        numbers.push(b.con(w.succ, &[last]));
    }
    let mut list = b.con(w.nil, &[]);
    for &number in numbers[..len].iter().rev() {
        list = b.con(w.cons, &[number, list]);
    }
    list
}

/// `entry(n, rounds)`, which has `read` read the record `made(n, rounds)`
/// at `rounds`. Where there are no rounds, the record holds a list of three
/// numbers, and otherwise one of `longer`, beside the sum of the lists
/// that fewer rounds make.
fn with_record(
    longer: usize,
    read: impl Fn(&mut Builder<'_>, &Lists, Atom, Atom) -> Atom,
) -> (Program, Lists, FnId) {
    let (mut p, w) = lists();
    let made = p.declare("made", &[w.nat, w.nat], w.held);
    p.define(made, |b, args| {
        b.match_(args[1], w.nat, |b, ctor, fewer| {
            let list = counted(b, &w, args[0], if ctor == w.zero { 3 } else { longer });
            let record = b.con(w.hold, &[list, args[1]]);
            if ctor == w.zero {
                return record;
            }
            let more = b.con(w.succ, &[args[0]]);
            let next = b.call(made, &[more, fewer[0]]);
            b.match_(next, w.held, |b, _, next| {
                let sum = b.call(w.total, &[next[0], next[1]]);
                b.con(w.hold, &[list, sum])
            })
        })
    });
    let entry = p.declare("entry", &[w.nat, w.nat], w.nat);
    p.define(entry, |b, args| {
        let record = b.call(made, &[args[0], args[1]]);
        b.match_(record, w.held, |b, _, fields| {
            let answer = read(b, &w, fields[0], args[1]);
            b.call(w.add, &[answer, fields[1]])
        })
    });
    p.set_entry(entry);
    validate(&p).unwrap();
    (p, w, entry)
}

fn number(w: &Lists, n: u64) -> Value {
    (0..n).fold(Value(w.zero, vec![]), |n, _| Value(w.succ, vec![n]))
}

/// The program after [`rows`], checked to answer as it did.
fn held(mut p: Program, w: &Lists, entry: FnId) -> Program {
    let before = p.clone();
    rows(&mut p);
    validate(&p).unwrap();
    for n in 0..3 {
        for rounds in 0..5 {
            let args = || vec![number(w, n), number(w, rounds)];
            let answer = |p| run(p, entry, args(), &mut Vec::new());
            assert_eq!(answer(&before), answer(&p), "{}", p.render());
        }
    }
    p
}

fn holds_a_list(p: &Program, w: &Lists) -> bool {
    p.fields(w.hold)[0] == w.list
}

#[test]
fn a_field_always_given_lists_of_one_length_holds_their_elements() {
    let (p, w, entry) = with_record(3, |b, w, list, n| b.call(w.total, &[list, n]));
    let p = held(p, &w, entry);
    let row = p.fields(w.hold)[0];
    assert_eq!(p.ctors(row).len(), 1, "{}", p.render());
    assert_eq!(p.fields(p.ctor_at(row, 0)), [w.nat; 3]);
}

#[test]
fn a_field_given_lists_of_two_lengths_holds_lists() {
    let (p, w, entry) = with_record(4, |b, w, list, n| b.call(w.total, &[list, n]));
    let p = held(p, &w, entry);
    assert!(holds_a_list(&p, &w), "{}", p.render());
}

#[test]
fn a_row_is_read_at_a_position_the_program_finds() {
    // The position is any number, those past the end among them.
    let (p, w, entry) = with_record(3, |b, w, list, n| b.call(w.at, &[list, n]));
    let p = held(p, &w, entry);
    assert!(!holds_a_list(&p, &w), "{}", p.render());
}

#[test]
fn a_list_built_by_a_walk_over_a_row_is_a_row() {
    let (p, w, entry) = with_record(3, |b, w, list, n| {
        let empty = b.con(w.nil, &[]);
        let doubled = b.call(w.double, &[list, empty]);
        b.call(w.at, &[doubled, n])
    });
    let p = held(p, &w, entry);
    let body = p.function(entry).body().unwrap();
    let builds = crate::walk::within(&p, body)
        .any(|expr| matches!(p.expr(expr), crate::Expr::Con(ctor, _) if ctor == w.cons));
    assert!(!builds, "{}", p.render());
}

#[test]
fn a_list_read_whole_by_a_routine_stays_a_list() {
    let (mut p, w, entry) = with_record(3, |b, w, list, n| b.call(w.total, &[list, n]));
    p.declare("routine!", &[w.list], w.nat);
    let p = held(p, &w, entry);
    assert!(holds_a_list(&p, &w), "{}", p.render());
}

#[test]
fn a_list_that_is_never_made_is_still_waited_for() {
    let (mut p, w) = lists();
    let forever = p.declare("forever", &[w.nat], w.list);
    p.define(forever, |b, args| b.call(forever, &[args[0]]));
    let hold = p.declare("hold", &[w.list, w.nat], w.held);
    p.define(hold, |b, args| b.con(w.hold, &[args[0], args[1]]));
    let entry = p.declare("entry", &[w.nat], w.nat);
    p.define(entry, |b, args| {
        let never = b.call(forever, &[args[0]]);
        let record = b.call(hold, &[never, args[0]]);
        b.match_(record, w.held, |b, _, fields| {
            b.call(w.total, &[fields[0], fields[1]])
        })
    });
    p.set_entry(entry);
    rows(&mut p);
    validate(&p).unwrap();
    for callee in [forever, hold, w.total] {
        assert!(calls(&p, entry, callee), "{}", p.render());
    }
}

/// Whether the body of `within` calls `callee`.
fn calls(p: &Program, within: FnId, callee: FnId) -> bool {
    crate::walk::calls(p, p.function(within).body().unwrap(), callee)
}

/// `entry(n, rounds)`, which has `read` read a row of three numbers from `n`.
fn with_row(
    p: &mut Program,
    w: &Lists,
    read: impl Fn(&mut Builder<'_>, Atom, Atom) -> Atom,
) -> FnId {
    let entry = p.declare("entry", &[w.nat, w.nat], w.nat);
    p.define(entry, |b, args| {
        let row = counted(b, w, args[0], 3);
        read(b, row, args[1])
    });
    p.set_entry(entry);
    entry
}

#[test]
fn a_walk_over_a_row_is_written_out() {
    let (mut p, w) = lists();
    let entry = with_row(&mut p, &w, |b, row, n| b.call(w.total, &[row, n]));
    let p = held(p, &w, entry);
    assert!(!calls(&p, entry, w.total), "{}", p.render());
}

#[test]
fn what_only_a_list_called_is_not_called_for_its_row() {
    // Only `outer` calls `drop`. A row is dropped from there, so `drop` is
    // given no body that works, though `outer` holds no row otherwise.
    let (mut p, w, entry) = with_record(3, |b, w, list, n| b.call(w.total, &[list, n]));
    let outer = p.declare("outer", &[w.nat, w.nat], w.nat);
    p.define(outer, |b, args| {
        let row = counted(b, &w, args[0], 3);
        let sum = b.call(entry, args);
        let one = b.number(w.nat, 1).unwrap();
        let one = b.known(one);
        let rest = b.call(w.drop, &[row, one]);
        b.match_(rest, w.list, |b, ctor, fields| {
            if ctor == w.nil {
                sum
            } else {
                b.call(w.add, &[fields[0], sum])
            }
        })
    });
    p.set_entry(outer);
    let p = held(p, &w, outer);
    assert!(!calls(&p, outer, w.drop), "{}", p.render());
}

#[test]
fn a_loop_that_swaps_two_numbers_is_not_written_out_for_ever() {
    // At each round one of the numbers is less than it was.
    let (mut p, w) = lists();
    let swap = p.declare("swap", &[w.nat, w.nat, w.nat, w.list], w.nat);
    p.define(swap, |b, args| {
        b.match_(args[2], w.nat, |b, ctor, fewer| {
            if ctor == w.zero {
                b.call(w.total, &[args[3], args[0]])
            } else {
                b.call(swap, &[args[1], args[0], fewer[0], args[3]])
            }
        })
    });
    let entry = with_row(&mut p, &w, |b, row, n| {
        let zero = b.con(w.zero, &[]);
        let one = b.con(w.succ, &[zero]);
        b.call(swap, &[zero, one, n, row])
    });
    let p = held(p, &w, entry);
    assert!(calls(&p, entry, swap), "{}", p.render());
}

#[test]
fn a_walk_that_calls_itself_twice_stays_a_call() {
    let (mut p, w) = lists();
    let twice = p.declare("twice", &[w.list, w.nat], w.nat);
    p.define(twice, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            let sum = b.call(w.add, &[args[1], fields[0]]);
            let sum = b.call(twice, &[fields[1], sum]);
            b.call(twice, &[fields[1], sum])
        })
    });
    let entry = with_row(&mut p, &w, |b, row, n| b.call(twice, &[row, n]));
    let p = held(p, &w, entry);
    assert!(calls(&p, entry, twice), "{}", p.render());
}

#[test]
fn a_walk_whose_rounds_run_loops_stays_a_loop() {
    // `each(row, others, sum)` adds up a row, and at each element also
    // `others` where `inner` says so.
    for inner in [false, true] {
        let (mut p, w, entry) = with_record(3, |b, w, list, n| b.call(w.total, &[list, n]));
        let up_to = p.declare("up_to", &[w.nat, w.list], w.list);
        p.define(up_to, |b, args| {
            b.match_(args[0], w.nat, |b, ctor, less| {
                if ctor == w.zero {
                    return args[1];
                }
                let longer = b.con(w.cons, &[less[0], args[1]]);
                b.call(up_to, &[less[0], longer])
            })
        });
        let each = p.declare("each", &[w.list, w.list, w.nat], w.nat);
        p.define(each, |b, args| {
            b.match_(args[0], w.list, |b, ctor, fields| {
                if ctor == w.nil {
                    return args[2];
                }
                let sum = b.call(w.add, &[args[2], fields[0]]);
                let sum = if inner {
                    b.call(w.total, &[args[1], sum])
                } else {
                    sum
                };
                b.call(each, &[fields[1], args[1], sum])
            })
        });
        let outer = p.declare("outer", &[w.nat, w.nat], w.nat);
        p.define(outer, |b, args| {
            let row = counted(b, &w, args[0], 3);
            let empty = b.con(w.nil, &[]);
            let others = b.call(up_to, &[args[1], empty]);
            let sum = b.call(entry, &[args[0], args[1]]);
            b.call(each, &[row, others, sum])
        });
        p.set_entry(outer);
        let p = held(p, &w, outer);
        assert_eq!(calls(&p, outer, each), inner, "{}", p.render());
    }
}
