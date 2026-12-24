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
    total: FnId,
    at: FnId,
    double: FnId,
}

/// `total(list, sum)` adds a list up, `at(list, n)` is the element at `n`
/// or zero, and `double(list, done)` puts twice each element before `done`.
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
    let (nil, cons) = (p.ctor_at(list, 0), p.ctor_at(list, 1));
    let total = p.declare("total", &[list, nat], nat);
    p.define(total, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[1]
            } else {
                let sum = b.call(add, &[args[1], fields[0]]);
                b.call(total, &[fields[1], sum])
            }
        })
    });
    let drop = p.declare("drop", &[list, nat], list);
    p.define(drop, |b, args| {
        b.match_(args[1], nat, |b, ctor, less| {
            if ctor == zero {
                return args[0];
            }
            b.match_(args[0], list, |b, ctor, fields| {
                if ctor == nil {
                    b.con(nil, &[])
                } else {
                    b.call(drop, &[fields[1], less[0]])
                }
            })
        })
    });
    let at = p.declare("at", &[list, nat], nat);
    p.define(at, |b, args| {
        let rest = b.call(drop, args);
        b.match_(rest, list, |b, ctor, fields| {
            if ctor == nil {
                b.con(zero, &[])
            } else {
                fields[0]
            }
        })
    });
    let double = p.declare("double", &[list, list], list);
    p.define(double, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[1]
            } else {
                let twice = b.call(add, &[fields[0], fields[0]]);
                let done = b.con(cons, &[twice, args[1]]);
                b.call(double, &[fields[1], done])
            }
        })
    });
    let lists = Lists {
        nat,
        list,
        held,
        zero,
        succ,
        nil,
        cons,
        hold: p.ctor_at(held, 0),
        add,
        total,
        at,
        double,
    };
    (p, lists)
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
    let body = p.function(entry).body().unwrap();
    for callee in [forever, hold, w.total] {
        let calls = crate::walk::within(&p, body)
            .any(|expr| matches!(p.expr(expr), crate::Expr::Call(called, _) if called == callee));
        assert!(calls, "{}", p.render());
    }
}

/// `each(row, others, sum)` adds up a row, each element as often as `times`
/// says, and also `others` at each where `inner` says so.
#[test]
fn a_walk_whose_rounds_do_much_besides_reading_the_row_stays_a_loop() {
    for (inner, times) in [(false, 1), (true, 1), (false, 40)] {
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
                let sum = (0..times).fold(args[2], |sum, _| b.call(w.add, &[sum, fields[0]]));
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
        let body = p.function(outer).body().unwrap();
        let calls = crate::walk::within(&p, body)
            .any(|expr| matches!(p.expr(expr), crate::Expr::Call(callee, _) if callee == each));
        assert_eq!(calls, inner || times > 1, "{}", p.render());
    }
}
