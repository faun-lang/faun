use crate::constructor;
use crate::{Atom, Builder, Expr, FnId, Program, TypeId, Value, validate};

use super::{callees, run};

/// A list of numbers, its reversal, and walks over it written the way a
/// standard library writes them: `bump` builds `x + 1` for each `x` onto an
/// accumulator and answers it reversed, `running` builds each sum so far
/// the same way, `total` folds a list into a sum, and `index_over(xs limit
/// at)` counts from `at` to the first element past `limit`.
struct Walks {
    reverse: FnId,
    nat: TypeId,
    list: TypeId,
    zero: crate::CtorId,
    succ: crate::CtorId,
    nil: crate::CtorId,
    cons: crate::CtorId,
    add: FnId,
    bump: FnId,
    running: FnId,
    total: FnId,
    index_over: FnId,
    less_than: FnId,
    bool_: TypeId,
    false_: crate::CtorId,
    true_: crate::CtorId,
}

#[expect(
    clippy::too_many_lines,
    reason = "one definition per walk, each as a library writes it"
)]
fn walks() -> (Program, Walks) {
    let library = crate::fixture::Library::new();
    let (nat, zero, succ, add) = (library.nat, library.zero, library.succ, library.add);
    let (less_than, true_, bool_) = (library.less_than, library.true_, library.bool_);
    let false_ = library.false_;
    let mut p = library.program;
    let list = p.declare_type("List");
    p.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let (nil, cons) = (p.ctor_at(list, 0), p.ctor_at(list, 1));
    let reverse = p.declare("reverse", &[list, list], list);
    p.define(reverse, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[1]
            } else {
                let onto = b.con(cons, &[fields[0], args[1]]);
                b.call(reverse, &[fields[1], onto])
            }
        })
    });
    let bump = p.declare("bump", &[list, list], list);
    p.define(bump, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                let empty = b.con(nil, &[]);
                b.call(reverse, &[args[1], empty])
            } else {
                let next = b.con(succ, &[fields[0]]);
                let built = b.con(cons, &[next, args[1]]);
                b.call(bump, &[fields[1], built])
            }
        })
    });
    let running = p.declare("running", &[list, nat, list], list);
    p.define(running, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                let empty = b.con(nil, &[]);
                b.call(reverse, &[args[2], empty])
            } else {
                let sum = b.call(add, &[args[1], fields[0]]);
                let built = b.con(cons, &[sum, args[2]]);
                b.call(running, &[fields[1], sum, built])
            }
        })
    });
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
    let index_over = p.declare("index_over", &[list, nat, nat], nat);
    p.define(index_over, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[2]
            } else {
                let over = b.call(less_than, &[args[1], fields[0]]);
                b.match_(over, bool_, |b, ctor, _| {
                    if ctor == true_ {
                        args[2]
                    } else {
                        let next = b.con(succ, &[args[2]]);
                        b.call(index_over, &[fields[1], args[1], next])
                    }
                })
            }
        })
    });
    let walks = Walks {
        reverse,
        nat,
        list,
        zero,
        succ,
        nil,
        cons,
        add,
        bump,
        running,
        total,
        index_over,
        less_than,
        bool_,
        false_,
        true_,
    };
    (p, walks)
}

impl Walks {
    fn list_of(&self, program: &Program, values: &[u64]) -> Value {
        values
            .iter()
            .rev()
            .fold(Value(self.nil, vec![]), |rest, &n| {
                Value(
                    self.cons,
                    vec![crate::tests::nat(program, self.nat, n), rest],
                )
            })
    }
}

/// A list built by one walk and read once by another is never built: the
/// two become one walk over what the first walks, and a chain of them
/// fuses a link at a time.
#[test]
fn fuses_single_use_list_producer() {
    let (mut p, w) = walks();
    // total(bump(xs [])) and index_over(running(bump(xs []) 0 []) 5 0).
    let summed = p.declare("summed", &[w.list], w.nat);
    p.define(summed, |b, args| {
        let empty = b.con(w.nil, &[]);
        let bumped = b.call(w.bump, &[args[0], empty]);
        let zero = b.con(w.zero, &[]);
        b.call(w.total, &[bumped, zero])
    });
    let five = p.intern_number(w.nat, 5).unwrap();
    let found = p.declare("found", &[w.list], w.nat);
    p.define(found, |b, args| {
        let empty = b.con(w.nil, &[]);
        let bumped = b.call(w.bump, &[args[0], empty]);
        let zero = b.con(w.zero, &[]);
        let more = b.con(w.nil, &[]);
        let sums = b.call(w.running, &[bumped, zero, more]);
        let five = b.known(five);
        b.call(w.index_over, &[sums, five, zero])
    });
    crate::fixture::enter(&mut p, &[summed, found]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    for id in [summed, found] {
        let called = callees(&p, id);
        assert_eq!(called.len(), 1, "one walk, not {called:?}");
        let name = p.name(p.function(called[0]).name);
        assert!(name.starts_with("bump+"), "{name}");
        for values in [&[][..], &[0], &[1, 2, 3], &[4, 0, 9, 1]] {
            let args = vec![w.list_of(&original, values)];
            let expected = run(&original, id, args.clone(), &mut vec![]);
            assert_eq!(run(&p, id, args, &mut vec![]), expected, "{values:?}");
        }
    }
    // The chain became one walk doing all three steps.
    let chained = callees(&p, found)[0];
    assert_eq!(p.name(p.function(chained).name), "bump+running+index_over");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Accumulation {
    Push,
    Append,
}

/// `below`, named `small`: the elements below the bound, pushed in front and answered
/// reversed, a filter built back to front, whose step that keeps nothing
/// comes second; or, `appended`, the same appending and still answered
/// reversed, which reverses what it keeps.
fn below(p: &mut Program, w: &Walks, accumulation: Accumulation) -> FnId {
    let (less_than, bool_, true_) = (w.less_than, w.bool_, w.true_);
    let (list, nil, cons, reverse) = (w.list, w.nil, w.cons, w.reverse);
    let prepend = crate::sequence::write_prepend(p, list, reverse);
    let append = crate::sequence::write_append(p, list, w.nat, prepend);
    let name = if accumulation == Accumulation::Append {
        "appended"
    } else {
        "small"
    };
    let walk = p.declare(name, &[list, w.nat, list], list);
    p.define(walk, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                let empty = b.con(nil, &[]);
                b.call(reverse, &[args[2], empty])
            } else {
                let below = b.call(less_than, &[fields[0], args[1]]);
                b.match_(below, bool_, |b, ctor, _| {
                    if ctor == true_ {
                        let more = if accumulation == Accumulation::Append {
                            b.call(append, &[args[2], fields[0]])
                        } else {
                            b.con(cons, &[fields[0], args[2]])
                        };
                        b.call(walk, &[fields[1], args[1], more])
                    } else {
                        b.call(walk, &[fields[1], args[1], args[2]])
                    }
                })
            }
        })
    });
    walk
}

/// A filter's walk, which continues without pushing where it keeps nothing,
/// is a producer as a map's is: a list bumped, filtered either way round,
/// then summed or searched, is one walk; and a walk appending but answering
/// reversed, which a consumer would read the other way round, is built
/// before it is searched.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "four chains built, fused and compared on several lists"
)]
fn fuses_single_use_filter() {
    let (mut p, w) = walks();
    let filtered = filter_at_least(&mut p, &w);
    let small = below(&mut p, &w, Accumulation::Push);
    let appended = below(&mut p, &w, Accumulation::Append);
    let three = p.intern_number(w.nat, 3).unwrap();
    let five = p.intern_number(w.nat, 5).unwrap();
    let chain = |p: &mut Program, name: &str, filter: FnId, search: bool| {
        let id = p.declare(name, &[w.list], w.nat);
        p.define(id, |b, args| {
            let empty = b.con(w.nil, &[]);
            let bumped = b.call(w.bump, &[args[0], empty]);
            let three = b.known(three);
            let none = b.con(w.nil, &[]);
            let filtered = b.call(filter, &[bumped, three, none]);
            let zero = b.con(w.zero, &[]);
            if search {
                let five = b.known(five);
                b.call(w.index_over, &[filtered, five, zero])
            } else {
                b.call(w.total, &[filtered, zero])
            }
        });
        id
    };
    let summed = chain(&mut p, "summed", filtered, false);
    let found = chain(&mut p, "found", filtered, true);
    let backward = chain(&mut p, "backward", small, true);
    let reversed = chain(&mut p, "reversed", appended, true);
    crate::fixture::enter(&mut p, &[summed, found, backward, reversed]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    for (id, walk) in [
        (summed, Some("bump+kept+total")),
        (found, Some("bump+kept+index_over")),
        (backward, Some("bump+small+index_over")),
        (reversed, None),
    ] {
        let called = callees(&p, id);
        let names: Vec<_> = called
            .iter()
            .map(|&f| p.name(p.function(f).name).to_owned())
            .collect();
        match walk {
            Some(walk) => assert_eq!(names, [walk]),
            None => assert!(called.contains(&w.index_over), "{names:?}"),
        }
        for values in [
            &[][..],
            &[0],
            &[1, 2, 3],
            &[4, 0, 9, 1],
            &[2, 7, 1, 8, 2, 8, 6],
        ] {
            let args = vec![w.list_of(&original, values)];
            let expected = run(&original, id, args.clone(), &mut vec![]);
            assert_eq!(run(&p, id, args, &mut vec![]), expected, "{values:?}");
        }
    }
}

/// Once lists are fused, a call of a pure definition the same as one still
/// in scope answers what that one did, so a search asked twice searches
/// once; but a list two calls build is two lists as written, and both are
/// built.
#[test]
fn shares_scalar_calls_without_sharing_structures() {
    let (mut p, w) = walks();
    let five = p.intern_number(w.nat, 5).unwrap();
    let searched = p.declare("searched", &[w.list], w.nat);
    p.define(searched, |b, args| {
        let zero = b.con(w.zero, &[]);
        let five = b.known(five);
        let first = b.call(w.index_over, &[args[0], five, zero]);
        let second = b.call(w.index_over, &[args[0], five, zero]);
        b.call(w.add, &[first, second])
    });
    let built = p.declare("built", &[w.list], w.nat);
    p.define(built, |b, args| {
        let empty = b.con(w.nil, &[]);
        let first = b.call(w.bump, &[args[0], empty]);
        let second = b.call(w.bump, &[args[0], empty]);
        let zero = b.con(w.zero, &[]);
        let one = b.call(w.total, &[first, zero]);
        let other = b.call(w.total, &[second, zero]);
        b.call(w.add, &[one, other])
    });
    crate::fixture::enter(&mut p, &[searched, built]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::normalize::simplify(&mut p);
    validate(&p).unwrap();
    let count = |id, callee| callees(&p, id).iter().filter(|&&f| f == callee).count();
    assert_eq!(count(searched, w.index_over), 1);
    assert_eq!(count(built, w.bump), 2);
    for values in [&[][..], &[1, 2, 3], &[4, 9, 7, 1]] {
        for id in [searched, built] {
            let args = vec![w.list_of(&original, values)];
            let expected = run(&original, id, args.clone(), &mut vec![]);
            assert_eq!(run(&p, id, args, &mut vec![]), expected, "{values:?}");
        }
    }
}

/// A walk built front to back may stop before its list ends, answering
/// what it built as its empty arm does, as `map2` stops where its second
/// list runs out: it is a producer all the same, and where it stops the
/// fused walk ends as the consumer ends on the empty list.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "a walk over two lists built, fused and compared on lists of each length"
)]
fn fuses_early_ending_ordered_producer() {
    let (mut p, w) = walks();
    let (list, nil, add) = (w.list, w.nil, w.add);
    let prepend = crate::sequence::write_prepend(&mut p, list, w.reverse);
    let append = crate::sequence::write_append(&mut p, list, w.nat, prepend);
    let sums = p.declare("sums", &[list, list, list], list);
    p.define(sums, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[2]
            } else {
                let (x, xs) = (fields[0], fields[1]);
                b.match_(args[1], list, |b, ctor, fields| {
                    if ctor == nil {
                        args[2]
                    } else {
                        let sum = b.call(add, &[x, fields[0]]);
                        let more = b.call(append, &[args[2], sum]);
                        b.call(sums, &[xs, fields[1], more])
                    }
                })
            }
        })
    });
    let summed = p.declare("summed", &[list, list], w.nat);
    p.define(summed, |b, args| {
        let empty = b.con(nil, &[]);
        let paired = b.call(sums, &[args[0], args[1], empty]);
        let zero = b.con(w.zero, &[]);
        b.call(w.total, &[paired, zero])
    });
    crate::fixture::enter(&mut p, &[summed]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    let names: Vec<_> = callees(&p, summed)
        .iter()
        .map(|&f| p.name(p.function(f).name).to_owned())
        .collect();
    assert_eq!(names, ["sums+total"]);
    for (xs, ys) in [
        (&[][..], &[][..]),
        (&[1, 2, 3], &[]),
        (&[], &[4, 5]),
        (&[1, 2, 3], &[4, 5]),
        (&[1, 2], &[4, 5, 6, 7]),
        (&[2, 7, 1, 8], &[2, 8, 1, 8]),
    ] {
        let args = vec![w.list_of(&original, xs), w.list_of(&original, ys)];
        let expected = run(&original, summed, args.clone(), &mut vec![]);
        assert_eq!(
            run(&p, summed, args, &mut vec![]),
            expected,
            "{xs:?} {ys:?}"
        );
    }
}

/// A producer walking a number built a list that long: fused into what
/// reads it, the list is built no more, and the number is passed to the
/// fused walk through the declaration saying it was a list's length.
#[test]
fn forwards_unbuilt_list_length() {
    let (mut p, w) = walks();
    let prepend = crate::sequence::write_prepend(&mut p, w.list, w.reverse);
    let append = crate::sequence::write_append(&mut p, w.list, w.nat, prepend);
    let upto = p.declare("upto", &[w.nat, w.list], w.list);
    p.define(upto, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                return args[1];
            }
            let more = b.call(append, &[args[1], fields[0]]);
            b.call(upto, &[fields[0], more])
        })
    });
    let summed = p.declare("summed", &[w.nat], w.nat);
    p.define(summed, |b, args| {
        let empty = b.con(w.nil, &[]);
        let built = b.call(upto, &[args[0], empty]);
        let zero = b.con(w.zero, &[]);
        b.call(w.total, &[built, zero])
    });
    crate::fixture::enter(&mut p, &[summed]);
    validate(&p).unwrap();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    let mut names: Vec<_> = callees(&p, summed)
        .iter()
        .map(|&f| p.name(p.function(f).name).to_owned())
        .collect();
    names.sort();
    assert_eq!(names, [crate::split::AS_LENGTH, "upto+total"]);
}

#[test]
fn two_sums_share_a_walk_unless_the_second_needs_the_first() {
    let (mut p, w) = walks();
    let mut cases = Vec::new();
    for dependent in [false, true] {
        let twice = p.declare("twice", &[w.list], w.nat);
        p.define(twice, |b, args| {
            let empty = b.con(w.nil, &[]);
            let bumped = b.call(w.bump, &[args[0], empty]);
            let zero = b.con(w.zero, &[]);
            let first = b.call(w.total, &[bumped, zero]);
            let seed = if dependent { first } else { zero };
            let second = b.call(w.total, &[bumped, seed]);
            b.call(w.add, &[first, second])
        });
        cases.push(twice);
    }
    crate::fixture::enter(&mut p, &cases);
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    for (id, dependent) in cases.into_iter().zip([false, true]) {
        assert_eq!(callees(&p, id).contains(&w.bump), dependent);
        let args = vec![w.list_of(&original, &[1, 3, 5])];
        let expected = run(&original, id, args.clone(), &mut vec![]);
        assert_eq!(run(&p, id, args, &mut vec![]), expected);
    }
}

/// A walk reaching something outside may do something while it walks, so
/// what it does is neither interleaved with another walk nor cut short.
#[test]
fn keeps_effectful_walks_separate() {
    let (mut p, w) = walks();
    let effect = p.declare("effect!", &[w.nat], w.nat);
    let noisy = p.declare("noisy", &[w.list, w.nat], w.nat);
    p.define(noisy, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                args[1]
            } else {
                let said = b.call(effect, &[fields[0]]);
                let sum = b.call(w.add, &[args[1], said]);
                b.call(noisy, &[fields[1], sum])
            }
        })
    });
    let main = p.declare("main", &[w.list], w.nat);
    p.define(main, |b, args| {
        let empty = b.con(w.nil, &[]);
        let bumped = b.call(w.bump, &[args[0], empty]);
        let zero = b.con(w.zero, &[]);
        b.call(noisy, &[bumped, zero])
    });
    p.set_entry(main);
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, main).contains(&w.bump));
}

/// A reversal onto another list, and a reversal of one onto nothing
/// reversed again, are recognized by their equations: what a buffer does
/// in one step. A walk doing anything else to what it moves is neither.
#[test]
fn recognizes_reversals_and_prepends() {
    let (mut p, w) = walks();
    let extend = p.declare("extend", &[w.list, w.list], w.list);
    p.define(extend, |b, args| {
        let empty = b.con(w.nil, &[]);
        let reversed = b.call(w.reverse, &[args[0], empty]);
        b.call(w.reverse, &[reversed, args[1]])
    });
    let recognised = p.recognised().clone();
    let of = |id: FnId| recognised.sequences[id.index()];
    assert_eq!(of(w.reverse), Some(crate::SequenceOperation::ReverseOnto));
    assert_eq!(of(extend), Some(crate::SequenceOperation::Prepend));
    assert_eq!(of(w.bump), None);
    assert_eq!(of(w.total), None);
}

/// A walk rebuilding a list's front with the element a count reaches
/// replaced is recognized as one element written over. One that writes
/// anything but the value it was passed is not.
#[test]
fn recognizes_replacements() {
    let (mut p, w) = walks();
    let replace = |p: &mut Program, name: &str, bumped: bool| {
        let id = p.declare(name, &[w.list, w.nat, w.nat], w.list);
        p.define(id, |b, args| {
            b.match_(args[0], w.list, |b, ctor, fields| {
                if ctor == w.nil {
                    return b.con(w.nil, &[]);
                }
                let (head, rest) = (fields[0], fields[1]);
                b.match_(args[1], w.nat, |b, ctor, fewer| {
                    if ctor == w.zero {
                        let value = if bumped {
                            b.con(w.succ, &[args[2]])
                        } else {
                            args[2]
                        };
                        b.con(w.cons, &[value, rest])
                    } else {
                        let later = b.call(id, &[rest, fewer[0], args[2]]);
                        b.con(w.cons, &[head, later])
                    }
                })
            })
        });
        id
    };
    let put = replace(&mut p, "put", false);
    let bumped = replace(&mut p, "bumped", true);
    crate::fixture::enter(&mut p, &[put, bumped]);
    validate(&p).unwrap();
    let recognised = p.recognised().clone();
    let of = |id: FnId| recognised.sequences[id.index()];
    assert_eq!(of(put), Some(crate::SequenceOperation::Replace));
    assert_eq!(of(bumped), None);
}

/// The local each write in a definition writes to, where the definition
/// writes an element of its list and `then` goes on with the list that
/// returns, given its walks, its write, and its parameters: the list, the
/// place and a number. The definition is simplified, and means the same.
fn written_lists(
    then: impl Fn(&mut Builder, &Walks, FnId, &[Atom], Atom) -> Atom + Copy,
) -> Vec<usize> {
    let (mut p, w) = walks();
    let put = crate::sequence::write_replace(&mut p, w.list, w.nat);
    let id = p.declare("written", &[w.list, w.nat, w.nat], w.list);
    p.define(id, |b, args| {
        let first = b.call(put, &[args[0], args[1], args[2]]);
        then(b, &w, put, args, first)
    });
    crate::fixture::enter(&mut p, &[id]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::normalize::simplify(&mut p);
    crate::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    for (index, number) in (0..4).flat_map(|index| (0..4).map(move |number| (index, number))) {
        let number_of = |value| crate::tests::nat(&original, w.nat, value);
        let list = w.list_of(&original, &[4, 5, 6]);
        let args = vec![list, number_of(index), number_of(number)];
        let expected = run(&original, id, args.clone(), &mut vec![]);
        assert_eq!(run(&p, id, args, &mut vec![]), expected);
    }
    crate::walk::within(&p, p.function(id).body().unwrap())
        .filter_map(|expr| match p.expr(expr) {
            Expr::Call(callee, args) if callee == put => Some(p.atoms(args)[0].0.index()),
            _ => None,
        })
        .collect()
}

/// The first of two writes to one place goes where nothing else reads it,
/// also from a run of them.
#[test]
fn skips_a_write_written_over() {
    let lists = written_lists(|b, w, put, args, first| {
        let zero = b.con(w.zero, &[]);
        let second = b.call(put, &[first, args[1], zero]);
        let one = b.con(w.succ, &[zero]);
        b.call(put, &[second, args[1], one])
    });
    assert_eq!(lists, [0]);
}

/// Where one arm reads the first write otherwise, the write goes into the
/// arm, and the other arm writes to the list before it.
#[test]
fn skips_a_write_that_one_other_arm_reads() {
    let lists = written_lists(|b, w, put, args, first| {
        b.match_(args[2], w.nat, |b, ctor, _| {
            if ctor == w.zero {
                let one = b.con(w.succ, &[args[2]]);
                b.call(put, &[first, args[1], one])
            } else {
                first
            }
        })
    });
    assert_eq!(lists, [0, 0]);

    // The arm may itself go two ways, each reading the write.
    let lists = written_lists(|b, w, put, args, first| {
        b.match_(args[2], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                let one = b.con(w.succ, &[args[2]]);
                return b.call(put, &[first, args[1], one]);
            }
            b.match_(fields[0], w.nat, |b, ctor, fields| {
                if ctor == w.zero {
                    return first;
                }
                let elsewhere = b.con(w.succ, &[args[1]]);
                b.call(put, &[first, elsewhere, fields[0]])
            })
        })
    });
    assert_eq!(lists.iter().filter(|&&list| list == 0).count(), 2);
}

/// Where two arms do, the write stays above them. A second write to the list
/// before it would keep that list, which the first would then copy.
#[test]
fn keeps_a_write_that_two_other_arms_read() {
    let lists = written_lists(|b, w, put, args, first| {
        b.match_(args[2], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                return first;
            }
            b.match_(fields[0], w.nat, |b, ctor, fields| {
                if ctor == w.zero {
                    let one = b.con(w.succ, &[args[2]]);
                    return b.call(put, &[first, args[1], one]);
                }
                let elsewhere = b.con(w.succ, &[args[1]]);
                b.call(put, &[first, elsewhere, fields[0]])
            })
        })
    });
    assert_eq!(lists.iter().filter(|&&list| list == 0).count(), 1);
}

/// What reads the first write before the second is written needs it.
#[test]
fn keeps_a_write_read_before_it_is_written_over() {
    let lists = written_lists(|b, w, put, args, first| {
        let zero = b.con(w.zero, &[]);
        let total = b.call(w.total, &[first, zero]);
        b.call(put, &[first, args[1], total])
    });
    assert_eq!(lists, [0, 3]);
}

/// How many matches read the list of a definition that asks whether it is
/// empty, passes it to `then`, and turns the answer round, once simplified.
fn asked_if_empty(then: impl Fn(&mut Builder, &Walks, Atom) -> Atom) -> usize {
    let (mut p, w) = walks();
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[w.list, w.bool_])]);
    let both = p.ctor_at(pair, 0);
    let asked = p.declare("asked", &[w.list], pair);
    p.define(asked, |b, args| {
        let empty = b.match_(args[0], w.list, |b, ctor, _| {
            b.con(if ctor == w.nil { w.true_ } else { w.false_ }, &[])
        });
        let after = then(b, &w, args[0]);
        let filled = b.match_(empty, w.bool_, |b, ctor, _| {
            b.con(if ctor == w.true_ { w.false_ } else { w.true_ }, &[])
        });
        b.con(both, &[after, filled])
    });
    crate::fixture::enter(&mut p, &[asked]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::normalize::simplify(&mut p);
    validate(&p).unwrap();
    for values in [&[][..], &[4], &[4, 5]] {
        let args = vec![w.list_of(&original, values)];
        let expected = run(&original, asked, args.clone(), &mut vec![]);
        assert_eq!(run(&p, asked, args, &mut vec![]), expected);
    }
    crate::walk::within(&p, p.function(asked).body().unwrap())
        .filter(|&expr| matches!(p.expr(expr), Expr::Match(on, _) if on.0.index() == 0))
        .count()
}

/// A question about a list whose answer is turned round is asked again the
/// other way round, unless a call since may have used the list up, which it
/// would then have to copy.
#[test]
fn asks_again_only_of_a_list_not_used_up() {
    let used_up = asked_if_empty(|b, w, list| {
        let empty = b.con(w.nil, &[]);
        b.call(w.bump, &[list, empty])
    });
    let read = asked_if_empty(|b, w, list| {
        let zero = b.con(w.zero, &[]);
        let total = b.call(w.total, &[list, zero]);
        let empty = b.con(w.nil, &[]);
        b.con(w.cons, &[total, empty])
    });
    assert_eq!((used_up, read), (1, 2));
}

/// Declare a walk swapping an element of a list, putting back in its place
/// `left` of the value passed.
fn swap(p: &mut Program, w: &Walks, left: impl Fn(&mut Builder, Atom) -> Atom) -> FnId {
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[w.nat, w.list])]);
    let both = p.ctor_at(pair, 0);
    let swap = p.declare("swap", &[w.list, w.nat, w.nat], pair);
    p.define(swap, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                let nil = b.con(w.nil, &[]);
                return b.con(both, &[args[2], nil]);
            }
            let (head, tail) = (fields[0], fields[1]);
            b.match_(args[1], w.nat, |b, ctor, fewer| {
                if ctor == w.zero {
                    let value = left(b, args[2]);
                    let list = b.con(w.cons, &[value, tail]);
                    return b.con(both, &[head, list]);
                }
                let later = b.call(swap, &[tail, fewer[0], args[2]]);
                b.match_(later, pair, |b, _, fields| {
                    let list = b.con(w.cons, &[head, fields[1]]);
                    b.con(both, &[fields[0], list])
                })
            })
        })
    });
    swap
}

#[test]
fn swaps_element_without_walk() {
    let (mut p, w) = walks();
    let swap = swap(&mut p, &w, |_, value| value);
    crate::fixture::enter(&mut p, &[swap]);
    let original = p.clone();
    crate::swap::swaps(&mut p);
    validate(&p).unwrap();
    assert!(!callees(&p, swap).contains(&swap));
    for (values, index) in [
        (&[][..], 0),
        (&[4], 0),
        (&[4], 1),
        (&[4, 5, 6], 1),
        (&[4, 5, 6], 2),
    ] {
        let number = |value| crate::tests::nat(&original, w.nat, value);
        let list = w.list_of(&original, values);
        let args = vec![list, number(index), number(9)];
        let expected = run(&original, swap, args.clone(), &mut vec![]);
        assert_eq!(run(&p, swap, args, &mut vec![]), expected);
    }
}

#[test]
fn keeps_walk_changing_swapped_value() {
    let (mut p, w) = walks();
    let swap = swap(&mut p, &w, |b, value| b.con(w.succ, &[value]));
    crate::fixture::enter(&mut p, &[swap]);
    crate::swap::swaps(&mut p);
    assert!(callees(&p, swap).contains(&swap));
}

/// A list of numbers, the arithmetic over them, and `up(x, n, built)`
/// building `x, x + step .. x + (n - 1) step` after `built`, as a range
/// built forwards does: `step` is the constant given, or a parameter.
struct Counting {
    p: Program,
    nat: TypeId,
    list: TypeId,
    nil: crate::CtorId,
    reverse: FnId,
    up: FnId,
}

/// `up`: see [`Counting`].
fn write_up(
    p: &mut Program,
    params: &[TypeId],
    add: FnId,
    append: FnId,
    step: Option<u64>,
) -> FnId {
    let (nat, list) = (params[0], params[2]);
    let up = p.declare("up", params, list);
    p.define(up, |b, args| {
        b.match_(args[1], nat, |b, _, fields| {
            let [left] = fields else {
                return args[2];
            };
            let by = step.map_or_else(
                || args[3],
                |step| {
                    let value = b.number(nat, step).unwrap();
                    b.known(value)
                },
            );
            let next = b.call(add, &[args[0], by]);
            let built = b.call(append, &[args[2], args[0]]);
            let mut again = args.to_vec();
            again[0] = next;
            again[1] = *left;
            again[2] = built;
            b.call(up, &again)
        })
    });
    up
}

fn counting(step: Option<u64>) -> Counting {
    let library = crate::fixture::Library::new();
    let (nat, add) = (library.nat, library.add);
    let mut p = library.program;
    let list = p.declare_type("List");
    p.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let nil = p.ctor_at(list, 0);
    let reverse = crate::sequence::write_reverse_onto(&mut p, list);
    let prepend = crate::sequence::write_prepend(&mut p, list, reverse);
    let append = crate::sequence::write_append(&mut p, list, nat, prepend);
    let params: &[TypeId] = if step.is_some() {
        &[nat, nat, list]
    } else {
        &[nat, nat, list, nat]
    };
    let up = write_up(&mut p, params, add, append, step);
    Counting {
        p,
        nat,
        list,
        nil,
        reverse,
        up,
    }
}

/// `down(x, n, onto) = reverse(up(x, n, start), onto)`, with `start` and
/// `onto` empty, or `[7]` where `seeded` says.
fn reversed_up(c: &mut Counting, seeded: [bool; 2]) -> FnId {
    let Counting {
        nat,
        list,
        nil,
        reverse,
        up,
        ..
    } = *c;
    let cons = c.p.ctor_at(list, 1);
    let mut params = c.p.params(up).to_vec();
    params.remove(2);
    let down = c.p.declare("down", &params, list);
    c.p.define(down, |b, args| {
        let list = |b: &mut Builder, empty: bool| {
            let nothing = b.con(nil, &[]);
            if empty {
                return nothing;
            }
            let seven = b.number(nat, 7).unwrap();
            let seven = b.known(seven);
            b.con(cons, &[seven, nothing])
        };
        let start = list(b, !seeded[0]);
        let onto = list(b, !seeded[1]);
        let mut passed = args.to_vec();
        passed.insert(2, start);
        let built = b.call(up, &passed);
        b.call(reverse, &[built, onto])
    });
    down
}

fn calls_named(p: &Program, id: FnId, name: &str) -> bool {
    callees(p, id)
        .into_iter()
        .any(|called| p.name(p.function(called).name) == name)
}

/// A counted run of numbers built forwards and reversed is built counting
/// down, by a constant step or one passed in, with no reversal left.
#[test]
fn counts_reversed_run_down() {
    for step in [Some(1), Some(3), None] {
        let mut c = counting(step);
        let down = reversed_up(&mut c, [false, false]);
        crate::fixture::enter(&mut c.p, &[down]);
        validate(&c.p).unwrap();
        let original = c.p.clone();
        crate::downward::downward(&mut c.p);
        validate(&c.p).unwrap();
        assert!(calls_named(&c.p, down, "up.down"), "{}", c.p.render());
        assert!(!callees(&c.p, down).contains(&c.reverse));
        for (x, n) in [(0, 0), (0, 4), (5, 3)] {
            let nat = |v| crate::tests::nat(&original, c.nat, v);
            let mut args = vec![nat(x), nat(n)];
            if step.is_none() {
                args.push(nat(2));
            }
            let expected = run(&original, down, args.clone(), &mut vec![]);
            assert_eq!(run(&c.p, down, args, &mut vec![]), expected);
        }
    }
}

/// A run started after a list, or reversed onto one, is left as it is.
#[test]
fn keeps_reversal_of_run_after_or_onto_a_list() {
    for seeded in [[true, false], [false, true]] {
        let mut c = counting(Some(1));
        let down = reversed_up(&mut c, seeded);
        crate::fixture::enter(&mut c.p, &[down]);
        crate::downward::downward(&mut c.p);
        validate(&c.p).unwrap();
        assert!(callees(&c.p, down).contains(&c.reverse), "{}", c.p.render());
        assert!(!calls_named(&c.p, down, "up.down"));
    }
}

/// Declare `outer(xs)`: `walk` passed `xs` reversed onto nothing, read
/// `reads` times, or reversed onto a list of one where `onto_nothing` is
/// false.
fn reversed_walk(p: &mut Program, w: &Walks, walk: FnId, reads: usize, onto_nothing: bool) -> FnId {
    let outer = p.declare("outer", &[w.list], w.nat);
    let (nil, cons, add, list, total) = (w.nil, w.cons, w.add, w.list, w.total);
    let empty_walked = walk == w.running;
    p.define(outer, |b, args| {
        let nothing = b.con(nil, &[]);
        let onto = if onto_nothing {
            nothing
        } else {
            let zero = b.con(w.zero, &[]);
            b.con(cons, &[zero, nothing])
        };
        let reversed = b.call(w.reverse, &[args[0], onto]);
        let zero = b.con(w.zero, &[]);
        let mut sum = zero;
        for _ in 0..reads {
            let walked = if empty_walked {
                let built = b.con(nil, &[]);
                let sums = b.call(walk, &[reversed, zero, built]);
                // Read the running sums in order, so that their order counts.
                b.match_(sums, list, |b, ctor, fields| {
                    if ctor == nil {
                        zero
                    } else {
                        b.call(total, &[fields[1], fields[0]])
                    }
                })
            } else {
                b.call(walk, &[reversed, zero])
            };
            sum = b.call(add, &[sum, walked]);
        }
        sum
    });
    outer
}

/// A walk passed a list reversed onto nothing, as `fold_right` passes one,
/// reads the list from its end, and the reversal goes.
#[test]
fn walks_a_list_reversed_onto_nothing_from_its_end() {
    for walk in [|w: &Walks| w.total, |w: &Walks| w.running] {
        let (mut p, w) = walks();
        let walked = walk(&w);
        let outer = reversed_walk(&mut p, &w, walked, 1, true);
        crate::fixture::enter(&mut p, &[outer]);
        validate(&p).unwrap();
        let original = p.clone();
        crate::from_end::from_end(&mut p);
        validate(&p).unwrap();
        let name = format!("{}.from_end", p.name(p.function(walked).name));
        assert!(calls_named(&p, outer, &name), "{}", p.render());
        assert!(!callees(&p, outer).contains(&w.reverse));
        for values in [&[][..], &[4], &[1, 2, 3], &[9, 0, 5, 7]] {
            let args = vec![w.list_of(&original, values)];
            let expected = run(&original, outer, args.clone(), &mut vec![]);
            assert_eq!(run(&p, outer, args, &mut vec![]), expected, "{values:?}");
        }
    }
}

/// Each arm of a match may walk a reversal of its own, though both name it by
/// one number.
#[test]
fn walks_a_reversal_in_each_arm_from_its_end() {
    let (mut p, w) = walks();
    let outer = p.declare("outer", &[w.list, w.bool_], w.nat);
    p.define(outer, |b, args| {
        b.match_(args[1], w.bool_, |b, ctor, _| {
            let nothing = b.con(w.nil, &[]);
            let reversed = b.call(w.reverse, &[args[0], nothing]);
            let mut start = b.con(w.zero, &[]);
            if ctor == w.true_ {
                start = b.con(w.succ, &[start]);
            }
            b.call(w.total, &[reversed, start])
        })
    });
    crate::fixture::enter(&mut p, &[outer]);
    validate(&p).unwrap();
    crate::from_end::from_end(&mut p);
    validate(&p).unwrap();
    assert_eq!(
        named_calls(&p, outer, "total.from_end"),
        2,
        "{}",
        p.render()
    );
    assert!(!callees(&p, outer).contains(&w.reverse));
}

/// A reversal read twice, or onto a list, is left for each walk to read.
#[test]
fn keeps_a_reversal_read_twice_or_onto_a_list() {
    for (reads, onto_nothing) in [(2, true), (1, false)] {
        let (mut p, w) = walks();
        let outer = reversed_walk(&mut p, &w, w.total, reads, onto_nothing);
        crate::fixture::enter(&mut p, &[outer]);
        crate::from_end::from_end(&mut p);
        validate(&p).unwrap();
        assert!(callees(&p, outer).contains(&w.reverse), "{}", p.render());
        assert!(!calls_named(&p, outer, "total.from_end"));
    }
}

/// A walk that reads its rest other than as the list it walks next, here
/// `bump`'s first step reading the rest twice, keeps its reversal.
#[test]
fn keeps_a_reversal_whose_walk_reads_the_rest() {
    let (mut p, w) = walks();
    let peek = p.declare("peek", &[w.list, w.nat], w.nat);
    p.define(peek, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            let rest = b.call(w.total, &[fields[1], fields[0]]);
            let sum = b.call(w.add, &[args[1], rest]);
            b.call(peek, &[fields[1], sum])
        })
    });
    let outer = reversed_walk(&mut p, &w, peek, 1, true);
    crate::fixture::enter(&mut p, &[outer]);
    crate::from_end::from_end(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, outer).contains(&w.reverse), "{}", p.render());
}

/// Declare `update(xs, i)`: the element at `i` written over with what
/// `change` makes of the list, the index and it.
fn update(
    p: &mut Program,
    list: TypeId,
    nat: TypeId,
    change: impl Fn(&mut Builder, [Atom; 3]) -> Atom,
) -> FnId {
    let drop = crate::sequence::write_drop(p, list, nat);
    let replace = crate::sequence::write_replace(p, list, nat);
    let nil = p.ctor_at(list, 0);
    let update = p.declare("update", &[list, nat], list);
    p.define(update, |b, args| {
        let (xs, at) = (args[0], args[1]);
        let rest = b.call(drop, &[xs, at]);
        b.match_(rest, list, |b, ctor, fields| {
            if ctor == nil {
                return xs;
            }
            let changed = change(b, [xs, at, fields[0]]);
            b.call(replace, &[xs, at, changed])
        })
    });
    update
}

fn named_calls(p: &Program, id: FnId, name: &str) -> usize {
    callees(p, id)
        .into_iter()
        .filter(|&called| p.name(p.function(called).name) == name)
        .count()
}

/// A list of lists of numbers, and how to write one down.
fn rows(p: &mut Program, w: &Walks) -> TypeId {
    let rows = p.declare_type("Rows");
    p.define_type(
        rows,
        &[
            constructor("Nil", &[]),
            constructor("Cons", &[w.list, rows]),
        ],
    );
    rows
}

/// Vacates `p` and checks that `update` answers as it did, writing its
/// list `writes` times.
fn assert_vacated(mut p: Program, w: &Walks, rows: TypeId, update: FnId, writes: usize) {
    crate::fixture::enter(&mut p, &[update]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::vacate::vacate(&mut p);
    validate(&p).unwrap();
    assert_eq!(named_calls(&p, update, "replace"), writes, "{}", p.render());
    let (nil, cons) = (p.ctor_at(rows, 0), p.ctor_at(rows, 1));
    let table = |values: &[&[u64]]| {
        values.iter().rev().fold(Value(nil, vec![]), |rest, row| {
            Value(cons, vec![w.list_of(&original, row), rest])
        })
    };
    for (values, index) in [
        (&[][..], 0),
        (&[&[4][..]][..], 0),
        (&[&[][..], &[5, 6][..]][..], 0),
        (&[&[4][..], &[5, 6][..]][..], 1),
        (&[&[4][..], &[5, 6][..]][..], 2),
    ] {
        let mut args = vec![table(values)];
        if p.params(update).len() == 2 {
            args.push(crate::tests::nat(&original, w.nat, index));
        }
        let expected = run(&original, update, args.clone(), &mut vec![]);
        assert_eq!(run(&p, update, args, &mut vec![]), expected);
    }
}

/// A list read from a list and grown before it is written over is taken
/// out: a constant is left in its place.
#[test]
fn takes_out_an_element_that_is_changed_and_written_over() {
    let (mut p, w) = walks();
    let rows = rows(&mut p, &w);
    let grown = update(&mut p, rows, w.nat, |b, [_, at, row]| {
        b.con(w.cons, &[at, row])
    });
    assert_vacated(p, &w, rows, grown, 2);

    let (mut p, w) = walks();
    let rows = self::rows(&mut p, &w);
    let reversed = update(&mut p, rows, w.nat, |b, [_, _, row]| {
        let empty = b.con(w.nil, &[]);
        b.call(w.reverse, &[row, empty])
    });
    assert_vacated(p, &w, rows, reversed, 2);
}

/// The first element is read by matching the list itself.
#[test]
fn takes_out_the_first_element() {
    let (mut p, w) = walks();
    let rows = rows(&mut p, &w);
    let replace = crate::sequence::write_replace(&mut p, rows, w.nat);
    let update = p.declare("update", &[rows], rows);
    p.define(update, |b, args| {
        b.match_(args[0], rows, |b, _, fields| {
            let zero = b.con(w.zero, &[]);
            let Some(&row) = fields.first() else {
                return args[0];
            };
            let grown = b.con(w.cons, &[zero, row]);
            b.call(replace, &[args[0], zero, grown])
        })
    });
    assert_vacated(p, &w, rows, update, 2);
}

/// What the arm of a list with an element returns, in a match before the
/// element is written over.
#[derive(Clone, Copy, Debug)]
enum Returned {
    Element,
    /// A copy of the element with a number in front.
    Grown,
}

/// `list.set(at, list.get(at).ok_or([]).append(at))`, once the option that
/// `get` returns is gone: the element outlives the match that reads it.
#[test]
fn takes_out_an_element_that_a_match_returns() {
    for (returned, writes) in [(Returned::Element, 2), (Returned::Grown, 1)] {
        let (mut p, w) = walks();
        let rows = rows(&mut p, &w);
        let drop = crate::sequence::write_drop(&mut p, rows, w.nat);
        let replace = crate::sequence::write_replace(&mut p, rows, w.nat);
        let update = p.declare("update", &[rows, w.nat], rows);
        p.define(update, |b, args| {
            let (xs, at) = (args[0], args[1]);
            let rest = b.call(drop, &[xs, at]);
            let row = b.match_(rest, rows, |b, _, fields| {
                let Some(&row) = fields.first() else {
                    return b.con(w.nil, &[]);
                };
                match returned {
                    Returned::Element => row,
                    Returned::Grown => b.con(w.cons, &[at, row]),
                }
            });
            let grown = b.con(w.cons, &[at, row]);
            b.call(replace, &[xs, at, grown])
        });
        assert_vacated(p, &w, rows, update, writes);
    }
}

/// What a pair of lists in a list is written over with: its first list
/// grown, beside its second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// As it was, and written where the pair is matched.
    Kept,
    /// Reversed, so better held once.
    Reversed,
    /// As it was, and written past the match that took the pair apart.
    WrittenLater,
}

/// A list of pairs of lists, and `update(xs, n)` writing its pair at `n`
/// over by `case`.
fn paired_update(p: &mut Program, w: &Walks, case: Beside) -> (TypeId, FnId) {
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[w.list, w.list])]);
    let rows = p.declare_type("Rows");
    p.define_type(
        rows,
        &[constructor("Nil", &[]), constructor("Cons", &[pair, rows])],
    );
    let paired = p.ctor_at(pair, 0);
    let grown = move |b: &mut Builder, at: Atom, lists: &[Atom]| {
        let grown = b.con(w.cons, &[at, lists[0]]);
        if case != Beside::Reversed {
            return b.con(paired, &[grown, lists[1]]);
        }
        let empty = b.con(w.nil, &[]);
        let reversed = b.call(w.reverse, &[lists[1], empty]);
        b.con(paired, &[grown, reversed])
    };
    let drop = crate::sequence::write_drop(p, rows, w.nat);
    let replace = crate::sequence::write_replace(p, rows, w.nat);
    let nil = p.ctor_at(rows, 0);
    let update = p.declare("update", &[rows, w.nat], rows);
    p.define(update, |b, args| {
        let (xs, at) = (args[0], args[1]);
        let rest = b.call(drop, args);
        b.match_(rest, rows, |b, ctor, fields| {
            if ctor == nil {
                return xs;
            }
            if case == Beside::WrittenLater {
                let changed = b.match_(fields[0], pair, |b, _, lists| grown(b, at, lists));
                return b.call(replace, &[xs, at, changed]);
            }
            b.match_(fields[0], pair, |b, _, lists| {
                let changed = grown(b, at, lists);
                b.call(replace, &[xs, at, changed])
            })
        })
    });
    (rows, update)
}

/// Where one list of a pair is grown, the pair left in its place still
/// holds the other. Nothing is left of it where the other is changed too,
/// or where the pair is not yet matched where it is taken out.
#[test]
fn takes_out_only_the_part_that_is_changed() {
    for (case, left) in [
        (Beside::Kept, "Pair(v7, v6)"),
        (Beside::Reversed, "Pair(v7, v8)"),
        (Beside::WrittenLater, "v5 = <Pair>"),
    ] {
        let (mut p, w) = walks();
        let (rows, update) = paired_update(&mut p, &w, case);
        crate::fixture::enter(&mut p, &[update]);
        validate(&p).unwrap();
        let original = p.clone();
        crate::vacate::vacate(&mut p);
        validate(&p).unwrap();
        assert_eq!(named_calls(&p, update, "replace"), 2, "{}", p.render());
        // The second list is `v6` where the pair is matched.
        assert!(p.render().contains(left), "{case:?} {}", p.render());
        let (nil, cons) = (p.ctor_at(rows, 0), p.ctor_at(rows, 1));
        let paired = p.ctor_at(p.fields(cons)[0], 0);
        let lists = vec![w.list_of(&p, &[4]), w.list_of(&p, &[5, 6])];
        let table = Value(cons, vec![Value(paired, lists), Value(nil, vec![])]);
        for index in [0, 1] {
            let args = vec![table.clone(), crate::tests::nat(&original, w.nat, index)];
            let expected = run(&original, update, args.clone(), &mut vec![]);
            assert_eq!(run(&p, update, args, &mut vec![]), expected);
        }
    }
}

/// Each of these writes the list once, as before: the element is only
/// looked at, the list is read again before the write, or one path never
/// writes the element over.
#[test]
fn leaves_an_element_in_a_list_that_gains_nothing_or_is_read_again() {
    let (mut p, w) = walks();
    let rows = rows(&mut p, &w);
    let looked_at = update(&mut p, rows, w.nat, |b, [_, at, row]| {
        let total = b.call(w.total, &[row, at]);
        let empty = b.con(w.nil, &[]);
        b.con(w.cons, &[total, empty])
    });
    assert_vacated(p, &w, rows, looked_at, 1);

    let (mut p, w) = walks();
    let rows = self::rows(&mut p, &w);
    let length = crate::sequence::write_length(&mut p, rows, w.nat);
    let read_again = update(&mut p, rows, w.nat, |b, [xs, at, row]| {
        let grown = b.con(w.cons, &[at, row]);
        let size = b.call(length, &[xs]);
        b.con(w.cons, &[size, grown])
    });
    assert_vacated(p, &w, rows, read_again, 1);

    let (mut p, w) = walks();
    let rows = self::rows(&mut p, &w);
    let drop = crate::sequence::write_drop(&mut p, rows, w.nat);
    let replace = crate::sequence::write_replace(&mut p, rows, w.nat);
    let (nil, cons) = (p.ctor_at(rows, 0), p.ctor_at(rows, 1));
    let sometimes = p.declare("sometimes", &[rows, w.nat], rows);
    p.define(sometimes, |b, args| {
        let rest = b.call(drop, args);
        b.match_(rest, rows, |b, ctor, fields| {
            if ctor == nil {
                return args[0];
            }
            let grown = b.con(w.cons, &[args[1], fields[0]]);
            b.match_(args[1], w.nat, |b, _, fewer| {
                if fewer.is_empty() {
                    let empty = b.con(nil, &[]);
                    return b.con(cons, &[grown, empty]);
                }
                b.call(replace, &[args[0], args[1], grown])
            })
        })
    });
    assert_vacated(p, &w, rows, sometimes, 1);
}

/// A number holds nothing to take out.
#[test]
fn leaves_a_number_in_its_list() {
    let (mut p, w) = walks();
    let update = update(&mut p, w.list, w.nat, |b, [_, _, n]| b.call(w.add, &[n, n]));
    crate::fixture::enter(&mut p, &[update]);
    crate::vacate::vacate(&mut p);
    assert_eq!(named_calls(&p, update, "replace"), 1, "{}", p.render());
}

/// A list reversed onto nothing and read once, by a reversal onto another,
/// is never built: the two are one prepend in order.
#[test]
fn combines_two_reversals_into_prepend() {
    let (mut p, w) = walks();
    let joined = p.declare("joined", &[w.list, w.list], w.nat);
    p.define(joined, |b, args| {
        let empty = b.con(w.nil, &[]);
        let reversed = b.call(w.reverse, &[args[0], empty]);
        let both = b.call(w.reverse, &[reversed, args[1]]);
        let zero = b.con(w.zero, &[]);
        b.call(w.index_over, &[both, zero, zero])
    });
    crate::fixture::enter(&mut p, &[joined]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    let called = callees(&p, joined);
    assert!(!called.contains(&w.reverse), "{}", p.render());
    let recognised = p.recognised().clone();
    assert!(called.iter().any(|&id| {
        recognised.sequences[id.index()] == Some(crate::SequenceOperation::Prepend)
    }));
    for (left, right) in [(&[][..], &[][..]), (&[0, 0, 3], &[5]), (&[0], &[0, 0, 2])] {
        let args = vec![w.list_of(&original, left), w.list_of(&original, right)];
        let expected = run(&original, joined, args.clone(), &mut vec![]);
        assert_eq!(
            run(&p, joined, args, &mut vec![]),
            expected,
            "{left:?} {right:?}"
        );
    }
}

/// A list reversed onto nothing and read once, as the first of two put one
/// before the other, is never built: it is reversed onto the second.
#[test]
fn combines_reverse_prepend_into_reverse_onto() {
    let (mut p, w) = walks();
    let join = crate::sequence::write_prepend(&mut p, w.list, w.reverse);
    let joined = p.declare("joined", &[w.list, w.list], w.nat);
    p.define(joined, |b, args| {
        let empty = b.con(w.nil, &[]);
        let reversed = b.call(w.reverse, &[args[0], empty]);
        let both = b.call(join, &[reversed, args[1]]);
        let zero = b.con(w.zero, &[]);
        b.call(w.index_over, &[both, zero, zero])
    });
    crate::fixture::enter(&mut p, &[joined]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    assert_eq!(
        callees(&p, joined),
        [w.index_over, w.reverse],
        "{}",
        p.render()
    );
    for (left, right) in [(&[][..], &[][..]), (&[0, 0, 3], &[5]), (&[0], &[0, 0, 2])] {
        let args = vec![w.list_of(&original, left), w.list_of(&original, right)];
        let expected = run(&original, joined, args.clone(), &mut vec![]);
        assert_eq!(
            run(&p, joined, args, &mut vec![]),
            expected,
            "{left:?} {right:?}"
        );
    }
}

/// `tree(n, k)`: the leaves of a tree of depth `n`, numbered from `k`, the
/// left half's before the right's: `2^n` of them, built by joining what the
/// two halves answer. With `effect`, each leaf is passed to it first.
fn declare_leaf_list(p: &mut Program, w: &Walks, effect: Option<FnId>) -> FnId {
    let join = crate::sequence::write_prepend(p, w.list, w.reverse);
    let tree = p.declare("tree", &[w.nat, w.nat], w.list);
    p.define(tree, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                let leaf = effect.map_or(args[1], |effect| b.call(effect, &[args[1]]));
                let empty = b.con(w.nil, &[]);
                b.con(w.cons, &[leaf, empty])
            } else {
                let left = b.call(tree, &[fields[0], args[1]]);
                let next = b.con(w.succ, &[args[1]]);
                let right = b.call(tree, &[fields[0], next]);
                b.call(join, &[left, right])
            }
        })
    });
    tree
}

/// The first of what `tree(n, 0)` answers, or zero where it is empty.
fn first_leaf(p: &mut Program, w: &Walks, tree: FnId) -> FnId {
    let first = p.declare("first_leaf", &[w.nat], w.nat);
    p.define(first, |b, args| {
        let zero = b.con(w.zero, &[]);
        let all = b.call(tree, &[args[0], zero]);
        b.match_(all, w.list, |b, ctor, fields| {
            if ctor == w.nil {
                b.con(w.zero, &[])
            } else {
                fields[0]
            }
        })
    });
    first
}

/// A list read only for its first element, whose definition joins what its
/// own calls answer, is built only as far as that: a copy tries the first
/// half and the second only where the first is empty, so a tree of depth
/// thirty, a billion leaves, answers its first in thirty calls.
#[test]
fn builds_only_first_element() {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let first = first_leaf(&mut p, &w, tree);
    crate::fixture::enter(&mut p, &[first]);
    validate(&p).unwrap();
    let original = p.clone();
    // Cleanup moves the second half into the arm that reads it.
    crate::head::heads(&mut p);
    crate::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    let called = callees(&p, first);
    assert!(!called.contains(&tree), "{}", p.render());
    let copy = called[0];
    assert_eq!(p.name(p.function(copy).name), "tree.head");
    for depth in 0..5 {
        let args = vec![crate::tests::nat(&original, w.nat, depth)];
        let expected = run(&original, first, args.clone(), &mut vec![]);
        assert_eq!(run(&p, first, args, &mut vec![]), expected, "{depth}");
    }
    let deep = vec![crate::tests::nat(&p, w.nat, 30)];
    let zero = crate::tests::nat(&p, w.nat, 0);
    assert_eq!(run(&p, first, deep, &mut vec![]), zero);
}

/// A half that puts an element before a list is that element alone, so a
/// walk that lists each node before its children stops at the root.
#[test]
fn builds_nothing_after_first_element() {
    let (mut p, w) = walks();
    let join = crate::sequence::write_prepend(&mut p, w.list, w.reverse);
    let nodes = p.declare("nodes", &[w.nat, w.nat], w.list);
    p.define(nodes, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                b.con(w.nil, &[])
            } else {
                let next = b.con(w.succ, &[args[1]]);
                let left = b.call(nodes, &[fields[0], next]);
                let left = b.con(w.cons, &[args[1], left]);
                let right = b.call(nodes, &[fields[0], next]);
                b.call(join, &[left, right])
            }
        })
    });
    let first = first_leaf(&mut p, &w, nodes);
    crate::fixture::enter(&mut p, &[first]);
    crate::head::heads(&mut p);
    crate::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    let deep = vec![crate::tests::nat(&p, w.nat, 30)];
    let zero = crate::tests::nat(&p, w.nat, 0);
    assert_eq!(run(&p, first, deep, &mut vec![]), zero);
}

#[test]
fn builds_entire_list_when_tail_is_used() {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let summed = p.declare("summed", &[w.nat], w.nat);
    p.define(summed, |b, args| {
        let zero = b.con(w.zero, &[]);
        let all = b.call(tree, &[args[0], zero]);
        b.call(w.total, &[all, zero])
    });
    crate::fixture::enter(&mut p, &[summed]);
    crate::head::heads(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, summed).contains(&tree));
    assert!(!p.functions().iter().any(|f| p.name(f.name) == "tree.head"));
}

/// A definition reaching something outside may do something for every
/// element it builds, so it is never cut short.
#[test]
fn materializes_list_passed_to_external_call() {
    let (mut p, w) = walks();
    let effect = p.declare("effect!", &[w.nat], w.nat);
    let tree = declare_leaf_list(&mut p, &w, Some(effect));
    let first = first_leaf(&mut p, &w, tree);
    crate::fixture::enter(&mut p, &[first]);
    crate::head::heads(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, first).contains(&tree));
}

/// What a fold's step is passed: the element, the bound, what is built so
/// far, the rest, the fold itself, and the append it builds with.
#[derive(Clone, Copy)]
struct Step {
    element: Atom,
    bound: Atom,
    built: Atom,
    rest: Atom,
    walk: FnId,
    append: FnId,
}

/// `name(list, bound, built)`: `built` with what `step` appends for each
/// element of `list`, in order: a fold written front to back, as `keep_if`
/// and `map` become.
fn fold_walk(
    p: &mut Program,
    w: &Walks,
    name: &str,
    step: impl Fn(&mut Builder<'_>, Step) -> Atom + Copy,
) -> FnId {
    let prepend = crate::sequence::write_prepend(p, w.list, w.reverse);
    let append = crate::sequence::write_append(p, w.list, w.nat, prepend);
    let walk = p.declare(name, &[w.list, w.nat, w.list], w.list);
    p.define(walk, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                args[2]
            } else {
                let arguments = Step {
                    element: fields[0],
                    bound: args[1],
                    built: args[2],
                    rest: fields[1],
                    walk,
                    append,
                };
                step(b, arguments)
            }
        })
    });
    walk
}

/// `kept`: the elements no less than the bound, a filter.
fn filter_at_least(p: &mut Program, w: &Walks) -> FnId {
    let (less_than, bool_, true_) = (w.less_than, w.bool_, w.true_);
    fold_walk(p, w, "kept", move |b, s| {
        let small = b.call(less_than, &[s.element, s.bound]);
        b.match_(small, bool_, |b, ctor, _| {
            if ctor == true_ {
                b.call(s.walk, &[s.rest, s.bound, s.built])
            } else {
                let more = b.call(s.append, &[s.built, s.element]);
                b.call(s.walk, &[s.rest, s.bound, more])
            }
        })
    })
}

/// `bumped`: each element and one, a map.
fn bumped(p: &mut Program, w: &Walks) -> FnId {
    let succ = w.succ;
    fold_walk(p, w, "bumped", move |b, s| {
        let next = b.con(succ, &[s.element]);
        let more = b.call(s.append, &[s.built, next]);
        b.call(s.walk, &[s.rest, s.bound, more])
    })
}

/// `upto`: the elements before the first no less than the bound, a walk
/// that stops before the end of its list.
fn upto(p: &mut Program, w: &Walks) -> FnId {
    let (less_than, bool_, true_) = (w.less_than, w.bool_, w.true_);
    fold_walk(p, w, "upto", move |b, s| {
        let small = b.call(less_than, &[s.element, s.bound]);
        b.match_(small, bool_, |b, ctor, _| {
            if ctor == true_ {
                let more = b.call(s.append, &[s.built, s.element]);
                b.call(s.walk, &[s.rest, s.bound, more])
            } else {
                s.built
            }
        })
    })
}

/// The first element `walk(tree(n, 0), bound, [])` answers, or zero.
fn first_walked(p: &mut Program, w: &Walks, tree: FnId, walk: FnId) -> FnId {
    let first = p.declare("first_walked", &[w.nat, w.nat], w.nat);
    p.define(first, |b, args| {
        let zero = b.con(w.zero, &[]);
        let all = b.call(tree, &[args[0], zero]);
        let none = b.con(w.nil, &[]);
        let walked = b.call(walk, &[all, args[1], none]);
        b.match_(walked, w.list, |b, ctor, fields| {
            if ctor == w.nil {
                b.con(w.zero, &[])
            } else {
                fields[0]
            }
        })
    });
    first
}

#[derive(Clone, Copy)]
struct DeepTreeCase {
    bound: u64,
    expected: u64,
}

/// That `walk`, read for its first element, is pushed into `tree`: its
/// caller calls the copy `name`, which agrees with the original on small
/// trees and returns the expected value for the bound on a billion leaves.
fn walked_no_further(walk: fn(&mut Program, &Walks) -> FnId, name: &str, deep: DeepTreeCase) {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let walk = walk(&mut p, &w);
    let first = first_walked(&mut p, &w, tree, walk);
    crate::fixture::enter(&mut p, &[first]);
    validate(&p).unwrap();
    let original = p.clone();
    // The walk's call goes to the copy, and what it walked is read by
    // nothing; cleanup drops it, as it does after every pass.
    crate::head::heads(&mut p);
    crate::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    let called = callees(&p, first);
    assert!(!called.contains(&tree), "{}", p.render());
    assert!(
        called.iter().any(|&id| p.name(p.function(id).name) == name),
        "{}",
        p.render()
    );
    let nat = |program: &Program, n| crate::tests::nat(program, w.nat, n);
    for depth in 0..5 {
        for bound in [0, 3, 40] {
            let args = vec![nat(&original, depth), nat(&original, bound)];
            let expected = run(&original, first, args.clone(), &mut vec![]);
            assert_eq!(
                run(&p, first, args, &mut vec![]),
                expected,
                "{depth} {bound}"
            );
        }
    }
    let args = vec![nat(&p, 30), nat(&p, deep.bound)];
    assert_eq!(run(&p, first, args, &mut vec![]), nat(&p, deep.expected));
}

/// A filter over a joined list, read for its first element, keeps that of
/// the first list's where it has one, so it is pushed into what joins:
/// each list it does not join is filtered, and the second only where the
/// first kept nothing.
#[test]
fn stops_filter_at_first_element() {
    walked_no_further(
        filter_at_least,
        "tree+kept",
        DeepTreeCase {
            bound: 5,
            expected: 5,
        },
    );
}

/// So is a map.
#[test]
fn stops_map_at_first_element() {
    walked_no_further(
        bumped,
        "tree+bumped",
        DeepTreeCase {
            bound: 0,
            expected: 1,
        },
    );
}

/// A walk that may stop before the end of its list answers on a joined
/// list what walking the second from where the first left off need not,
/// so it is not pushed into what joins, and the list is built whole.
#[test]
fn keeps_early_stopping_walk_outside_join() {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let walk = upto(&mut p, &w);
    let first = first_walked(&mut p, &w, tree, walk);
    crate::fixture::enter(&mut p, &[first]);
    crate::head::heads(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, first).contains(&tree), "{}", p.render());
}

/// `any_from(list, bound)`: whether an element is no less than `bound`, a
/// search answering `False` on the empty list and `True` where it accepts.
fn any_from(p: &mut Program, w: &Walks) -> FnId {
    let any = p.declare("any_from", &[w.list, w.nat], w.bool_);
    p.define(any, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                b.con(w.false_, &[])
            } else {
                let small = b.call(w.less_than, &[fields[0], args[1]]);
                b.match_(small, w.bool_, |b, ctor, _| {
                    if ctor == w.true_ {
                        b.call(any, &[fields[1], args[1]])
                    } else {
                        b.con(w.true_, &[])
                    }
                })
            }
        })
    });
    any
}

/// A search answering at the first element it accepts answers on a joined
/// list what it answers on the first, or where that found nothing, on the
/// second, so it too is pushed into what joins.
#[test]
fn stops_joined_list_search_at_match() {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let any = any_from(&mut p, &w);
    let some = p.declare("some_from", &[w.nat, w.nat], w.bool_);
    p.define(some, |b, args| {
        let zero = b.con(w.zero, &[]);
        let all = b.call(tree, &[args[0], zero]);
        b.call(any, &[all, args[1]])
    });
    crate::fixture::enter(&mut p, &[some]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::head::heads(&mut p);
    crate::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    let called = callees(&p, some);
    assert!(!called.contains(&tree), "{}", p.render());
    assert!(
        called
            .iter()
            .any(|&id| p.name(p.function(id).name) == "tree+any_from"),
        "{}",
        p.render()
    );
    let nat = |program: &Program, n| crate::tests::nat(program, w.nat, n);
    for depth in 0..5 {
        for bound in [0, 3, 40] {
            let args = vec![nat(&original, depth), nat(&original, bound)];
            let expected = run(&original, some, args.clone(), &mut vec![]);
            assert_eq!(
                run(&p, some, args, &mut vec![]),
                expected,
                "{depth} {bound}"
            );
        }
    }
    let args = vec![nat(&p, 30), nat(&p, 5)];
    assert_eq!(run(&p, some, args, &mut vec![]), Value(w.true_, vec![]));
}

/// `grown(n)`: at zero `[0]`; past it what `grown` answers one lower,
/// followed by its own first element, so the join's first half is also
/// matched on.
fn declare_grown(p: &mut Program, w: &Walks) -> FnId {
    let join = crate::sequence::write_prepend(p, w.list, w.reverse);
    let grown = p.declare("grown", &[w.nat], w.list);
    p.define(grown, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, fields| {
            let empty = b.con(w.nil, &[]);
            if ctor == w.zero {
                let zero = b.con(w.zero, &[]);
                b.con(w.cons, &[zero, empty])
            } else {
                let lower = b.call(grown, &[fields[0]]);
                let first = b.match_(lower, w.list, |b, ctor, fields| {
                    if ctor == w.nil {
                        b.con(w.zero, &[])
                    } else {
                        fields[0]
                    }
                });
                let after = b.con(w.cons, &[first, empty]);
                b.call(join, &[lower, after])
            }
        })
    });
    grown
}

/// A search of `grown` is still pushed into the join, and the copy searches
/// the first half's list where the match reads it, not the search's answer.
#[test]
fn searches_joined_half_read_elsewhere_as_list() {
    let (mut p, w) = walks();
    let grown = declare_grown(&mut p, &w);
    let any = any_from(&mut p, &w);
    let some = p.declare("some_grown", &[w.nat, w.nat], w.bool_);
    p.define(some, |b, args| {
        let all = b.call(grown, &[args[0]]);
        b.call(any, &[all, args[1]])
    });
    crate::fixture::enter(&mut p, &[some]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::head::heads(&mut p);
    validate(&p).unwrap();
    assert!(
        callees(&p, some)
            .iter()
            .any(|&id| p.name(p.function(id).name) == "grown+any_from"),
        "{}",
        p.render()
    );
    let nat = |program: &Program, n| crate::tests::nat(program, w.nat, n);
    for depth in 0..4 {
        for bound in [0, 1] {
            let args = vec![nat(&original, depth), nat(&original, bound)];
            let expected = run(&original, some, args.clone(), &mut vec![]);
            assert_eq!(
                run(&p, some, args, &mut vec![]),
                expected,
                "{depth} {bound}\n{}",
                p.render()
            );
        }
    }
}

#[test]
fn short_reversal_preserves_sharing_and_effects() {
    let (mut p, w) = walks();
    let observe = p.declare("observe", &[w.list], w.nat);
    let first = p.declare("first", &[], w.nat);
    let second = p.declare("second", &[], w.nat);
    let entry = p.declare("short", &[w.list], w.list);
    p.define(entry, |b, args| {
        let a = b.call(first, &[]);
        let c = b.call(second, &[]);
        let nil = b.con(w.nil, &[]);
        let tail = b.con(w.cons, &[c, nil]);
        let original = b.con(w.cons, &[a, tail]);
        let reversed = b.call(w.reverse, &[original, args[0]]);
        b.call(observe, &[original]);
        reversed
    });
    let original = p.clone();
    p.set_entry(entry);
    crate::normalize::identities(&mut p);
    validate(&p).unwrap();
    assert!(!callees(&p, entry).contains(&w.reverse));
    for tail in [&[][..], &[1, 2, 3][..]] {
        let args = vec![w.list_of(&original, tail)];
        let mut before = Vec::new();
        let mut after = Vec::new();
        let expected = run(&original, entry, args.clone(), &mut before);
        assert_eq!(run(&p, entry, args, &mut after), expected);
        assert_eq!(after, before);
        assert_eq!(after, vec![first, second, observe]);
    }
}

#[test]
fn two_readers_share_a_filter_only_when_both_finish_it() {
    let (mut p, w) = walks();
    let kept = filter_at_least(&mut p, &w);
    let length = crate::sequence::write_length(&mut p, w.list, w.nat);
    let two = p.intern_number(w.nat, 2).unwrap();
    let mut cases = Vec::new();
    for reader in [length, w.total, w.index_over] {
        let id = p.declare("summary", &[w.list], w.nat);
        p.define(id, |b, args| {
            let nil = b.con(w.nil, &[]);
            let zero = b.con(w.zero, &[]);
            let limit = b.known(two);
            let xs = b.call(kept, &[args[0], limit, nil]);
            let sum = b.call(w.total, &[xs, zero]);
            let other = if reader == length {
                b.call(length, &[xs])
            } else if reader == w.total {
                b.call(reader, &[xs, limit])
            } else {
                b.call(reader, &[xs, limit, zero])
            };
            b.call(w.add, &[sum, other])
        });
        cases.push(id);
    }
    check_readers(p, &w, kept, cases);
}

#[test]
fn a_branching_fold_can_come_before_a_sum_or_a_length() {
    let (mut p, w) = walks();
    let kept = filter_at_least(&mut p, &w);
    let length = crate::sequence::write_length(&mut p, w.list, w.nat);
    let count = p.declare("count_positive", &[w.list, w.nat], w.nat);
    p.define(count, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            b.match_(fields[0], w.nat, |b, tag, _| {
                let next = if tag == w.zero {
                    args[1]
                } else {
                    b.con(w.succ, &[args[1]])
                };
                b.call(count, &[fields[1], next])
            })
        })
    });
    let mut cases = Vec::new();
    for reader in [length, w.total, count] {
        let id = p.declare("summary", &[w.list], w.bool_);
        p.define(id, |b, args| {
            let nil = b.con(w.nil, &[]);
            let zero = b.con(w.zero, &[]);
            let xs = b.call(kept, &[args[0], zero, nil]);
            let positives = b.call(count, &[xs, zero]);
            let other = if reader == length {
                b.call(length, &[xs])
            } else {
                b.call(reader, &[xs, zero])
            };
            b.call(w.less_than, &[positives, other])
        });
        cases.push(id);
    }
    check_readers(p, &w, kept, cases);
}

fn check_readers(mut p: Program, w: &Walks, kept: FnId, cases: Vec<FnId>) {
    crate::fixture::enter(&mut p, &cases);
    validate(&p).unwrap();
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    for (id, retained) in cases.into_iter().zip([false, false, true]) {
        assert_eq!(callees(&p, id).contains(&kept), retained);
        for values in [&[][..], &[1], &[0], &[2], &[4, 0, 9, 1]] {
            let args = vec![w.list_of(&original, values)];
            let expected = run(&original, id, args.clone(), &mut vec![]);
            assert_eq!(run(&p, id, args, &mut vec![]), expected, "{values:?}");
        }
    }
}

#[test]
fn an_absorbing_state_must_keep_its_fields_and_skip_no_call() {
    let (mut p, w) = walks();
    let observe = p.declare("observe!", &[w.nat], w.nat);
    let keep = p.declare("keep", &[w.list, w.nat], w.nat);
    let last = p.declare("last", &[w.list, w.nat], w.nat);
    let eager = p.declare("eager", &[w.list, w.nat], w.nat);
    let stuck = p.declare("stuck", &[w.list, w.nat], w.nat);
    for id in [keep, last, eager, stuck] {
        p.define(id, |b, args| {
            b.match_(args[0], w.list, |b, ctor, fields| {
                if ctor == w.nil {
                    return args[1];
                }
                let next = b.match_(args[1], w.nat, |b, tag, payload| {
                    if tag == w.zero || id == last {
                        return b.con(w.succ, &[fields[0]]);
                    }
                    if id == eager {
                        b.call(observe, &[fields[0]]);
                    }
                    b.con(w.succ, payload)
                });
                let rest = if id == stuck { args[0] } else { fields[1] };
                b.call(id, &[rest, next])
            })
        });
    }
    crate::fixture::enter(&mut p, &[keep, last, eager, stuck]);
    let before = p.clone();
    crate::absorbing::stop(&mut p);
    validate(&p).unwrap();
    assert_ne!(p.function(keep).body(), before.function(keep).body());
    for id in [last, eager, stuck] {
        assert_eq!(p.function(id).body(), before.function(id).body());
    }
    let args = vec![w.list_of(&p, &[3, 4, 5]), Value(w.zero, vec![])];
    let mut trace = vec![];
    let expected = run(&p, eager, args.clone(), &mut trace);
    assert_eq!(trace, [observe, observe]);
    assert_eq!(run(&p, keep, args, &mut vec![]), expected);
}

#[test]
fn an_answer_the_empty_arm_works_out_is_no_state() {
    let (mut p, w) = walks();
    let any = p.declare("any", &[w.list], w.nat);
    p.define(any, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            let zero = b.con(w.zero, &[]);
            if ctor == w.nil {
                b.con(w.succ, &[zero]);
                return zero;
            }
            let test = b.call(w.less_than, &[fields[0], zero]);
            b.match_(test, w.bool_, |b, _, _| b.con(w.zero, &[]));
            b.call(any, &[fields[1]])
        })
    });
    crate::fixture::enter(&mut p, &[any]);
    let before = p.clone();
    crate::absorbing::stop(&mut p);
    assert_eq!(p.function(any).body(), before.function(any).body());
}

#[test]
fn a_chain_of_tests_is_regrouped_to_match_its_state_first() {
    let (mut p, w) = walks();
    let all = p.declare("all", &[w.list, w.bool_, w.nat], w.bool_);
    p.define(all, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            let mut ok = args[1];
            for pair in [[fields[0], args[2]], [args[2], fields[0]]] {
                ok = b.match_(ok, w.bool_, |b, tag, _| {
                    if tag == w.false_ {
                        b.con(w.false_, &[])
                    } else {
                        b.call(w.less_than, &pair)
                    }
                });
            }
            b.call(all, &[fields[1], ok, args[2]])
        })
    });
    crate::fixture::enter(&mut p, &[all]);
    let before = p.clone();
    crate::absorbing::stop(&mut p);
    validate(&p).unwrap();
    assert_ne!(p.function(all).body(), before.function(all).body());
    let n = |i| crate::tests::nat(&p, w.nat, i);
    let truth = |b| Value(if b { w.true_ } else { w.false_ }, vec![]);
    for values in [&[][..], &[5], &[2, 2], &[1, 5], &[4, 4, 0, 9]] {
        for start in [false, true] {
            for limit in [2, 4] {
                let args = vec![w.list_of(&p, values), truth(start), n(limit)];
                let expected = run(&before, all, args.clone(), &mut vec![]);
                assert_eq!(run(&p, all, args, &mut vec![]), expected, "{values:?}");
            }
        }
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one walk the pass shortens beside each it must leave"
)]
fn a_constant_kept_on_every_branch_of_a_test_ends_the_walk() {
    let (mut p, w) = walks();
    let observe = p.declare("observe!", &[w.nat], w.nat);
    let settle = p.declare("settle", &[w.list, w.nat, w.nat], w.nat);
    let reading = p.declare("reading", &[w.list, w.nat, w.nat], w.nat);
    let eager = p.declare("eager", &[w.list, w.nat, w.nat], w.nat);
    let moving = p.declare("moving", &[w.list, w.nat, w.nat], w.nat);
    for id in [settle, reading, eager, moving] {
        p.define(id, |b, args| {
            b.match_(args[0], w.list, |b, ctor, fields| {
                if ctor == w.nil {
                    return args[1];
                }
                if id == eager {
                    b.call(observe, &[fields[0]]);
                }
                let against = if id == reading { args[1] } else { args[2] };
                let test = b.call(w.less_than, &[fields[0], against]);
                let next = b.match_(test, w.bool_, |b, tag, _| {
                    if tag == w.false_ {
                        args[1]
                    } else if id == moving {
                        b.con(w.succ, &[fields[0]])
                    } else {
                        b.con(w.zero, &[])
                    }
                });
                b.call(id, &[fields[1], next, args[2]])
            })
        });
    }
    crate::fixture::enter(&mut p, &[settle, reading, eager, moving]);
    let before = p.clone();
    crate::absorbing::stop(&mut p);
    validate(&p).unwrap();
    assert_ne!(p.function(settle).body(), before.function(settle).body());
    for id in [reading, eager, moving] {
        assert_eq!(p.function(id).body(), before.function(id).body());
    }
    let n = |i| crate::tests::nat(&p, w.nat, i);
    for values in [&[][..], &[5], &[1, 5], &[5, 1, 5], &[4, 4, 0, 9]] {
        for start in [0, 3] {
            let args = vec![w.list_of(&p, values), n(start), n(2)];
            let expected = run(&before, settle, args.clone(), &mut vec![]);
            assert_eq!(run(&p, settle, args, &mut vec![]), expected, "{values:?}");
        }
    }
}

#[test]
fn expands_a_fold_only_over_a_short_known_sequence() {
    for length in [1, 4, 8, 9] {
        let (mut p, w) = walks();
        let main = p.declare("main", &[w.nat], w.nat);
        p.define(main, |b, args| {
            let mut list = b.con(w.nil, &[]);
            for _ in 0..length {
                list = b.con(w.cons, &[args[0], list]);
            }
            b.call(w.total, &[list, args[0]])
        });
        p.set_entry(main);
        crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&w.total), length > 8);
        let n = |i| crate::tests::nat(&p, w.nat, i);
        assert_eq!(run(&p, main, vec![n(3)], &mut vec![]), n(3 * (length + 1)));
    }
}

#[test]
fn evaluates_the_elements_once_before_the_fold_steps() {
    let (mut p, w) = walks();
    let left = p.declare("left!", &[], w.nat);
    let right = p.declare("right!", &[], w.nat);
    let step = p.declare("step!", &[w.nat, w.nat], w.nat);
    let fold = p.declare("fold", &[w.list, w.nat], w.nat);
    p.define(fold, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            let next = b.call(step, &[args[1], fields[0]]);
            b.call(fold, &[fields[1], next])
        })
    });
    let main = p.declare("main", &[], w.nat);
    p.define(main, |b, _| {
        let a = b.call(left, &[]);
        let c = b.call(right, &[]);
        let empty = b.con(w.nil, &[]);
        let tail = b.con(w.cons, &[c, empty]);
        let list = b.con(w.cons, &[a, tail]);
        b.call(fold, &[list, a])
    });
    p.set_entry(main);
    crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
    validate(&p).unwrap();
    assert!(!callees(&p, main).contains(&fold));
    let mut trace = vec![];
    run(&p, main, vec![], &mut trace);
    assert_eq!(trace, [left, right, step, step]);
}

fn zip_sum(p: &mut Program, w: &Walks, stop: Option<FnId>) -> FnId {
    let prepend = crate::sequence::write_prepend(p, w.list, w.reverse);
    let append = crate::sequence::write_append(p, w.list, w.nat, prepend);
    let zip = p.declare("zip", &[w.list, w.list, w.list], w.list);
    p.define(zip, |b, args| {
        b.match_(args[0], w.list, |b, ctor, xs| {
            if ctor == w.nil {
                return args[2];
            }
            b.match_(args[1], w.list, |b, ctor, ys| {
                if ctor == w.nil {
                    if let Some(report) = stop {
                        b.call(report, &[xs[1]]);
                    }
                    return args[2];
                }
                let sum = b.call(w.add, &[xs[0], ys[0]]);
                let more = b.call(append, &[args[2], sum]);
                b.call(zip, &[xs[1], ys[1], more])
            })
        })
    });
    let main = p.declare("main", &[w.list, w.list], w.list);
    p.define(main, |b, args| {
        let empty = b.con(w.nil, &[]);
        b.call(zip, &[args[0], args[1], empty])
    });
    p.set_entry(main);
    zip
}

#[test]
fn reuses_the_first_list_up_to_the_end_of_either_input() {
    let (mut p, w) = walks();
    let zip = zip_sum(&mut p, &w, None);
    crate::inplace::in_place(&mut p);
    validate(&p).unwrap();
    assert!(!callees(&p, p.entry()).contains(&zip));
    for i in 0..=3 {
        for j in 0..=3 {
            let xs = w.list_of(&p, &[1, 2, 3][..i]);
            let ys = w.list_of(&p, &[2, 4, 6][..j]);
            let result = run(&p, p.entry(), vec![xs, ys], &mut vec![]);
            assert_eq!(result, w.list_of(&p, &[3, 6, 9][..i.min(j)]));
        }
    }
}

#[test]
fn keeps_a_zip_that_reads_the_remaining_input_when_it_stops() {
    let (mut p, w) = walks();
    let report = p.declare("report!", &[w.list], w.nat);
    let zip = zip_sum(&mut p, &w, Some(report));
    crate::inplace::in_place(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, p.entry()).contains(&zip));
}

#[test]
fn a_short_fold_can_choose_its_next_accumulator_in_two_arms() {
    let (mut p, w) = walks();
    let fold = p.declare("count", &[w.list, w.nat], w.nat);
    p.define(fold, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            b.match_(fields[0], w.nat, |b, tag, _| {
                let next = if tag == w.zero {
                    args[1]
                } else {
                    b.con(w.succ, &[args[1]])
                };
                b.call(fold, &[fields[1], next])
            })
        })
    });
    let main = p.declare("main", &[w.nat], w.nat);
    p.define(main, |b, args| {
        let mut list = b.con(w.nil, &[]);
        for _ in 0..8 {
            list = b.con(w.cons, &[args[0], list]);
        }
        let zero = b.con(w.zero, &[]);
        b.call(fold, &[list, zero])
    });
    p.set_entry(main);
    crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
    validate(&p).unwrap();
    assert!(!callees(&p, main).contains(&fold));
    let n = |i| crate::tests::nat(&p, w.nat, i);
    for (input, answer) in [(0, 0), (1, 8)] {
        assert_eq!(run(&p, main, vec![n(input)], &mut vec![]), n(answer));
    }
}

/// What [`repeated_transform`] does to each item.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Change {
    /// Adds one to the first of `numbers` numbers.
    Pure { numbers: usize },
    /// Does so to a pair, after an effect.
    Effect,
}

/// `repeat(count, items)`, which maps `step` over the items that often,
/// and the list of a few items it is run on.
fn repeated_transform(step: Change) -> (Program, Walks, FnId, Value) {
    let (mut p, w) = walks();
    let numbers = match step {
        Change::Pure { numbers } => numbers,
        Change::Effect => 2,
    };
    let item = p.declare_type("Item");
    p.define_type(item, &[constructor("Item", &vec![w.nat; numbers])]);
    let items = p.declare_type("Items");
    p.define_type(
        items,
        &[
            constructor("None", &[]),
            constructor("More", &[item, items]),
        ],
    );
    let (made, none, more) = (p.ctor_at(item, 0), p.ctor_at(items, 0), p.ctor_at(items, 1));

    let tick = p.declare("tick!", &[], w.nat);
    let each = p.declare("step", &[item], item);
    p.define(each, |b, a| {
        if step == Change::Effect {
            b.call(tick, &[]);
        }
        b.match_(a[0], item, |b, c, fields| {
            let mut fields = fields.to_vec();
            fields[0] = b.con(w.succ, &[fields[0]]);
            b.con(c, &fields)
        })
    });
    let repeat = repeat_map(&mut p, &w, items, each);
    let given = [1, 2, 3].map(|n| Value(made, vec![crate::tests::nat(&p, w.nat, n); numbers]));
    let given = given
        .into_iter()
        .fold(Value(none, vec![]), |rest, x| Value(more, vec![x, rest]));
    (p, w, repeat, given)
}

fn repeat_map(p: &mut Program, w: &Walks, items: TypeId, each: FnId) -> FnId {
    let none = p.ctor_at(items, 0);
    let map = p.declare("transform", &[items], items);
    p.define(map, |b, a| {
        b.match_(a[0], items, |b, c, fields| {
            if c == none {
                return b.con(c, &[]);
            }
            let x = b.call(each, &[fields[0]]);
            let xs = b.call(map, &[fields[1]]);
            b.con(c, &[x, xs])
        })
    });
    let repeat = p.declare("repeat", &[w.nat, items], items);
    p.define(repeat, |b, a| {
        b.match_(a[0], w.nat, |b, c, fields| {
            if c == w.zero {
                return a[1];
            }
            let xs = b.call(map, &[a[1]]);
            b.call(repeat, &[fields[0], xs])
        })
    });
    p.set_entry(repeat);
    repeat
}

#[test]
fn finishes_one_element_at_a_time_only_for_a_pure_map_of_records() {
    let pair = Change::Pure { numbers: 2 };
    for step in [pair, Change::Pure { numbers: 1 }, Change::Effect] {
        let (mut p, w, repeat, given) = repeated_transform(step);
        let before = p.clone();
        crate::interchange::interchange(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            p.function(repeat).body() != before.function(repeat).body(),
            step == pair
        );
        let empty = Value(p.ctor_at(p.params(repeat)[1], 0), vec![]);
        for count in [0, 1, 4] {
            for items in [&empty, &given] {
                let args = vec![crate::tests::nat(&p, w.nat, count), items.clone()];
                let mut a = vec![];
                let mut b = vec![];
                assert_eq!(
                    run(&before, repeat, args.clone(), &mut a),
                    run(&p, repeat, args, &mut b)
                );
                assert_eq!(a, b);
            }
        }
    }
}

#[test]
fn finishes_one_number_at_a_time_only_for_few_known_rounds() {
    let most = u64::try_from(crate::ROUNDS_WRITTEN).unwrap();
    for (counts, finishes) in [
        (&[most][..], true),
        (&[most + 1], false),
        (&[2, most + 1], false),
    ] {
        let (mut p, w, repeat, given) = repeated_transform(Change::Pure { numbers: 1 });
        let items = p.params(repeat)[1];
        let calls: Vec<_> = (counts.iter().enumerate())
            .map(|(at, &count)| {
                let caller = p.declare(&format!("caller{at}"), &[items], items);
                p.define(caller, |b, a| {
                    let count = b.number(w.nat, count).unwrap();
                    let count = b.known(count);
                    b.call(repeat, &[count, a[0]])
                });
                caller
            })
            .collect();
        crate::fixture::enter(&mut p, &calls);
        let before = p.clone();
        crate::interchange::interchange(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            p.function(repeat).body() != before.function(repeat).body(),
            finishes
        );
        let ran = |p| run(p, calls[0], vec![given.clone()], &mut vec![]);
        assert_eq!(ran(&before), ran(&p));
    }
}

fn counted_walk(stop: bool) -> (Program, Walks, FnId, FnId) {
    let (mut p, w) = walks();
    let prepend = crate::sequence::write_prepend(&mut p, w.list, w.reverse);
    let append = crate::sequence::write_append(&mut p, w.list, w.nat, prepend);
    let length = crate::sequence::write_length(&mut p, w.list, w.nat);
    let make = p.declare("build", &[w.nat, w.list], w.list);
    p.define(make, |b, args| {
        b.match_(args[0], w.nat, |b, c, fields| {
            if c == w.zero {
                return args[1];
            }
            let next = b.call(append, &[args[1], fields[0]]);
            if stop {
                b.match_(fields[0], w.nat, |b, c, _| {
                    if c == w.zero {
                        args[1]
                    } else {
                        b.call(make, &[fields[0], next])
                    }
                })
            } else {
                b.call(make, &[fields[0], next])
            }
        })
    });
    let main = p.declare("both", &[w.nat], w.nat);
    p.define(main, |b, a| {
        let empty = b.con(w.nil, &[]);
        let xs = b.call(make, &[a[0], empty]);
        let n = b.call(length, &[xs]);
        b.call(w.total, &[xs, n])
    });
    p.set_entry(main);
    (p, w, main, length)
}

#[test]
fn forwards_only_the_length_of_a_walk_that_always_emits() {
    for stop in [true, false] {
        let (mut p, w, main, length) = counted_walk(stop);
        let before = p.clone();
        crate::fuse::fuse(&mut p);
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&length), stop);
        // The interpreter treats external declarations as zero. On these
        // small inputs the target length check is the identity.
        if !stop {
            let check = super::named(&p, crate::split::AS_LENGTH);
            p.define(check, |_, args| args[0]);
        }
        for count in [0, 1, 4] {
            let args = vec![crate::tests::nat(&p, w.nat, count)];
            assert_eq!(
                run(&before, main, args.clone(), &mut vec![]),
                run(&p, main, args, &mut vec![])
            );
        }
    }
}

#[test]
fn a_group_of_folds_requires_independent_seeds_and_exhaustive_reads() {
    for dependent in [false, true] {
        let (mut p, w) = walks();
        let length = crate::sequence::write_length(&mut p, w.list, w.nat);
        let main = p.declare("summary", &[w.list, w.nat], w.nat);
        p.define(main, |b, args| {
            let empty = b.con(w.nil, &[]);
            let xs = b.call(w.bump, &[args[0], empty]);
            let first = b.call(w.total, &[xs, args[1]]);
            let n = b.call(length, &[xs]);
            let seed = if dependent { first } else { args[1] };
            let second = b.call(w.total, &[xs, seed]);
            let sum = b.call(w.add, &[first, second]);
            b.call(w.add, &[sum, n])
        });
        p.set_entry(main);
        let original = p.clone();
        crate::fuse::fuse(&mut p);
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&w.bump), dependent);
        for values in [&[][..], &[0, 3, 2]] {
            let args = vec![w.list_of(&p, values), crate::tests::nat(&p, w.nat, 7)];
            let expected = run(&original, main, args.clone(), &mut vec![]);
            assert_eq!(run(&p, main, args, &mut vec![]), expected);
        }
    }
}

#[test]
fn a_fold_stays_after_a_write_between_it_and_the_first() {
    let (mut p, w) = walks();
    let write = p.declare("write!", &[w.nat], w.nat);
    let main = p.declare("summary", &[w.list], w.nat);
    p.define(main, |b, args| {
        let empty = b.con(w.nil, &[]);
        let zero = b.con(w.zero, &[]);
        let xs = b.call(w.bump, &[args[0], empty]);
        let sum = b.call(w.total, &[xs, zero]);
        b.call(write, &[sum]);
        b.call(w.total, &[xs, zero])
    });
    p.set_entry(main);
    let original = p.clone();
    crate::fuse::fuse(&mut p);
    validate(&p).unwrap();
    assert!(callees(&p, main).contains(&w.bump));
    let args = vec![w.list_of(&p, &[1, 3])];
    let mut trace = Vec::new();
    let expected = run(&original, main, args.clone(), &mut vec![]);
    assert_eq!(run(&p, main, args, &mut trace), expected);
    assert_eq!(trace, [write]);
}

#[test]
fn leaves_only_the_last_write_at_the_same_position() {
    for (second, expected) in [(1, 1), (2, 2)] {
        let (mut p, w) = walks();
        let put = crate::sequence::write_replace(&mut p, w.list, w.nat);
        let update = p.declare("update", &[w.list, w.nat, w.nat], w.list);
        p.define(update, |b, args| {
            let cleared = b.call(put, &[args[0], args[1], args[2]]);
            let value = b.call(w.total, &[args[0], args[2]]);
            b.call(put, &[cleared, args[second], value])
        });
        crate::fixture::enter(&mut p, &[update]);
        validate(&p).unwrap();
        crate::normalize::simplify(&mut p);
        crate::cleanup::cleanup(&mut p);
        validate(&p).unwrap();
        let writes = callees(&p, update)
            .into_iter()
            .filter(|&f| f == put)
            .count();
        assert_eq!(writes, expected);
    }
}

#[test]
fn leaves_only_the_last_write_across_a_match() {
    for (same, expected) in [(true, 2), (false, 3)] {
        let (mut p, w) = walks();
        let put = crate::sequence::write_replace(&mut p, w.list, w.nat);
        let update = p.declare("update", &[w.list, w.nat, w.nat], w.list);
        p.define(update, |b, args| {
            let cleared = b.call(put, &[args[0], args[1], args[2]]);
            b.match_(args[2], w.nat, |b, _, fields| {
                let value = fields.first().copied().unwrap_or(args[1]);
                let index = if same { args[1] } else { args[2] };
                b.call(put, &[cleared, index, value])
            })
        });
        crate::fixture::enter(&mut p, &[update]);
        crate::normalize::simplify(&mut p);
        crate::cleanup::cleanup(&mut p);
        validate(&p).unwrap();
        let writes = callees(&p, update)
            .into_iter()
            .filter(|&f| f == put)
            .count();
        assert_eq!(writes, expected, "same index {same}");
    }
}

#[test]
fn reversals_are_eliminated_independently_for_each_empty_seed() {
    for seeded in [false, true] {
        let (mut p, w) = walks();
        let pair = p.declare_type("Pair");
        p.define_type(pair, &[constructor("Pair", &[w.list, w.list])]);
        let both = p.ctor_at(pair, 0);
        let build = p.declare("build", &[w.list; 3], pair);
        p.define(build, |b, args| {
            b.match_(args[0], w.list, |b, c, f| {
                if c == w.nil {
                    let empty = b.con(w.nil, &[]);
                    let left = b.call(w.reverse, &[args[1], empty]);
                    let right = b.call(w.reverse, &[args[2], empty]);
                    return b.con(both, &[left, right]);
                }
                let left = b.con(w.cons, &[f[0], args[1]]);
                let right = b.con(w.cons, &[f[0], args[2]]);
                b.call(build, &[f[1], left, right])
            })
        });
        let entry = p.declare("start", &[w.list], pair);
        p.define(entry, |b, x| {
            let empty = b.con(w.nil, &[]);
            let seed = if seeded { x[0] } else { empty };
            b.call(build, &[x[0], empty, seed])
        });
        p.set_entry(entry);
        let original = p.clone();
        crate::reversed::unreversed(&mut p);
        validate(&p).unwrap();
        assert_eq!(super::calls_to(&p, build, w.reverse), usize::from(seeded));
        let input = vec![w.list_of(&p, &[1, 3, 2])];
        let expected = run(&original, entry, input.clone(), &mut vec![]);
        assert_eq!(run(&p, entry, input, &mut vec![]), expected);
    }
}

/// The last element of a list of exactly `count`, in a list, and otherwise
/// none.
fn last_of(b: &mut Builder<'_>, w: &Walks, list: Atom, count: usize) -> Atom {
    b.match_(list, w.list, |b, c, one| {
        if c == w.nil {
            return b.con(w.nil, &[]);
        }
        if count > 1 {
            return last_of(b, w, one[1], count - 1);
        }
        b.match_(one[1], w.list, |b, c, _| {
            let empty = b.con(w.nil, &[]);
            if c == w.nil {
                b.con(w.cons, &[one[0], empty])
            } else {
                empty
            }
        })
    })
}

/// The walk is written once for each length, which 400 are too many for.
#[test]
fn a_reader_of_one_exact_length_gets_only_those_elements_unless_there_are_many() {
    for (count, left) in [(2, 0), (7, 0), (400, 1)] {
        let (mut p, w) = walks();
        let entry = p.declare("start", &[w.list], w.list);
        p.define(entry, |b, x| {
            let empty = b.con(w.nil, &[]);
            let built = b.call(w.bump, &[x[0], empty]);
            last_of(b, &w, built, count)
        });
        p.set_entry(entry);
        let original = p.clone();
        crate::reversed::unreversed(&mut p);
        validate(&p).unwrap();
        assert_eq!(super::calls_to(&p, entry, w.bump), left, "{count}");
        for length in [0, 1, 2, 3, 6, 7, 8] {
            let input = vec![w.list_of(&p, &(0..length).collect::<Vec<_>>())];
            let expected = run(&original, entry, input.clone(), &mut vec![]);
            assert_eq!(run(&p, entry, input, &mut vec![]), expected);
        }
    }
}

/// Two readers of one walk, of two elements and of one. The second returns
/// what follows its element where `rest` says so, which needs the list.
#[test]
fn each_reader_of_a_few_exact_lengths_gets_only_those_elements() {
    for rest in [false, true] {
        let (mut p, w) = walks();
        let entry = p.declare("start", &[w.list; 2], w.list);
        p.define(entry, |b, x| {
            let empty = b.con(w.nil, &[]);
            let pair = b.call(w.bump, &[x[0], empty]);
            let first = last_of(b, &w, pair, 2);
            let empty = b.con(w.nil, &[]);
            let single = b.call(w.bump, &[x[1], empty]);
            b.match_(single, w.list, |b, c, one| {
                if c == w.nil {
                    return first;
                }
                b.match_(one[1], w.list, |b, c, _| {
                    if c == w.nil {
                        b.con(w.cons, &[one[0], first])
                    } else if rest {
                        one[1]
                    } else {
                        first
                    }
                })
            })
        });
        p.set_entry(entry);
        let original = p.clone();
        crate::reversed::unreversed(&mut p);
        validate(&p).unwrap();
        assert_eq!(super::calls_to(&p, entry, w.bump), usize::from(rest));
        let lists = [&[][..], &[7], &[7, 8], &[7, 8, 9], &[7, 8, 9, 6]];
        for (pair, single) in lists.iter().flat_map(|a| lists.iter().map(move |b| (a, b))) {
            let input = vec![w.list_of(&p, pair), w.list_of(&p, single)];
            let expected = run(&original, entry, input.clone(), &mut vec![]);
            assert_eq!(run(&p, entry, input, &mut vec![]), expected);
        }
    }
}

#[test]
fn keeps_a_reversal_beside_a_push_returned_backwards() {
    let (mut p, w) = walks();
    let stop = p.declare("stop", &[w.list; 2], w.list);
    p.define(stop, |b, args| {
        b.match_(args[0], w.list, |b, c, f| {
            if c == w.nil {
                let empty = b.con(w.nil, &[]);
                return b.call(w.reverse, &[args[1], empty]);
            }
            let built = b.con(w.cons, &[f[0], args[1]]);
            b.match_(f[1], w.list, |b, c, rest| {
                if c == w.nil {
                    b.con(w.cons, &[f[0], args[1]])
                } else {
                    b.call(stop, &[rest[1], built])
                }
            })
        })
    });
    let entry = p.declare("start", &[w.list], w.list);
    p.define(entry, |b, x| {
        let empty = b.con(w.nil, &[]);
        b.call(stop, &[x[0], empty])
    });
    p.set_entry(entry);
    let original = p.clone();
    crate::reversed::unreversed(&mut p);
    validate(&p).unwrap();
    assert_eq!(super::calls_to(&p, stop, w.reverse), 1);
    for values in [&[1, 3, 2, 4][..], &[1, 3, 2, 4, 5]] {
        let input = vec![w.list_of(&p, values)];
        let expected = run(&original, entry, input.clone(), &mut vec![]);
        assert_eq!(run(&p, entry, input, &mut vec![]), expected);
    }
}

/// What a program does with what it reads onto nothing.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Reading {
    /// Returns the list with it joined, then it alone, then the list.
    Joined,
    /// As above, where something is evaluated between the read and the join.
    Interrupted,
    /// Joins it after a list built from the count.
    JoinedLater,
    /// Puts it before the list.
    Unjoined,
    /// Joins it where the body evaluates more afterwards.
    Whole,
}

/// `(chunk, n) = read!([], room)`, and what `reading` does with `chunk`.
fn host_reading(reading: Reading) -> (Program, Walks, FnId, FnId) {
    let (mut p, w) = walks();
    let prepend = crate::sequence::write_prepend(&mut p, w.list, w.reverse);
    let read_bytes = p.declare_type("ReadBytes");
    p.define_type(read_bytes, &[constructor("ReadBytes", &[w.list, w.nat])]);
    let read = p.declare("read!", &[w.list, w.nat], read_bytes);
    let tick = p.declare("tick!", &[], w.nat);
    let entry = p.declare("start!", &[w.list, w.nat], w.list);
    p.define(entry, |b, args| {
        let (bytes, room) = (args[0], args[1]);
        let empty = b.con(w.nil, &[]);
        let result = b.call(read, &[empty, room]);
        if reading == Reading::Interrupted {
            b.call(tick, &[]);
        }
        let used = b.match_(result, read_bytes, |b, _, fields| {
            let (chunk, count) = (fields[0], fields[1]);
            match reading {
                Reading::Unjoined => b.call(prepend, &[chunk, bytes]),
                Reading::JoinedLater => {
                    let before = b.con(w.cons, &[count, bytes]);
                    b.call(prepend, &[before, chunk])
                }
                Reading::Joined | Reading::Interrupted | Reading::Whole => {
                    let all = b.call(prepend, &[bytes, chunk]);
                    let rest = b.call(prepend, &[chunk, bytes]);
                    b.call(prepend, &[all, rest])
                }
            }
        });
        if reading == Reading::Whole {
            b.con(w.cons, &[room, used])
        } else {
            used
        }
    });
    p.set_entry(entry);
    validate(&p).unwrap();
    (p, w, entry, read)
}

fn read_places(p: &Program) -> Vec<crate::ReadPlace> {
    let reads = crate::filled::host_reads(p, &p.recognition());
    reads.iter().map(|read| read.place).collect()
}

/// Gives the routine `read` a body that fills as a host does: it returns the
/// list it is passed with the count pushed after it.
fn play_host(p: &mut Program, w: &Walks, read: FnId) {
    let result = p.function(read).result;
    let filled = p.ctor_at(result, 0);
    let prepend = crate::sequence::write_prepend(p, w.list, w.reverse);
    p.define(read, |b, args| {
        let empty = b.con(w.nil, &[]);
        let chunk = b.con(w.cons, &[args[1], empty]);
        let all = b.call(prepend, &[args[0], chunk]);
        b.con(filled, &[all, args[1]])
    });
}

/// The list, what was read and the two joined keep their values, though all
/// three come from the one list the read returns.
#[test]
fn fills_after_a_list_what_was_read_is_joined_to() {
    let (mut p, w, entry, read) = host_reading(Reading::Joined);
    let mut original = p.clone();
    crate::filled::filled(&mut p);
    validate(&p).unwrap();
    assert_eq!(
        read_places(&p),
        [crate::ReadPlace::AfterList],
        "{}",
        p.render()
    );
    play_host(&mut original, &w, read);
    play_host(&mut p, &w, read);
    for values in [&[][..], &[4], &[1, 2, 3]] {
        let args = |p: &Program| vec![w.list_of(p, values), crate::tests::nat(p, w.nat, 9)];
        let expected = run(&original, entry, args(&original), &mut vec![]);
        assert_eq!(run(&p, entry, args(&p), &mut vec![]), expected);
    }
}

#[test]
fn leaves_a_read_no_earlier_list_is_joined_to() {
    use crate::ReadApart;
    for (reading, why) in [
        (Reading::Interrupted, ReadApart::Interrupted),
        (Reading::JoinedLater, ReadApart::LaterList),
        (Reading::Unjoined, ReadApart::Unjoined),
        (Reading::Whole, ReadApart::Whole),
    ] {
        let (mut p, ..) = host_reading(reading);
        let before = p.render();
        crate::filled::filled(&mut p);
        assert_eq!(p.render(), before, "{reading:?}");
        assert_eq!(read_places(&p), [crate::ReadPlace::Apart(why)]);
    }
}
