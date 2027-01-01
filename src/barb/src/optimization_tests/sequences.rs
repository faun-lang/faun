use crate::constructor;
use crate::sequence::fixture as lists;
use crate::{Atom, Builder, FnId, Program, TypeId, Value, validate};

use super::{callees, run};

/// A list type and definitions over it, written as a standard library writes
/// them.
///
/// `bump` pushes `x + 1` for each `x` onto an accumulator and returns it
/// reversed. `running` does the same with the running sums. `total` adds up a
/// list. `index_over(xs, limit, at)` returns the position of the first element
/// above `limit`, counted from `at`.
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

/// A list that one walk builds and another reads once is never built. The two
/// become one walk over the first one's input. A longer chain is fused one link
/// at a time.
#[test]
fn fuses_single_use_list_producer() {
    let (mut p, w) = walks();
    // total(bump(xs, [])) and index_over(running(bump(xs, []), 0, []), 5, 0).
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
    let chained = callees(&p, found)[0];
    assert_eq!(p.name(p.function(chained).name), "bump+running+index_over");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Accumulation {
    Push,
    Append,
}

/// Defines a filter that keeps the elements below the bound.
///
/// `small` pushes each one onto the front of its accumulator and returns that
/// reversed, so the order is kept. `appended` appends each one and still
/// reverses the result, so the order is reversed.
fn below(p: &mut Program, w: &Walks, accumulation: Accumulation) -> FnId {
    let (less_than, bool_, true_) = (w.less_than, w.bool_, w.true_);
    let (list, nil, cons, reverse) = (w.list, w.nil, w.cons, w.reverse);
    let append = lists::append(p, list);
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

/// A filter fuses like a map does, whether it is built in order or in reverse.
///
/// A walk that appends its elements and then reverses them isn't fused with a
/// search, because the search would read the elements in the wrong order.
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

/// Two equal calls that return a number become one. Two equal calls that build
/// a list stay separate.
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

/// A walk that appends may stop before its input ends, as `map2` does at the
/// end of its second list. It still fuses with its reader.
///
/// Where it stops, the fused walk does what the reader does for an empty list.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "a walk over two lists built, fused and compared on lists of each length"
)]
fn fuses_early_ending_ordered_producer() {
    let (mut p, w) = walks();
    let (list, nil, add) = (w.list, w.nil, w.add);
    let append = lists::append(&mut p, list);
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

/// The producer counts down a number, which is the length of its list. After
/// fusion the list isn't built, but the number still passes through the check
/// that it fits as a list length.
#[test]
fn forwards_unbuilt_list_length() {
    let (mut p, w) = walks();
    let append = lists::append(&mut p, w.list);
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
    assert_eq!(names, [crate::Intrinsic::AsLength.symbol(), "upto+total"]);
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

/// A walk that calls an external may have effects. It must not be combined with
/// another walk or stopped early.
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

/// A reversal onto another list is recognized by its code, and so is a prepend,
/// which reverses a list twice. A walk that changes the elements is neither.
#[test]
fn recognizes_reversals_and_prepends() {
    let (mut p, w) = walks();
    let extend = p.declare("extend", &[w.list, w.list], w.list);
    p.define(extend, |b, args| {
        let empty = b.con(w.nil, &[]);
        let reversed = b.call(w.reverse, &[args[0], empty]);
        b.call(w.reverse, &[reversed, args[1]])
    });
    let recognised = p.recognised();
    let of = |id: FnId| recognised.sequence(id);
    assert_eq!(of(w.reverse), Some(crate::SequenceOperation::ReverseOnto));
    assert_eq!(of(extend), Some(crate::SequenceOperation::Prepend));
    assert_eq!(of(w.bump), None);
    assert_eq!(of(w.total), None);
}

/// `rev!(xs, onto)` reverses, but it also calls `effect!` for each element.
#[test]
fn keeps_a_reversal_or_repetition_that_has_an_effect() {
    let (mut p, w) = walks();
    let effect = p.declare("effect!", &[], w.nat);
    let reverse = p.declare("rev!", &[w.list, w.list], w.list);
    p.define(reverse, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            b.call(effect, &[]);
            let pushed = b.con(w.cons, &[fields[0], args[1]]);
            b.call(reverse, &[fields[1], pushed])
        })
    });
    assert_eq!(p.recognised().sequence(reverse), None);

    let repeat = |p: &mut Program, name: &str, with_effect: bool| {
        let id = p.declare(name, &[w.nat, w.nat, w.list], w.list);
        p.define(id, |b, args| {
            b.match_(args[1], w.nat, |b, ctor, fields| {
                if ctor == w.zero {
                    return args[2];
                }
                if with_effect {
                    b.call(effect, &[]);
                }
                let pushed = b.con(w.cons, &[args[0], args[2]]);
                b.call(id, &[args[0], fields[0], pushed])
            })
        });
        id
    };
    let plain = repeat(&mut p, "repeat", false);
    let loud = repeat(&mut p, "repeat!", true);
    p.set_entry(plain);
    let facts = p.analyze();
    assert_eq!(facts.repeated(plain), Some(crate::Repeated::Parameter));
    assert_eq!(facts.repeated(loud), None);
}

#[derive(Clone, Copy)]
enum RepeatCase {
    Fixed,
    ByCount,
    WrongCount,
    WrongSeed,
    Twice,
    LoudBase,
}

fn write_repeat(p: &mut Program, w: &Walks, step: RepeatCase, constant: crate::ConstId) -> FnId {
    use RepeatCase::{ByCount, LoudBase, Twice, WrongCount, WrongSeed};
    let effect = p.declare("effect!", &[], w.nat);
    let id = p.declare("repeat", &[w.nat, w.nat, w.list], w.list);
    p.define(id, |b, args| {
        // The constant is bound before the match on the count.
        let seven = b.known(constant);
        b.match_(args[1], w.nat, |b, ctor, fields| {
            if ctor == w.zero {
                if matches!(step, LoudBase) {
                    b.call(effect, &[]);
                }
                return if matches!(step, WrongSeed) {
                    b.con(w.nil, &[])
                } else {
                    args[2]
                };
            }
            let value = if matches!(step, ByCount) {
                fields[0]
            } else {
                seven
            };
            let list = b.con(w.cons, &[value, args[2]]);
            let count = if matches!(step, WrongCount) {
                args[1]
            } else {
                fields[0]
            };
            if matches!(step, Twice) {
                b.call(id, &[args[0], count, list]);
            }
            b.call(id, &[args[0], count, list])
        })
    });

    id
}

#[test]
fn repeat_must_return_the_seed_and_recur_once_on_the_predecessor() {
    use RepeatCase::{ByCount, Fixed, LoudBase, Twice, WrongCount, WrongSeed};

    for step in [Fixed, ByCount, WrongCount, WrongSeed, Twice, LoudBase] {
        let (mut p, w) = walks();
        let constant = p.intern_number(w.nat, 7).unwrap();
        let id = write_repeat(&mut p, &w, step, constant);
        p.set_entry(id);
        validate(&p).unwrap();
        let expected = matches!(step, Fixed).then_some(crate::Repeated::Constant(constant));
        assert_eq!(p.analyze().repeated(id), expected);
    }
}

/// A walk that rebuilds a list with one element replaced is recognized. One
/// that writes anything other than the value it was passed is not.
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
    let recognised = p.recognised();
    let of = |id: FnId| recognised.sequence(id);
    assert_eq!(of(put), Some(crate::SequenceOperation::Replace));
    assert_eq!(of(bumped), None);
}

/// Declares a walk that swaps one element of a list. It writes the result of
/// `left` on the passed value in its place.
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

fn calls_named(p: &Program, id: FnId, name: &str) -> bool {
    callees(p, id)
        .into_iter()
        .any(|called| p.name(p.function(called).name) == name)
}

/// Declares `outer(xs)`, which reverses `xs` and passes the result to `walk`.
/// The result is read `reads` times. If `onto_nothing` is false, `xs` is
/// reversed onto a list with one element.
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

/// A walk over a reversed list, as in `fold_right`, reads the original list
/// from its end instead.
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

/// Two arms can each have their own reversal, although both use the same number
/// for its local.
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

/// The rewrite doesn't apply if the reversed list is read twice or was reversed
/// onto a list.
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

/// The rewrite doesn't apply to `peek`, because it uses the rest of its list
/// for more than its next call.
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

/// Declares `update(xs, i)`, which replaces the element at `i` with the result
/// of `change` on the list, the index and the element.
fn update(
    p: &mut Program,
    list: TypeId,
    nat: TypeId,
    change: impl Fn(&mut Builder, [Atom; 3]) -> Atom,
) -> FnId {
    let drop = lists::drop(p, list, nat);
    let replace = lists::replace(p, list, nat);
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

/// Declares a type for lists of lists of numbers.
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

/// Runs `vacate` on `p`. `update` must then write to its list `writes` times
/// and return the same results as before.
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

/// An element that is read from a list, extended and written back is first
/// taken out. A constant is written in its place, so `update` writes twice.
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

/// Here the first element is read by matching on the list itself.
#[test]
fn takes_out_the_first_element() {
    let (mut p, w) = walks();
    let rows = rows(&mut p, &w);
    let replace = lists::replace(&mut p, rows, w.nat);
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

/// The result of a match that reads the element before it is written back.
#[derive(Clone, Copy, Debug)]
enum Returned {
    Element,
    Grown,
}

/// This is `list.set(at, list.get(at).ok_or([]).append(at))` after the option
/// from `get` is removed. The element is used after the match that reads it.
#[test]
fn takes_out_an_element_that_a_match_returns() {
    for (returned, writes) in [(Returned::Element, 2), (Returned::Grown, 1)] {
        let (mut p, w) = walks();
        let rows = rows(&mut p, &w);
        let drop = lists::drop(&mut p, rows, w.nat);
        let replace = lists::replace(&mut p, rows, w.nat);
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

/// The use of a pair of lists that is read from a list and written back. The
/// first list is always extended, and the cases differ in the second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// The second list is unchanged. The pair is written back inside its match.
    Kept,
    /// The second list is reversed, so it should also be held only once.
    Reversed,
    /// The second list is unchanged. The pair is written back after its match.
    WrittenLater,
}

/// Declares a list of pairs of lists, and `update(xs, n)`, which changes the
/// pair at `n` as `case` says.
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
    let drop = lists::drop(p, rows, w.nat);
    let replace = lists::replace(p, rows, w.nat);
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

/// If only the first list of a pair changes, the pair that is left in the outer
/// list still holds the second.
///
/// If both change, or if the pair is written back outside its match, neither of
/// its lists is left there.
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

/// These definitions keep their single write. The first only reads the element,
/// the second reads the list again before the write, and the third has a path
/// that doesn't write the element back.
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
    let length = lists::length(&mut p, rows, w.nat);
    let read_again = update(&mut p, rows, w.nat, |b, [xs, at, row]| {
        let grown = b.con(w.cons, &[at, row]);
        let size = b.call(length, &[xs]);
        b.con(w.cons, &[size, grown])
    });
    assert_vacated(p, &w, rows, read_again, 1);

    let (mut p, w) = walks();
    let rows = self::rows(&mut p, &w);
    let drop = lists::drop(&mut p, rows, w.nat);
    let replace = lists::replace(&mut p, rows, w.nat);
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

/// A number holds no other value, so there is no reason to take it out.
#[test]
fn leaves_a_number_in_its_list() {
    let (mut p, w) = walks();
    let update = update(&mut p, w.list, w.nat, |b, [_, _, n]| b.call(w.add, &[n, n]));
    crate::fixture::enter(&mut p, &[update]);
    crate::vacate::vacate(&mut p);
    assert_eq!(named_calls(&p, update, "replace"), 1, "{}", p.render());
}

/// A list that is reversed onto an empty one and then onto another is never
/// built. The two reversals become one prepend.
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
    let recognised = p.recognised();
    assert!(
        called
            .iter()
            .any(|&id| { recognised.sequence(id) == Some(crate::SequenceOperation::Prepend) })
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

/// A reversed list that is only joined before another list is never built. It
/// is reversed onto the other list instead.
#[test]
fn combines_reverse_prepend_into_reverse_onto() {
    let (mut p, w) = walks();
    let join = lists::prepend(&mut p, w.list);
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

/// Declares `tree(n, k)`, which lists the leaves of a tree of depth `n` from
/// left to right, numbered from `k`. It joins the lists of its two halves, for
/// `2^n` leaves.
///
/// If `effect` is given, each leaf is passed to it first.
fn declare_leaf_list(p: &mut Program, w: &Walks, effect: Option<FnId>) -> FnId {
    let join = lists::prepend(p, w.list);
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

/// Declares a function that returns the first element of `tree(n, 0)`, or zero
/// if it is empty.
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

/// If only the first element of a joined list is read, a copy of its definition
/// returns just that element. The copy reads the second half only if the first
/// is empty.
///
/// In a tree of depth 30, which has a billion leaves, it finds the first in 30
/// calls.
#[test]
fn builds_only_first_element() {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let first = first_leaf(&mut p, &w, tree);
    crate::fixture::enter(&mut p, &[first]);
    validate(&p).unwrap();
    let original = p.clone();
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

/// `nodes` lists each node before its children. Reading the first element stops
/// at the root.
#[test]
fn builds_nothing_after_first_element() {
    let (mut p, w) = walks();
    let join = lists::prepend(&mut p, w.list);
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

/// A definition that calls an external may have an effect for each element, so
/// it must build its whole list.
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

/// The arguments for the step of a fold: the element, the bound, the list built
/// so far, the rest, the fold itself and the append to use.
#[derive(Clone, Copy)]
struct Step {
    element: Atom,
    bound: Atom,
    built: Atom,
    rest: Atom,
    walk: FnId,
    append: FnId,
}

/// Declares `name(list, bound, built)`, a fold that calls `step` for each
/// element in order. `keep_if` and `map` have this form.
fn fold_walk(
    p: &mut Program,
    w: &Walks,
    name: &str,
    step: impl Fn(&mut Builder<'_>, Step) -> Atom + Copy,
) -> FnId {
    let append = lists::append(p, w.list);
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

/// Declares `kept`, a filter for the elements that are at least the bound.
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

/// Declares `bumped`, a map that adds one to each element.
fn bumped(p: &mut Program, w: &Walks) -> FnId {
    let succ = w.succ;
    fold_walk(p, w, "bumped", move |b, s| {
        let next = b.con(succ, &[s.element]);
        let more = b.call(s.append, &[s.built, next]);
        b.call(s.walk, &[s.rest, s.bound, more])
    })
}

/// Declares `upto`, which returns the elements before the first one that is at
/// least the bound. It can stop before the end of its list.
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

/// Declares a function that returns the first element of
/// `walk(tree(n, 0), bound, [])`, or zero.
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

/// Checks that reading the first element of `walk` over `tree` calls the
/// combined copy `name`.
///
/// The copy must agree with the original on small trees, and return the
/// expected value for a tree with a billion leaves.
fn walked_no_further(walk: fn(&mut Program, &Walks) -> FnId, name: &str, deep: DeepTreeCase) {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let walk = walk(&mut p, &w);
    let first = first_walked(&mut p, &w, tree, walk);
    crate::fixture::enter(&mut p, &[first]);
    validate(&p).unwrap();
    let original = p.clone();
    // The call of the walk is redirected to the copy. Nothing reads the tree
    // then, so cleanup removes it.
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

/// The first element of a filtered join comes from the first list, or from the
/// second if the filter keeps nothing of the first.
///
/// The filter can therefore run inside the definition that joins them, on each
/// list separately.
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

/// `upto` may stop inside the first list, and must then ignore the second. It
/// can't run on each list separately, so the whole list is built.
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

/// Declares `any_from(list, bound)`, which returns whether an element is at
/// least `bound`. It stops at the first one.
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

/// A search of a joined list returns the result for the first list, or if that
/// finds nothing, for the second. It can therefore run inside the definition
/// that joins them.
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

/// Declares `grown(n)`. `grown(0)` is `[0]`, and `grown(n + 1)` is `grown(n)`
/// with its own first element appended. The first half of the join is therefore
/// also read by a match.
fn declare_grown(p: &mut Program, w: &Walks) -> FnId {
    let join = lists::prepend(p, w.list);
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

/// The search still runs inside the join. The match on the first half must read
/// the list itself and not the result of the search.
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
    crate::normalize::inline_with_identities(&mut p, crate::InlineLimits::default());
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
fn a_reversal_counts_both_the_constructed_prefix_and_the_constant_tail() {
    for tail_length in [7, 8] {
        let (mut p, w) = walks();
        let tail = w.list_of(&p, &vec![2; tail_length]);
        let entry = p.declare("reverse", &[w.nat, w.list], w.list);
        p.define(entry, |b, args| {
            let id = b.value(w.list, &tail).unwrap();
            let rest = b.known(id);
            let list = b.con(w.cons, &[args[0], rest]);
            b.call(w.reverse, &[list, args[1]])
        });
        p.set_entry(entry);
        let original = p.clone();
        crate::normalize::inline_with_identities(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, entry).contains(&w.reverse), tail_length == 8);
        let args = vec![crate::tests::nat(&p, w.nat, 4), w.list_of(&p, &[5, 6])];
        assert_eq!(
            run(&p, entry, args.clone(), &mut vec![]),
            run(&original, entry, args, &mut vec![])
        );
    }
}

#[test]
fn two_readers_share_a_filter_only_when_both_finish_it() {
    let (mut p, w) = walks();
    let kept = filter_at_least(&mut p, &w);
    let length = lists::length(&mut p, w.list, w.nat);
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
    let length = lists::length(&mut p, w.list, w.nat);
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
fn counts_a_known_spine_without_skipping_effects_or_guessing_a_tail() {
    for (tail_length, folded) in [(None, false), (Some(6), true), (Some(7), false)] {
        let (mut p, w) = walks();
        let length = lists::length(&mut p, w.list, w.nat);
        let first = p.declare("first!", &[], w.nat);
        let second = p.declare("second!", &[], w.nat);
        let main = p.declare("main", &[w.list], w.nat);
        let values = tail_length.map(|n| w.list_of(&p, &vec![4; n]));
        p.define(main, |b, args| {
            let a = b.call(first, &[]);
            let c = b.call(second, &[]);
            let tail = values.map_or(args[0], |values| {
                let packed = b.value(w.list, &values).unwrap();
                b.known(packed)
            });
            let rest = b.con(w.cons, &[c, tail]);
            let list = b.con(w.cons, &[a, rest]);
            b.call(length, &[list])
        });
        p.set_entry(main);
        crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&length), !folded);
        let mut trace = vec![];
        let arg = w.list_of(&p, &[1]);
        let count = run(&p, main, vec![arg], &mut trace);
        let expected = 2 + u64::try_from(tail_length.unwrap_or(1)).unwrap();
        assert_eq!(count, crate::tests::nat(&p, w.nat, expected));
        assert_eq!(trace, [first, second]);
    }
}

#[test]
fn expands_a_fold_over_a_constant_within_the_same_length_limit() {
    for length in [8u8, 9] {
        let (mut p, w) = walks();
        let main = p.declare("main", &[w.nat], w.nat);
        let values = w.list_of(&p, &vec![2; usize::from(length)]);
        p.define(main, |b, args| {
            let constant = b.value(w.list, &values).unwrap();
            let list = b.known(constant);
            b.call(w.total, &[list, args[0]])
        });
        p.set_entry(main);
        crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&w.total), length > 8);
        let n = |i| crate::tests::nat(&p, w.nat, i);
        assert_eq!(
            run(&p, main, vec![n(3)], &mut vec![]),
            n(3 + 2 * u64::from(length))
        );
    }
}

fn first_over(p: &mut Program, w: &Walks, result: TypeId, visit: FnId) -> FnId {
    let (ok, error) = (p.ctor_at(result, 0), p.ctor_at(result, 1));
    let find = p.declare("find", &[w.list, w.nat], result);
    p.define(find, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                let missing = b.con(w.false_, &[]);
                return b.con(error, &[missing]);
            }
            b.call(visit, &[fields[0]]);
            let hit = b.call(w.less_than, &[args[1], fields[0]]);
            b.match_(hit, w.bool_, |b, ctor, _| {
                if ctor == w.true_ {
                    b.con(ok, &[fields[0]])
                } else {
                    b.call(find, &[fields[1], args[1]])
                }
            })
        })
    });
    find
}

#[test]
fn expands_a_search_only_for_known_elements_and_stops_at_the_first_hit() {
    for known in [true, false] {
        let (mut p, w) = walks();
        let result = p.declare_type("Result");
        p.define_type(
            result,
            &[
                constructor("Ok", &[w.nat]),
                constructor("Error", &[w.bool_]),
            ],
        );
        let (ok, error) = (p.ctor_at(result, 0), p.ctor_at(result, 1));
        let visit = p.declare("visit!", &[w.nat], w.nat);
        let find = first_over(&mut p, &w, result, visit);
        let main = p.declare("main", &[w.nat, w.nat], result);
        p.define(main, |b, args| {
            let mut list = b.con(w.nil, &[]);
            for number in [5, 3] {
                let value = b.number(w.nat, number).unwrap();
                let element = b.known(value);
                list = b.con(w.cons, &[element, list]);
            }
            let first = if known { b.con(w.zero, &[]) } else { args[0] };
            let list = b.con(w.cons, &[first, list]);
            b.call(find, &[list, args[1]])
        });
        p.set_entry(main);
        crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&find), !known);
        let n = |i| crate::tests::nat(&p, w.nat, i);
        let mut trace = vec![];
        let hit = Value(ok, vec![n(3)]);
        assert_eq!(run(&p, main, vec![n(0), n(2)], &mut trace), hit);
        assert_eq!(trace, [visit, visit]);
        trace.clear();
        let missing = Value(error, vec![Value(w.false_, vec![])]);
        assert_eq!(run(&p, main, vec![n(0), n(5)], &mut trace), missing);
        assert_eq!(trace, [visit, visit, visit]);
    }
}

#[test]
fn bounds_copies_of_the_step_of_a_short_fold() {
    for length in [4_u8, 8] {
        let (mut p, w) = walks();
        let step = p.declare("step", &[w.nat, w.nat], w.nat);
        p.define(step, |b, args| {
            let sum = b.call(w.add, args);
            (0..15).fold(sum, |n, _| b.con(w.succ, &[n]))
        });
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
        let main = p.declare("main", &[w.nat], w.nat);
        let values = w.list_of(&p, &vec![1; usize::from(length)]);
        p.define(main, |b, args| {
            let id = b.value(w.list, &values).unwrap();
            let list = b.known(id);
            b.call(fold, &[list, args[0]])
        });
        p.set_entry(main);
        crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(callees(&p, main).contains(&fold), length == 8);
        let n = |i| crate::tests::nat(&p, w.nat, i);
        assert_eq!(
            run(&p, main, vec![n(2)], &mut vec![]),
            n(2 + 16 * u64::from(length))
        );
    }
}

#[test]
fn keeps_a_fold_that_also_walks_each_suffix() {
    let (mut p, w) = walks();
    let fold = p.declare("suffix_totals", &[w.list, w.nat], w.nat);
    p.define(fold, |b, args| {
        b.match_(args[0], w.list, |b, ctor, fields| {
            if ctor == w.nil {
                return args[1];
            }
            let next = b.call(w.total, &[fields[1], args[1]]);
            b.call(fold, &[fields[1], next])
        })
    });
    let main = p.declare("main", &[w.nat], w.nat);
    let values = w.list_of(&p, &[1, 2, 3, 4]);
    p.define(main, |b, args| {
        let id = b.value(w.list, &values).unwrap();
        let list = b.known(id);
        b.call(fold, &[list, args[0]])
    });
    p.set_entry(main);
    crate::normalize_with_limits(&mut p, crate::InlineLimits::default());
    validate(&p).unwrap();
    assert!(callees(&p, main).contains(&fold));
    let n = |i| crate::tests::nat(&p, w.nat, i);
    assert_eq!(run(&p, main, vec![n(1)], &mut vec![]), n(21));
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
    let append = lists::append(p, w.list);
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

/// The step of [`repeated_transform`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Change {
    /// Adds one to the first field of an item with `numbers` fields.
    Pure { numbers: usize },
    /// Does the same to an item with two fields, after an effect.
    Effect,
}

/// Declares `repeat(count, items)`, which applies `step` to every item `count`
/// times. Also returns a list of three items to run it on.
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
    let append = lists::append(&mut p, w.list);
    let length = lists::length(&mut p, w.list, w.nat);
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
        // The interpreter returns zero for an external. Replace the length
        // check with the identity, which is what it does for small numbers.
        if !stop {
            let check = super::named(&p, crate::Intrinsic::AsLength.symbol());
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
        let length = lists::length(&mut p, w.list, w.nat);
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
        let put = lists::replace(&mut p, w.list, w.nat);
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
        let put = lists::replace(&mut p, w.list, w.nat);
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

/// Returns the last element of a list of exactly `count` elements, in a list.
/// Returns an empty list for any other length.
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

/// The walk is copied once for each length. A length of 400 would need too many
/// copies.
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

/// Two readers of the same walk, one for two elements and one for one element.
/// If `rest` is set, the second also returns the elements after the first, so
/// it needs the list.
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

/// The use of the bytes that a program reads into an empty list.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Reading {
    /// Returns the earlier list with the bytes joined after it, then the bytes,
    /// then the list again.
    Joined,
    /// Does the same, but calls something between the read and the join.
    Interrupted,
    /// Joins the bytes after a list that is built from the count of the read.
    JoinedLater,
    /// Joins the bytes before the earlier list.
    Unjoined,
    /// Joins the bytes, but evaluates more after the match on the read.
    Whole,
}

/// Declares an entry that calls `(chunk, n) = read!([], room)` and uses `chunk`
/// as `reading` says.
fn host_reading(reading: Reading) -> (Program, Walks, FnId, FnId) {
    let (mut p, w) = walks();
    let prepend = lists::prepend(&mut p, w.list);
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
    let reads = crate::filled::host_reads(p, &p.recognised());
    reads.iter().map(|read| read.place).collect()
}

/// Gives `read` a body that acts like a host. It returns its list with the
/// count added at the end.
fn play_host(p: &mut Program, w: &Walks, read: FnId) {
    let result = p.function(read).result;
    let filled = p.ctor_at(result, 0);
    let prepend = lists::prepend(p, w.list);
    p.define(read, |b, args| {
        let empty = b.con(w.nil, &[]);
        let chunk = b.con(w.cons, &[args[1], empty]);
        let all = b.call(prepend, &[args[0], chunk]);
        b.con(filled, &[all, args[1]])
    });
}

/// The read appends to the earlier list. The program must still see the same
/// earlier list, bytes and joined list, although all three now come from the
/// list that the read returns.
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

#[derive(Clone, Copy)]
enum Lookup {
    Fixed,
    Wrapped,
    Changing,
    Shared,
    Effectful,
}

fn steps(b: &mut Builder<'_>, w: &Walks, mut item: Atom, length: usize, mut list: Atom) -> Atom {
    for _ in 0..length {
        list = b.con(w.cons, &[item, list]);
        item = b.con(w.succ, &[item]);
    }
    list
}

fn lookup(case: Lookup, length: usize) -> (Program, FnId, Walks) {
    let (mut p, w) = walks();
    let drop = lists::drop(&mut p, w.list, w.nat);
    let miss = p.declare("miss!", &[], w.nat);
    let hit = p.declare("hit!", &[], w.nat);
    let observe = p.declare("observe!", &[w.list], w.nat);
    let walk = p.declare("walk", &[w.nat; 3], w.nat);
    p.define(walk, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, rest| {
            if ctor == w.zero {
                return args[1];
            }
            let first = match case {
                Lookup::Changing => args[0],
                _ => args[2],
            };
            let empty = b.con(w.nil, &[]);
            let list = steps(b, &w, first, length, empty);
            if matches!(case, Lookup::Shared) {
                b.call(observe, &[list]);
            }
            let suffix = b.call(drop, &[list, rest[0]]);
            let value = b.match_(suffix, w.list, |b, tag, fields| {
                if tag == w.nil {
                    let zero = b.call(miss, &[]);
                    return b.con(w.succ, &[zero]);
                }
                if matches!(case, Lookup::Effectful) {
                    b.call(hit, &[]);
                }
                if matches!(case, Lookup::Wrapped) {
                    return b.con(w.succ, &[fields[0]]);
                }
                fields[0]
            });
            let sum = b.call(w.add, &[args[1], value]);
            b.call(walk, &[rest[0], sum, args[2]])
        })
    });
    p.set_entry(walk);
    (p, drop, w)
}

#[test]
fn selects_from_a_fixed_list_and_runs_the_fallback_only_on_a_miss() {
    use Lookup::{Changing, Effectful, Fixed, Shared, Wrapped};
    for (case, length, eliminate) in [
        (Fixed, 1, true),
        (Wrapped, 4, true),
        (Fixed, 8, true),
        (Fixed, 9, false),
        (Changing, 4, false),
        (Shared, 4, false),
        (Effectful, 4, false),
    ] {
        let (mut p, drop, w) = lookup(case, length);
        let original = p.clone();
        crate::lift::invariant::lift(&mut p);
        validate(&p).unwrap();
        crate::cleanup::cleanup(&mut p);
        validate(&p).unwrap();
        let walk = p.entry();
        assert_eq!(super::calls_to(&p, walk, drop), usize::from(!eliminate));
        let body = p.function(walk).body().unwrap();
        let builds = crate::walk::within(&p, body).any(|e| p.constructor_of(e) == Some(w.cons));
        assert_eq!(builds, !eliminate);
        assert_eq!(p.functions().len(), original.functions().len());
        for n in [0, 1, 2, 4, 8, 10] {
            let args = [n, 0, 2].map(|i| crate::tests::nat(&p, w.nat, i)).to_vec();
            let mut trace = vec![];
            let expected = run(&original, walk, args.clone(), &mut trace);
            let mut observed = vec![];
            assert_eq!(run(&p, walk, args, &mut observed), expected);
            assert_eq!(observed, trace);
        }
    }
}

#[test]
fn dropping_a_constant_prefix_reuses_existing_cells_only_on_short_lists() {
    for (prefix, packed, eliminate) in [
        (1, 0, true),
        (1, 2, false),
        (2, 6, true),
        (2, 7, false),
        (8, 0, true),
        (9, 0, false),
    ] {
        let (mut p, w) = walks();
        let drop = lists::drop(&mut p, w.list, w.nat);
        let two = p.intern_number(w.nat, 2).unwrap();
        let tail = w.list_of(&p, &vec![3; packed]);
        let entry = p.declare("suffix", &[w.nat], w.list);
        p.define(entry, |b, args| {
            let value = b.value(w.list, &tail).unwrap();
            let rest = b.known(value);
            let list = steps(b, &w, args[0], prefix, rest);
            let count = b.known(two);
            b.call(drop, &[list, count])
        });
        p.set_entry(entry);
        let original = p.clone();
        crate::normalize::identities(&mut p);
        validate(&p).unwrap();
        assert_eq!(super::calls_to(&p, entry, drop), usize::from(!eliminate));
        for n in [0, 3] {
            let args = vec![crate::tests::nat(&p, w.nat, n)];
            let expected = run(&original, entry, args.clone(), &mut vec![]);
            assert_eq!(run(&p, entry, args, &mut vec![]), expected);
        }
    }
}

#[derive(Clone, Copy)]
enum Otherwise {
    Keep,
    Drop,
    Double,
}
fn conditional_builder(
    p: &mut Program,
    w: &Walks,
    append: FnId,
    join: FnId,
    other: Otherwise,
) -> FnId {
    let build = p.declare("build", &[w.bool_, w.list, w.nat], w.list);
    p.define(build, |b, args| {
        let chosen = b.match_(args[0], w.bool_, |b, ctor, _| {
            if ctor == w.true_ {
                return b.call(append, &[args[1], args[2]]);
            }
            match other {
                Otherwise::Keep => args[1],
                Otherwise::Drop => b.con(w.nil, &[]),
                Otherwise::Double => b.call(join, &[args[1], args[1]]),
            }
        });
        b.call(append, &[chosen, args[2]])
    });
    build
}

/// A conditional binding can carry the seed through to the next append.
/// If one branch drops it or reads it twice, the join must stay outside.
#[test]
fn passes_a_prefix_through_agreeing_builder_arms_only() {
    for other in [Otherwise::Keep, Otherwise::Drop, Otherwise::Double] {
        let (mut p, w) = walks();
        let append = lists::append(&mut p, w.list);
        let join = lists::prepend(&mut p, w.list);
        let build = conditional_builder(&mut p, &w, append, join, other);
        let caller = p.declare("caller", &[w.bool_, w.list, w.nat], w.list);
        p.define(caller, |b, args| {
            let empty = b.con(w.nil, &[]);
            let suffix = b.call(build, &[args[0], empty, args[2]]);
            b.call(join, &[args[1], suffix])
        });
        crate::fixture::enter(&mut p, &[caller]);
        let original = p.clone();
        crate::seed::seed(&mut p);
        validate(&p).unwrap();
        let retained = usize::from(!matches!(other, Otherwise::Keep));
        assert_eq!(super::calls_to(&p, caller, join), retained);
        for tag in [w.true_, w.false_] {
            let args = vec![
                Value(tag, vec![]),
                w.list_of(&p, &[3, 5]),
                crate::tests::nat(&p, w.nat, 7),
            ];
            let expected = run(&original, caller, args.clone(), &mut vec![]);
            assert_eq!(run(&p, caller, args, &mut vec![]), expected);
        }
    }
}

fn needs_whole_join(name: &str, step: impl Fn(&mut Builder<'_>, Step, &Walks) -> Atom + Copy) {
    let (mut p, w) = walks();
    let tree = declare_leaf_list(&mut p, &w, None);
    let walk = fold_walk(&mut p, &w, name, |b, s| step(b, s, &w));
    let first = first_walked(&mut p, &w, tree, walk);
    crate::fixture::enter(&mut p, &[first]);
    let args = [2, 2].map(|n| crate::tests::nat(&p, w.nat, n));
    let expected = run(&p, first, args.to_vec(), &mut vec![]);
    assert_eq!(expected, crate::tests::nat(&p, w.nat, 2));
    crate::head::heads(&mut p);
    validate(&p).unwrap();
    assert_eq!(run(&p, first, args.to_vec(), &mut vec![]), expected);
}

/// A reader can append only the final element, even though every path
/// continues on the tail. Splitting the input would create extra ends.
#[test]
fn a_walk_that_tests_the_tail_needs_the_whole_join() {
    needs_whole_join("last", |b, step, w| {
        b.match_(step.rest, w.list, |b, ctor, _| {
            let built = if ctor == w.nil {
                b.call(step.append, &[step.built, step.element])
            } else {
                step.built
            };
            b.call(step.walk, &[step.rest, step.bound, built])
        })
    });
}

/// A later step can discard the prefix already accumulated. Running on
/// the left half alone would return zero before reaching the replacement.
#[test]
fn a_walk_that_replaces_prior_appends_needs_the_whole_join() {
    needs_whole_join("replace", |b, s, w| {
        let small = b.call(w.less_than, &[s.element, s.bound]);
        b.match_(small, w.bool_, |b, ctor, _| {
            if ctor == w.true_ {
                let more = b.call(s.append, &[s.built, s.element]);
                b.call(s.walk, &[s.rest, s.bound, more])
            } else {
                let empty = b.con(w.nil, &[]);
                b.con(w.cons, &[s.element, empty])
            }
        })
    });
}

#[test]
fn stops_filter_with_a_conditional_accumulator() {
    walked_no_further(
        |p, w| {
            fold_walk(p, w, "conditional", |b, s| {
                let small = b.call(w.less_than, &[s.element, s.bound]);
                let next = b.match_(small, w.bool_, |b, ctor, _| {
                    if ctor == w.true_ {
                        s.built
                    } else {
                        b.call(s.append, &[s.built, s.element])
                    }
                });
                b.call(s.walk, &[s.rest, s.bound, next])
            })
        },
        "tree+conditional",
        DeepTreeCase {
            bound: 5,
            expected: 5,
        },
    );
}

/// Both alternatives must advance the same parameter by one, regardless
/// of which element they choose. A wrapper may reorder the arguments.
#[test]
fn counts_conditional_appends_and_forwards_the_length() {
    for skip in [false, true] {
        let (mut p, w) = walks();
        let pair = p.declare_type("Pair");
        p.define_type(pair, &[constructor("Pair", &[w.bool_, w.list])]);
        let result = p.ctor_at(pair, 0);
        let append = lists::append(&mut p, w.list);
        let build = p.declare("build", &[w.nat, w.bool_, w.list], pair);
        p.define(build, |b, args| {
            b.match_(args[0], w.nat, |b, ctor, fields| {
                if ctor == w.zero {
                    return b.con(result, &[args[1], args[2]]);
                }
                let next = b.match_(args[1], w.bool_, |b, tag, _| {
                    if tag == w.true_ {
                        b.call(append, &[args[2], args[0]])
                    } else if skip {
                        args[2]
                    } else {
                        b.call(append, &[args[2], fields[0]])
                    }
                });
                b.call(build, &[fields[0], args[1], next])
            })
        });
        let wrapper = p.declare("wrapper", &[w.list, w.bool_, w.nat], pair);
        p.define(wrapper, |b, args| {
            b.call(build, &[args[2], args[1], args[0]])
        });
        p.set_entry(wrapper);
        validate(&p).unwrap();
        let slices = vec![vec![]; p.functions().len()];
        let facts = crate::returned_lengths::infer(&p, &slices, &p.recognised());
        assert_eq!(facts[build.index()].builder(), (!skip).then_some((2, 0)));
        let field = facts[wrapper.index()].counted_field();
        assert_eq!(field.map(|f| (f.onto, f.count)), (!skip).then_some((0, 2)));
    }
}

/// One arm returns the list after the first write and the other writes there again. The
/// second write has to go to the new list, as the old one is otherwise copied.
#[test]
fn writes_again_to_the_latest_version_of_a_list() {
    let (mut p, w) = walks();
    let replace = lists::replace(&mut p, w.list, w.nat);
    let update = p.declare("update", &[w.list, w.nat, w.nat], w.list);
    p.define(update, |b, args| {
        let (xs, at, value) = (args[0], args[1], args[2]);
        let zero = b.con(w.zero, &[]);
        let cleared = b.call(replace, &[xs, at, zero]);
        b.match_(value, w.nat, |b, _, fields| {
            if fields.is_empty() {
                return cleared;
            }
            b.call(replace, &[xs, at, value])
        })
    });
    crate::fixture::enter(&mut p, &[update]);
    validate(&p).unwrap();
    let original = p.clone();
    crate::rewritten::rewritten(&mut p);
    validate(&p).unwrap();
    let rendered = p.render();
    assert!(rendered.contains("replace(v4, v1, v2)"), "{rendered}");
    for (values, at, value) in [
        (&[][..], 0, 1),
        (&[7, 8][..], 1, 0),
        (&[7, 8], 1, 9),
        (&[7], 3, 9),
    ] {
        let args = vec![
            w.list_of(&original, values),
            crate::tests::nat(&original, w.nat, at),
            crate::tests::nat(&original, w.nat, value),
        ];
        let expected = run(&original, update, args.clone(), &mut vec![]);
        assert_eq!(run(&p, update, args, &mut vec![]), expected);
    }
}
