use super::Lists;
use crate::{Atom, Builder, CtorId, FnId, Reset, ResultField, constructor};

struct BuilderCalls {
    lists: Lists,
    build: FnId,
    first: FnId,
    tail: FnId,
}

impl BuilderCalls {
    fn new() -> Self {
        let mut lists = Lists::new();
        let p = &mut lists.program;
        let build = p.declare("build", &[lists.nat, lists.list], lists.list);
        p.define(build, |b, args| b.con(lists.push, args));
        let first = p.declare("first", &[lists.list], lists.nat);
        let zero = p.ctor_at(lists.nat, 0);
        p.define(first, |b, args| {
            b.match_(args[0], lists.list, |b, ctor, fields| {
                if ctor == lists.empty {
                    b.con(zero, &[])
                } else {
                    fields[0]
                }
            })
        });
        let tail = p.declare("tail", &[lists.list], lists.list);
        p.define(tail, |b, args| {
            b.match_(args[0], lists.list, |b, ctor, fields| {
                if ctor == lists.empty {
                    b.con(lists.empty, &[])
                } else {
                    fields[1]
                }
            })
        });
        Self {
            lists,
            build,
            first,
            tail,
        }
    }

    fn report(&mut self, caller: FnId, builder: FnId) -> Vec<(Box<[ResultField]>, Reset)> {
        let program = &mut self.lists.program;
        program.set_entry(caller);
        crate::validate(program).expect("valid placement fixture");
        crate::pieces::result_storage(program, &program.analyze())
            .destinations
            .calls
            .into_iter()
            .filter(|call| call.caller == caller && call.callee == builder)
            .map(|call| (call.fields, call.reset))
            .collect()
    }
}

#[derive(Clone, Copy, Debug)]
enum Use {
    ReadEmpty,
    ReadFresh,
    ReadParameter,
    Return,
    Slice,
    Early,
    KeepPrevious,
}

struct Caller {
    empty: CtorId,
    push: CtorId,
    zero: CtorId,
    build: FnId,
    first: FnId,
    tail: FnId,
    nat: crate::TypeId,
}

impl Use {
    fn body(self, b: &mut Builder, args: &[Atom], site: &Caller) -> Atom {
        let empty = b.con(site.empty, &[]);
        let acc = match self {
            Self::ReadParameter => args[1],
            Self::ReadFresh | Self::KeepPrevious => b.con(site.push, &[args[0], empty]),
            _ => empty,
        };
        let built = b.call(site.build, &[args[0], acc]);
        match self {
            Self::Return => built,
            Self::Slice => b.call(site.tail, &[built]),
            Self::Early => b.match_(args[0], site.nat, |_, ctor, _| {
                if ctor == site.zero { built } else { empty }
            }),
            Self::KeepPrevious => {
                let _ = b.call(site.first, &[acc]);
                b.call(site.first, &[built])
            }
            _ => b.call(site.first, &[built]),
        }
    }
}

#[test]
fn checks_accumulator_ownership_and_result_escape() {
    for (use_, expected) in [
        (Use::ReadEmpty, None),
        (Use::ReadFresh, None),
        (Use::ReadParameter, Some(Reset::AccumulatorNotFresh)),
        (Use::Return, Some(Reset::Returned)),
        (Use::Slice, Some(Reset::MemberEscapes)),
        (Use::Early, Some(Reset::Returned)),
        (Use::KeepPrevious, Some(Reset::AccumulatorShared)),
    ] {
        let (calls, caller) = scenario(use_);
        let mut calls = calls;
        let results = calls.report(caller, calls.build);
        let [(path, reset)] = results.as_slice() else {
            panic!("{use_:?}: {results:?}")
        };
        assert!(path.is_empty());
        if let Some(expected) = expected {
            assert_eq!(*reset, expected, "{use_:?}");
        } else {
            assert!(matches!(reset, Reset::After(_)), "{use_:?}: {reset:?}");
        }
    }
}

fn scenario(use_: Use) -> (BuilderCalls, FnId) {
    let mut calls = BuilderCalls::new();
    let Lists {
        program,
        nat,
        list,
        empty,
        push,
    } = &mut calls.lists;
    let result = match use_ {
        Use::Return | Use::Slice | Use::Early => *list,
        _ => *nat,
    };
    let caller = program.declare("owner", &[*nat, *list], result);
    let site = Caller {
        empty: *empty,
        push: *push,
        zero: program.ctor_at(*nat, 0),
        build: calls.build,
        first: calls.first,
        tail: calls.tail,
        nat: *nat,
    };
    program.define(caller, |b, args| use_.body(b, args, &site));
    (calls, caller)
}

#[test]
fn rejects_storing_a_member_in_a_returned_container() {
    let mut calls = BuilderCalls::new();
    let Lists {
        program,
        nat,
        list,
        empty,
        ..
    } = &mut calls.lists;
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[*list, *list])]);
    let fields = program.ctor_at(pair, 0);
    let owner = program.declare("owner", &[*nat, *list], pair);
    program.define(owner, |b, args| {
        let acc = b.con(*empty, &[]);
        let member = b.call(calls.build, &[args[0], acc]);
        b.con(fields, &[args[1], member])
    });
    assert_eq!(
        calls.report(owner, calls.build),
        [(Vec::new().into_boxed_slice(), Reset::Stored)]
    );
}

#[test]
fn checks_the_two_results_independently() {
    let mut calls = BuilderCalls::new();
    let (producer, fields, pair) = two_results(&mut calls);
    let Lists {
        program,
        nat,
        list,
        empty,
        ..
    } = &mut calls.lists;
    let owner = program.declare("owner", &[*nat, *list], *list);
    program.define(owner, |b, args| {
        let acc = b.con(*empty, &[]);
        let both = b.call(producer, &[args[0], acc, args[1]]);
        b.match_(both, pair, |b, _, parts| {
            let _ = b.call(calls.first, &[parts[0]]);
            parts[1]
        })
    });
    let candidate = calls.report(owner, producer);
    assert!(matches!(candidate.as_slice(), [(path, Reset::After(_))]
        if **path == [ResultField { constructor: fields, index: 0 }]));
}

fn two_results(calls: &mut BuilderCalls) -> (FnId, CtorId, crate::TypeId) {
    let Lists {
        program, nat, list, ..
    } = &mut calls.lists;
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[*list, *list])]);
    let fields = program.ctor_at(pair, 0);
    let producer = program.declare("build_and_slice", &[*nat, *list, *list], pair);
    program.define(producer, |b, args| {
        let built = b.call(calls.build, &[args[0], args[1]]);
        let cut = b.call(calls.tail, &[args[2]]);
        b.con(fields, &[built, cut])
    });
    (producer, fields, pair)
}

#[test]
fn rejects_a_second_storage_parameter_in_the_same_result() {
    let mut calls = BuilderCalls::new();
    let Lists {
        program,
        nat,
        list,
        empty,
        ..
    } = &mut calls.lists;
    let forest = program.declare_type("Forest");
    program.define_type(
        forest,
        &[
            constructor("Empty", &[]),
            constructor("More", &[*list, forest]),
        ],
    );
    let more = program.ctor_at(forest, 1);
    let producer = program.declare("add_branch", &[*nat, *list, forest], forest);
    program.define(producer, |b, args| {
        let built = b.call(calls.build, &[args[0], args[1]]);
        b.con(more, &[built, args[2]])
    });
    let caller = program.declare("owner", &[*nat, forest], *nat);
    program.define(caller, |b, args| {
        let acc = b.con(*empty, &[]);
        let both = b.call(producer, &[args[0], acc, args[1]]);
        b.match_(both, forest, |b, ctor, fields| {
            if ctor == more {
                b.call(calls.first, &[fields[0]])
            } else {
                args[0]
            }
        })
    });
    let report = calls.report(caller, producer);
    assert!(matches!(report.as_slice(), [(path, Reset::OutsideStorage)] if path.is_empty()));
}

#[test]
fn builds_through_a_product_accumulator() {
    let mut calls = BuilderCalls::new();
    let Lists {
        program,
        list,
        nat,
        empty,
        ..
    } = &mut calls.lists;
    let state = program.declare_type("State");
    program.define_type(state, &[constructor("State", &[*list, *nat])]);
    let state_value = program.ctor_at(state, 0);
    let build = program.declare("build_state", &[state], state);
    program.define(build, |b, args| {
        b.match_(args[0], state, |b, _, fields| {
            let extended = b.call(calls.build, &[fields[1], fields[0]]);
            b.con(state_value, &[extended, fields[1]])
        })
    });
    let caller = program.declare("owner", &[*nat], *nat);
    program.define(caller, |b, args| {
        let initial = b.con(*empty, &[]);
        let acc = b.con(state_value, &[initial, args[0]]);
        let extended = b.call(build, &[acc]);
        b.match_(extended, state, |b, _, fields| {
            b.call(calls.first, &[fields[0]])
        })
    });
    assert!(
        matches!(calls.report(caller, build).as_slice(), [(path, Reset::After(_))] if path.is_empty())
    );
}

#[test]
fn avoids_a_source_line_from_a_different_call_signature() {
    let mut lists = Lists::new();
    let program = &mut lists.program;
    let count = program.declare("same_name", &[lists.nat], lists.nat);
    program.define(count, |_, args| args[0]);
    let values = program.declare("same_name", &[lists.list], lists.list);
    program.define(values, |_, args| args[0]);
    let owner = program.declare("owner", &[lists.list], lists.list);
    program.define(owner, |b, args| {
        let value = b.call(values, args);
        b.note_expression(owner, value, "owner.fn", 8);
        value
    });
    program.set_entry(owner);
    let call = program.function(owner).body().unwrap().tail;
    assert_eq!(
        program.expression_location(owner, call),
        Some(("owner.fn", 8))
    );
    assert_eq!(program.destination_location(owner, call), None);
}
