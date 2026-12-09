mod placements;

use super::{Containment, DestinationResult, ResultField};
use crate::{Builder, CtorId, FnId, Program, TypeId, constructor, fixture};

struct Lists {
    program: Program,
    nat: TypeId,
    list: TypeId,
    empty: CtorId,
    push: CtorId,
}

impl Lists {
    fn new() -> Self {
        let fixture::Library {
            mut program, nat, ..
        } = fixture::Library::new();
        let list = program.declare_type("List");
        program.define_type(
            list,
            &[constructor("Empty", &[]), constructor("Push", &[nat, list])],
        );
        Self {
            empty: program.ctor_at(list, 0),
            push: program.ctor_at(list, 1),
            program,
            nat,
            list,
        }
    }

    fn report(&mut self, id: FnId) -> Vec<DestinationResult> {
        self.program.set_entry(id);
        crate::validate(&self.program).expect("valid Barb fixture");
        let facts = self.program.analyze();
        crate::pieces::result_storage(&self.program, &facts)
            .destinations
            .results[id.index()]
        .clone()
    }
}

fn result(fields: &[ResultField], parameters: &[usize]) -> DestinationResult {
    DestinationResult {
        fields: fields.into(),
        storage: match *parameters {
            [] => Containment::Fresh,
            [at] => Containment::InParameter(at),
            _ => Containment::Unknown,
        },
    }
}

#[test]
fn transfers_fresh_storage_through_a_call() {
    let Lists {
        mut program,
        nat,
        list,
        empty,
        push,
    } = Lists::new();
    let prepend = program.declare("prepend", &[nat, list], list);
    program.define(prepend, |b, args| b.con(push, args));
    let build = program.declare("build", &[nat], list);
    program.define(build, |b, args| {
        let tail = b.con(empty, &[]);
        b.call(prepend, &[args[0], tail])
    });
    let mut lists = Lists {
        program,
        nat,
        list,
        empty,
        push,
    };

    assert_eq!(lists.report(prepend), [result(&[], &[1])]);
    assert_eq!(lists.report(build), [result(&[], &[])]);
}

#[derive(Clone, Copy, Debug)]
enum Escape {
    Return,
    Slice,
    EarlyReturn,
    PreviousGeneration,
}

struct Constructors {
    nat: TypeId,
    list: TypeId,
    empty: CtorId,
    push: CtorId,
    zero: CtorId,
}

impl Escape {
    fn value(self, b: &mut Builder, args: &[crate::Atom], shape: &Constructors) -> crate::Atom {
        let fresh = |b: &mut Builder, tail| b.con(shape.push, &[args[0], tail]);
        match self {
            Self::Return => args[1],
            Self::Slice => b.match_(args[1], shape.list, |b, ctor, fields| {
                if ctor == shape.empty {
                    b.con(shape.empty, &[])
                } else {
                    fields[1]
                }
            }),
            Self::EarlyReturn => b.match_(args[0], shape.nat, |b, ctor, _| {
                if ctor == shape.zero {
                    args[1]
                } else {
                    let empty = b.con(shape.empty, &[]);
                    fresh(b, empty)
                }
            }),
            Self::PreviousGeneration => fresh(b, args[1]),
        }
    }
}

#[test]
fn rejects_returned_members_slices_and_previous_generations() {
    for escape in [
        Escape::Return,
        Escape::Slice,
        Escape::EarlyReturn,
        Escape::PreviousGeneration,
    ] {
        let mut lists = Lists::new();
        let f = lists
            .program
            .declare("owner", &[lists.nat, lists.list], lists.list);
        let shape = Constructors {
            nat: lists.nat,
            list: lists.list,
            empty: lists.empty,
            push: lists.push,
            zero: lists.program.ctor_at(lists.nat, 0),
        };
        // The incoming list is a member of a destination the owner proposes to reset.
        lists
            .program
            .define(f, |b, args| escape.value(b, args, &shape));
        let results = lists.report(f);
        match escape {
            Escape::Return => assert!(results.is_empty(), "{escape:?}"),
            Escape::Slice => assert_eq!(
                results,
                [DestinationResult {
                    fields: Box::new([]),
                    storage: Containment::Borrows(1),
                }]
            ),
            _ => assert_eq!(results, [result(&[], &[1])], "{escape:?}"),
        }
    }
}

#[test]
fn keeps_a_stored_member_dependency_at_its_parent() {
    let Lists {
        mut program,
        nat,
        list,
        empty,
        push,
    } = Lists::new();
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[list, list])]);
    let fields = program.ctor_at(pair, 0);
    let owner = program.declare("owner", &[nat, list], pair);
    program.define(owner, |b, args| {
        let tail = b.con(empty, &[]);
        let child = b.con(push, &[args[0], tail]);
        b.con(fields, &[child, args[1]])
    });

    let mut lists = Lists {
        program,
        nat,
        list,
        empty,
        push,
    };
    assert_eq!(
        lists.report(owner),
        [
            result(&[], &[1]),
            result(
                &[ResultField {
                    constructor: fields,
                    index: 0
                }],
                &[]
            ),
        ]
    );
}
