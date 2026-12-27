use super::{ResultField, ReturnedPiece, analyze};
use crate::{CtorId, FnId, Program, TypeId, constructor, fixture};

struct Lists {
    program: Program,
    list: TypeId,
    empty: CtorId,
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
        let empty = program.ctor_at(list, 0);
        Self {
            program,
            list,
            empty,
        }
    }

    fn pieces(&mut self, id: FnId) -> Vec<ReturnedPiece> {
        self.program.set_entry(id);
        let facts = self.program.analyze();
        analyze(&self.program, &|id| facts.sequence_operation(id))[id.index()].clone()
    }
}

#[derive(Clone, Copy)]
enum BackEdge {
    Same,
    Other,
    Fresh,
}

#[test]
fn checks_buffer_sources_on_back_edges() {
    for edge in [BackEdge::Same, BackEdge::Other, BackEdge::Fresh] {
        let Lists {
            mut program,
            list,
            empty,
        } = Lists::new();
        let walk = program.declare("walk", &[list, list, list], list);
        program.define(walk, |b, args| {
            b.match_(args[0], list, |b, ctor, fields| {
                if ctor == empty {
                    return args[1];
                }
                let next = match edge {
                    BackEdge::Same => args[1],
                    BackEdge::Other => args[2],
                    BackEdge::Fresh => b.con(empty, &[]),
                };
                b.call(walk, &[fields[1], next, args[2]])
            })
        });
        let mut lists = Lists {
            program,
            list,
            empty,
        };
        assert_eq!(
            lists.pieces(walk).first().map(|piece| piece.parameter),
            match edge {
                BackEdge::Same => Some(1),
                BackEdge::Other | BackEdge::Fresh => None,
            }
        );
    }
}

#[test]
fn substitutes_through_wrappers_and_multiple_constructors() {
    let mut lists = Lists::new();
    let p = &mut lists.program;
    let wrapper = p.declare_type("Text");
    p.define_type(wrapper, &[constructor("Text", &[lists.list])]);
    let text = p.ctor_at(wrapper, 0);
    let choice = p.declare_type("Choice");
    p.define_type(
        choice,
        &[constructor("Done", &[]), constructor("Kept", &[wrapper])],
    );
    let (done, kept) = (p.ctor_at(choice, 0), p.ctor_at(choice, 1));
    let choose = p.declare("choose", &[lists.list, wrapper], choice);
    p.define(choose, |b, args| {
        b.match_(args[0], lists.list, |b, ctor, _| {
            if ctor == lists.empty {
                b.con(done, &[])
            } else {
                b.con(kept, &[args[1]])
            }
        })
    });
    let forward = p.declare("forward", &[wrapper, lists.list], choice);
    p.define(forward, |b, args| b.call(choose, &[args[1], args[0]]));
    assert_eq!(
        lists.pieces(forward),
        [ReturnedPiece {
            fields: Box::new([
                ResultField {
                    constructor: kept,
                    index: 0
                },
                ResultField {
                    constructor: text,
                    index: 0
                },
            ]),
            parameter: 0,
            whole: true,
        }]
    );
}

#[test]
fn removing_an_element_loses_the_equal_length_fact() {
    let mut lists = Lists::new();
    let p = &mut lists.program;
    let text = p.declare_type("Text");
    p.define_type(text, &[constructor("Text", &[lists.list])]);
    let wrap = p.ctor_at(text, 0);
    let cut = p.declare("cut", &[lists.list], text);
    p.define(cut, |b, args| {
        b.match_(args[0], lists.list, |b, ctor, fields| {
            let kept = if ctor == lists.empty {
                args[0]
            } else {
                fields[1]
            };
            b.con(wrap, &[kept])
        })
    });
    let pieces = lists.pieces(cut);
    assert_eq!(pieces.len(), 1);
    assert!(!pieces[0].whole);
}

#[test]
fn merges_disagreeing_fields_independently() {
    let mut lists = Lists::new();
    let p = &mut lists.program;
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[lists.list, lists.list])]);
    let both = p.ctor_at(pair, 0);
    let choose = p.declare("choose", &[lists.list, lists.list], pair);
    p.define(choose, |b, args| {
        b.match_(args[0], lists.list, |b, ctor, _| {
            let second = if ctor == lists.empty {
                args[0]
            } else {
                args[1]
            };
            b.con(both, &[args[1], second])
        })
    });
    assert_eq!(
        lists.pieces(choose),
        [ReturnedPiece {
            fields: Box::new([ResultField {
                constructor: both,
                index: 0
            }]),
            parameter: 1,
            whole: true,
        }]
    );
}

#[test]
fn only_returning_paths_contribute_a_slice() {
    let mut lists = Lists::new();
    let (p, list) = (&mut lists.program, lists.list);
    let spin = p.declare("spin", &[list], list);
    p.define(spin, |b, args| b.call(spin, args));
    let choose = p.declare("choose", &[list, list], list);
    p.define(choose, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == lists.empty {
                b.call(spin, &[args[1]]);
                args[1]
            } else {
                fields[1]
            }
        })
    });
    assert_eq!(
        lists.pieces(choose),
        [ReturnedPiece {
            fields: Box::new([]),
            parameter: 0,
            whole: false
        }]
    );
}

#[test]
fn a_shared_product_can_exceed_the_work_limit() {
    let mut lists = Lists::new();
    let (p, list) = (&mut lists.program, lists.list);
    let mut ty = list;
    let mut ctors = vec![];
    for level in 0..20 {
        let pair = p.declare_type(&format!("Pair{level}"));
        p.define_type(pair, &[constructor("Pair", &[ty, ty])]);
        ctors.push(p.ctor_at(pair, 0));
        ty = pair;
    }
    let double = p.declare("double", &[list], ty);
    p.define(double, |b, args| {
        ctors
            .iter()
            .fold(args[0], |both, &ctor| b.con(ctor, &[both, both]))
    });
    p.set_entry(double);
    let pieces = analyze(p, &|_| None);
    assert!(pieces[double.index()].is_empty());
}
