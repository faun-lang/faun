use crate::{Atom, Bounds, Builder, CtorId, FnId, Program, TypeId, constructor, fixture};

#[derive(Clone, Copy)]
struct List {
    ty: TypeId,
    empty: CtorId,
    push: CtorId,
}

impl List {
    fn new(p: &mut Program, name: &str, element: TypeId) -> Self {
        let ty = p.declare_type(name);
        p.define_type(
            ty,
            &[
                constructor("Empty", &[]),
                constructor("Push", &[element, ty]),
            ],
        );
        Self {
            ty,
            empty: p.ctor_at(ty, 0),
            push: p.ctor_at(ty, 1),
        }
    }

    fn repeat(self, b: &mut Builder<'_>, value: Atom, total: usize) -> Atom {
        let mut result = b.con(self.empty, &[]);
        for _ in 0..total {
            result = b.con(self.push, &[value, result]);
        }
        result
    }
}

#[derive(Clone, Copy)]
struct Pair {
    ty: TypeId,
    ctor: CtorId,
}

impl Pair {
    fn new(p: &mut Program, nat: TypeId, stored: TypeId) -> Self {
        let ty = p.declare_type("Pair");
        p.define_type(ty, &[constructor("Pair", &[nat, stored])]);
        Self {
            ty,
            ctor: p.ctor_at(ty, 0),
        }
    }
}

fn first(p: &mut Program, pair: Pair, texts: List, text: List) -> FnId {
    let first = p.declare("first", &[pair.ty], text.ty);
    p.define(first, |b, args| {
        b.match_(args[0], pair.ty, |b, _, pair| {
            b.match_(pair[1], texts.ty, |b, ctor, contents| {
                if ctor == texts.empty {
                    b.con(text.empty, &[])
                } else {
                    contents[0]
                }
            })
        })
    });
    first
}

fn run(long_at_head: bool) -> Bounds {
    let fixture::Library {
        mut program,
        nat,
        zero,
        ..
    } = fixture::Library::new();
    let text = List::new(&mut program, "Text", nat);
    let texts = List::new(&mut program, "Texts", text.ty);
    let pair = Pair::new(&mut program, nat, texts.ty);
    let first = first(&mut program, pair, texts, text);
    let main = program.declare("main", &[], text.ty);
    program.define(main, |b, _| {
        let zero = b.con(zero, &[]);
        let short = text.repeat(b, zero, 6);
        let long = text.repeat(b, zero, 20);
        let other = texts.repeat(b, long, 1);
        let selected = if long_at_head {
            other
        } else {
            texts.repeat(b, short, 1)
        };
        let carried = b.con(pair.ctor, &[zero, selected]);
        b.call(first, &[carried])
    });
    program.set_entry(main);
    program.analyze().result_bounds(main)
}

#[test]
fn carries_element_lengths_through_a_tuple_to_a_lookup() {
    assert_eq!(run(false), Bounds::at(6));
    assert_eq!(run(true), Bounds::at(20));
}

#[test]
fn bounds_each_element_across_a_walk_and_an_appended_outlier() {
    let fixture::Library {
        mut program, nat, ..
    } = fixture::Library::new();
    let list = List::new(&mut program, "Numbers", nat);
    let reverse = crate::sequence::write_reverse_onto(&mut program, list.ty);
    let prepend = crate::sequence::write_prepend(&mut program, list.ty, reverse);
    let append = crate::sequence::write_append(&mut program, list.ty, nat, prepend);
    let walk = program.declare("walk", &[list.ty, nat], nat);
    program.define(walk, |b, args| {
        b.match_(args[0], list.ty, |b, ctor, fields| {
            if ctor == list.empty {
                args[1]
            } else {
                b.call(walk, &[fields[1], fields[0]])
            }
        })
    });
    let low = program.intern_number(nat, 97).unwrap();
    let high = program.intern_number(nat, 128).unwrap();
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let first = b.known(low);
        let outlier = b.known(high);
        let xs = list.repeat(b, first, 20);
        let xs = b.call(append, &[xs, outlier]);
        b.call(walk, &[xs, first])
    });
    program.set_entry(main);
    assert_eq!(
        program.analyze().parameter_bounds(walk)[1],
        Bounds {
            low: 97,
            high: Some(128)
        }
    );
}
