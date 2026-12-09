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
