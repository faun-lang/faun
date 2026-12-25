use super::fixture as lists;
use crate::{
    Atom, Builder, CtorId, FnId, Program, SequenceOperation, TypeId, constructor, validate,
};

struct Numbers {
    program: Program,
    nat: TypeId,
    list: TypeId,
    empty: CtorId,
    push: CtorId,
    /// Whether a cell has the rest of the list before its element.
    rest_first: bool,
}

impl Numbers {
    fn new(rest_first: bool) -> Self {
        let crate::fixture::Library {
            mut program, nat, ..
        } = crate::fixture::Library::new();
        let list = program.declare_type("List");
        let cell = if rest_first { [list, nat] } else { [nat, list] };
        program.define_type(
            list,
            &[constructor("Empty", &[]), constructor("Push", &cell)],
        );
        Self {
            nat,
            list,
            empty: program.ctor_at(list, 0),
            push: program.ctor_at(list, 1),
            program,
            rest_first,
        }
    }

    fn operation(&self, id: FnId) -> Option<SequenceOperation> {
        self.program.recognised().sequence(id)
    }
}

#[test]
fn recognizes_every_function_that_it_writes() {
    use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
    for rest_first in [false, true] {
        let mut numbers = Numbers::new(rest_first);
        let (list, nat) = (numbers.list, numbers.nat);
        let p = &mut numbers.program;
        let written = [
            (lists::take(p, list, nat), Take),
            (lists::append(p, list), Append),
            (lists::prepend(p, list), Prepend),
            (lists::reverse_onto(p, list), ReverseOnto),
            (lists::drop(p, list, nat), Drop),
            (lists::replace(p, list, nat), Replace),
            (lists::length(p, list, nat), Length),
        ];
        crate::fixture::enter(p, &written.map(|(id, _)| id));
        validate(p).unwrap();
        for (id, operation) in written {
            assert_eq!(numbers.operation(id), Some(operation));
        }
    }
}

#[test]
fn recognizes_a_drop_that_looks_at_the_list_first() {
    // In the first form `drop([], _) -> []`, and in the second
    // `drop(list, _) -> list` where the list is known to be empty.
    for returns_itself in [false, true] {
        let mut numbers = Numbers::new(false);
        let (list, nat, empty) = (numbers.list, numbers.nat, numbers.empty);
        let drop = numbers.program.declare("drop", &[list, nat], list);
        numbers.program.define(drop, |b, args| {
            b.match_(args[0], list, |b, ctor, cell| {
                if ctor == empty {
                    return if returns_itself {
                        args[0]
                    } else {
                        b.con(empty, &[])
                    };
                }
                b.match_(args[1], nat, |b, _, fewer| match fewer {
                    [] => args[0],
                    [fewer, ..] => b.call(drop, &[cell[1], *fewer]),
                })
            })
        });
        assert_eq!(numbers.operation(drop), Some(SequenceOperation::Drop));
    }
}

/// Define `f(list, onto)`, which returns `onto` for an empty list and otherwise
/// what `step` returns when it is given `f`, the element, the rest and `onto`.
fn walk(numbers: &mut Numbers, step: impl Fn(&mut Builder, FnId, [Atom; 3]) -> Atom) -> FnId {
    let (list, empty) = (numbers.list, numbers.empty);
    let f = numbers.program.declare("f", &[list, list], list);
    let rest_first = numbers.rest_first;
    numbers.program.define(f, |b, args| {
        b.match_(args[0], list, |b, ctor, cell| {
            if ctor == empty {
                return args[1];
            }
            let element = cell[usize::from(rest_first)];
            let rest = cell[usize::from(!rest_first)];
            step(b, f, [element, rest, args[1]])
        })
    });
    f
}

#[test]
fn rejects_functions_that_are_almost_a_reversal() {
    let mut numbers = Numbers::new(false);
    let (nat, empty, push) = (numbers.nat, numbers.empty, numbers.push);
    let effect = numbers.program.declare("effect!", &[], nat);
    let plain = walk(&mut numbers, |b, f, [x, rest, onto]| {
        let pushed = b.con(push, &[x, onto]);
        b.call(f, &[rest, pushed])
    });
    let effectful = walk(&mut numbers, |b, f, [x, rest, onto]| {
        b.call(effect, &[]);
        let pushed = b.con(push, &[x, onto]);
        b.call(f, &[rest, pushed])
    });
    let only_last = walk(&mut numbers, |b, f, [x, rest, _]| {
        let nothing = b.con(empty, &[]);
        let pushed = b.con(push, &[x, nothing]);
        b.call(f, &[rest, pushed])
    });
    let swapped = walk(&mut numbers, |b, f, [x, rest, onto]| {
        let pushed = b.con(push, &[x, rest]);
        b.call(f, &[onto, pushed])
    });
    let calls_another = walk(&mut numbers, |b, _, [x, rest, onto]| {
        let pushed = b.con(push, &[x, onto]);
        b.call(plain, &[rest, pushed])
    });
    assert_eq!(
        numbers.operation(plain),
        Some(SequenceOperation::ReverseOnto)
    );
    for other in [effectful, only_last, swapped, calls_another] {
        assert_eq!(
            numbers.operation(other),
            None,
            "{}",
            numbers.program.render()
        );
    }
}

#[test]
fn rejects_functions_that_are_almost_a_prepend() {
    let mut numbers = Numbers::new(false);
    let (list, empty) = (numbers.list, numbers.empty);
    let program = &mut numbers.program;
    let reverse = lists::reverse_onto(program, list);
    let mut join = |build: &dyn Fn(&mut Builder, &[Atom]) -> Atom| {
        let id = program.declare("join", &[list, list], list);
        program.define(id, build);
        id
    };
    let plain = join(&|b, args| {
        let nothing = b.con(empty, &[]);
        let reversed = b.call(reverse, &[args[0], nothing]);
        b.call(reverse, &[reversed, args[1]])
    });
    let reversed_twice = join(&|b, args| {
        let nothing = b.con(empty, &[]);
        let reversed = b.call(reverse, &[args[0], nothing]);
        b.call(reverse, &[args[1], reversed])
    });
    let onto_itself = join(&|b, args| {
        let reversed = b.call(reverse, &[args[0], args[1]]);
        b.call(reverse, &[reversed, args[1]])
    });
    assert_eq!(numbers.operation(plain), Some(SequenceOperation::Prepend));
    assert_eq!(numbers.operation(reversed_twice), None);
    assert_eq!(numbers.operation(onto_itself), None);
}
