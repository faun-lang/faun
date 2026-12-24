use super::*;

/// `Nat`, `U8`, and `List_U8`, which between them reach every case the
/// encoding has.
pub(super) fn types() -> (Program, TypeId, TypeId, TypeId) {
    let mut program = Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let byte = program.declare_type("U8");
    program.define_type(
        byte,
        &[constructor("Zero", &[]), constructor("Succ", &[byte])],
    );
    let list = program.declare_type("List_U8");
    program.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[byte, list])],
    );
    (program, nat, byte, list)
}

pub(super) fn nat(program: &Program, id: TypeId, value: u64) -> Value {
    let mut term = Value(program.ctor_at(id, 0), Vec::new());
    for _ in 0..value {
        term = Value(program.ctor_at(id, 1), vec![term]);
    }
    term
}

#[test]
fn distinguishes_spines_from_branching_types() {
    let (mut program, nat, _, list) = types();
    assert!(matches!(shape(&program, nat), Shape::Spine { .. }));
    assert!(matches!(shape(&program, list), Shape::Spine { .. }));

    let tree = program.declare_type("Tree");
    program.define_type(
        tree,
        &[constructor("Leaf", &[]), constructor("Node", &[tree, tree])],
    );
    assert_eq!(shape(&program, tree), Shape::Tagged, "two recursive fields");

    let extra = program.declare_type("Three");
    program.define_type(
        extra,
        &[
            constructor("A", &[]),
            constructor("B", &[extra]),
            constructor("C", &[]),
        ],
    );
    assert_eq!(shape(&program, extra), Shape::Tagged, "a third constructor");
}

struct AggregateShapes {
    empty: TypeId,
    unit: TypeId,
    wrapper: TypeId,
    product: TypeId,
    enumeration: TypeId,
    sum: TypeId,
    wide: TypeId,
}

fn declare_aggregate_shapes(program: &mut Program, nat: TypeId) -> AggregateShapes {
    let empty = program.declare_type("Empty");
    program.define_type(empty, &[]);
    let unit = program.declare_type("Unitish");
    program.define_type(unit, &[constructor("Only", &[])]);
    let wrapper = program.declare_type("Wrapped");
    program.define_type(wrapper, &[constructor("Wrap", &[nat])]);
    let product = program.declare_type("Pair");
    program.define_type(product, &[constructor("Pair", &[nat, nat])]);
    let enumeration = program.declare_type("Choice");
    program.define_type(
        enumeration,
        &[constructor("Left", &[]), constructor("Right", &[])],
    );
    let sum = program.declare_type("Maybe");
    program.define_type(
        sum,
        &[constructor("None", &[]), constructor("Some", &[nat])],
    );
    let wide = program.declare_type("WideSpine");
    program.define_type(
        wide,
        &[
            constructor("Push", &[wide, nat, nat]),
            constructor("Empty", &[]),
        ],
    );

    AggregateShapes {
        empty,
        unit,
        wrapper,
        product,
        enumeration,
        sum,
        wide,
    }
}

#[test]
fn distinguishes_runtime_type_shapes() {
    let (mut program, nat, byte, list) = types();
    assert!(matches!(
        type_shape(&program, nat),
        TypeShape::Natural { .. }
    ));
    assert!(matches!(
        type_shape(&program, list),
        TypeShape::Sequence { element, .. } if element == byte
    ));

    let AggregateShapes {
        empty,
        unit,
        wrapper,
        product,
        enumeration,
        sum,
        wide,
    } = declare_aggregate_shapes(&mut program, nat);

    assert_eq!(type_shape(&program, empty), TypeShape::Uninhabited);
    assert!(matches!(type_shape(&program, unit), TypeShape::Unit { .. }));
    assert!(matches!(
        type_shape(&program, wrapper),
        TypeShape::Wrapper { field, .. } if field == nat
    ));
    assert!(matches!(
        type_shape(&program, product),
        TypeShape::Product { .. }
    ));
    assert_eq!(type_shape(&program, enumeration), TypeShape::Enumeration);
    assert_eq!(type_shape(&program, sum), TypeShape::Sum);
    assert!(matches!(
        type_shape(&program, wide),
        TypeShape::Spine { .. }
    ));
}

#[test]
fn sequence_shape_follows_specialized_fields() {
    let (original, nat, byte, list) = types();
    let mut specialized = original.clone();
    let push = specialized.ctor_at(list, 1);
    specialized.retype_field(push, 0, nat);
    assert!(matches!(
        type_shape(&specialized, list),
        TypeShape::Sequence { element, .. } if element == nat
    ));
    assert!(matches!(
        type_shape(&original, list),
        TypeShape::Sequence { element, .. } if element == byte
    ));
}

#[test]
fn a_forward_reference_is_not_a_recursive_field() {
    let mut program = Program::default();
    let first = program.declare_type("First");
    let second = program.declare_type("Second");
    program.define_type(
        first,
        &[constructor("Stop", &[]), constructor("Next", &[second])],
    );
    program.define_type(second, &[constructor("Back", &[first])]);
    assert_eq!(type_shape(&program, first), TypeShape::Sum);
    assert!(matches!(
        type_shape(&program, second),
        TypeShape::Wrapper { field, .. } if field == first
    ));
}

#[test]
fn recognizes_only_valid_addition() {
    // 2 + 2.
    let mut library = fixture::Library::new();
    let two = library.number(2);
    let add = library.add;
    let main = library.program.declare("main", &[], library.nat);
    library.program.define(main, |b, _| {
        let two = b.known(two);
        b.call(add, &[two, two])
    });
    library.program.set_entry(main);
    let program = library.program;
    let facts = program.analyze();
    assert_eq!(facts.operation(add), Some(Operation::Add));
    assert_eq!(facts.operation(main), None, "main takes no arguments");

    // The same shape, answering the argument it counted down rather than the
    // one it kept. That is the identity on its second argument, not addition.
    let mut program = Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let wrong = program.declare("wrong", &[nat, nat], nat);
    program.define(wrong, |b, args| {
        let right = args[1];
        b.match_(right, nat, |b, ctor, fields| match fields {
            [] => right,
            [k] => {
                let rest = b.call(wrong, &[args[0], *k]);
                b.con(ctor, &[rest])
            }
            _ => unreachable!("Nat takes at most one field"),
        })
    });
    program.set_entry(wrong);
    assert_eq!(program.analyze().operation(wrong), None);
}

#[test]
fn avoids_expanding_large_naturals() {
    let mut program = Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );

    let add = program.declare("add", &[nat, nat], nat);
    program.define(add, |b, args| {
        let (left, right) = (args[0], args[1]);
        b.match_(right, nat, |b, ctor, fields| match fields {
            [] => left,
            [k] => {
                let rest = b.call(add, &[left, *k]);
                b.con(ctor, &[rest])
            }
            _ => unreachable!("Nat takes at most one field"),
        })
    });

    let value = |magnitude| {
        let mut program = program.clone();
        let number = program.intern_number(nat, magnitude).unwrap();
        let main = program.declare("main", &[], nat);
        program.define(main, |b, _| {
            let value = b.known(number);
            b.call(add, &[value, value])
        });
        program.set_entry(main);
        fold(&mut program);
        program.render()
    };

    // Small enough to work out: what is left is the result, and nothing to
    // work it out with.
    let small = value(3);
    assert!(small.contains("\n  6\n"), "{small}");
    assert!(!small.contains("add(v0, v0)"), "{small}");

    let large = value(4_000_000);
    assert!(large.contains("\n  8000000\n"), "{large}");
    assert!(!large.contains("add(v0, v0)"), "{large}");
}

/// Nothing asks whether a definition stops: one iterating on what it was
/// passed, which never comes back, is a program all the same.
#[test]
fn accepts_nonterminating_definitions() {
    let (mut program, nat, _, _) = types();
    let swap = program.declare("swap", &[nat, nat], nat);
    program.define(swap, |b, args| b.call(swap, &[args[1], args[0]]));
    program.set_entry(swap);

    validate(&program).expect("validation must accept nonterminating definitions");
}

/// Names that iterate together are one round, however many of them there
/// are and whichever of them is reached first, and each is read after what
/// it calls but those it iterates with. Of a round of three calling each
/// other in a ring, one is kept whole so the other two may be copied in.
#[test]
fn groups_mutually_recursive_functions() {
    // one(n) -> two(n), two(n) -> three(n), three(n) -> one(n), and a
    // main calling one.
    let mut lib = fixture::Library::new();
    let nat = lib.nat;
    let p = &mut lib.program;
    let round = ["one", "two", "three"].map(|name| p.declare(name, &[nat], nat));
    for (at, &id) in round.iter().enumerate() {
        let next = round[(at + 1) % round.len()];
        p.define(id, |b, args| b.call(next, &[args[0]]));
    }
    let main = p.declare("main", &[nat], nat);
    p.define(main, |b, args| b.call(round[0], &[args[0]]));
    p.set_entry(main);

    let order = p.graph().callees_first().collect::<Vec<_>>();
    let at = |id: FnId| order.iter().position(|&value| value == id).unwrap();
    assert!(round.iter().all(|&id| at(id) < at(main)), "{order:?}");

    let breakers = calls::breakers(&p.graph().calls);
    let breaker_count = round.iter().filter(|id| breakers[id.index()]).count();
    assert_eq!(breaker_count, 1, "{breakers:?}");
    assert!(!breakers[main.index()]);
}

#[test]
fn call_graph_keeps_repeated_calls_and_resumes_after_match_arms() {
    let mut lib = fixture::Library::new();
    let p = &mut lib.program;
    let main = p.declare("main", &[lib.nat], lib.nat);
    p.define(main, |b, args| {
        let n = args[0];
        let value = b.match_(n, lib.nat, |b, ctor, _| {
            let callee = if ctor == lib.zero { lib.add } else { lib.sub };
            b.call(callee, &[n, n])
        });
        b.call(lib.add, &[value, n])
    });
    p.set_entry(main);
    assert_eq!(p.graph().calls[main.index()], [lib.add, lib.sub, lib.add]);
}
