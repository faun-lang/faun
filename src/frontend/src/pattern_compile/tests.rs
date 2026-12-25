use super::*;

fn checked() -> crate::Checked {
    let entry =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/programs/lowering.fn");
    crate::checked_for_test(&entry)
}

fn zero(checked: &crate::Checked) -> Expr {
    Expr {
        module: checked.program.functions[0].module,
        span: crate::ast::Span::default(),
        ty: Type::named(checked.cx.prelude.nat, Vec::new()),
        kind: ExprKind::Natural(0u32.into()),
    }
}

fn row(pattern: Pattern, body: BodyId) -> Row {
    Row {
        patterns: vec![pattern],
        guard: Vec::new(),
        locals: HashMap::default(),
        body,
    }
}

#[test]
fn preserves_numeral_and_guard_decisions() {
    let checked = checked();
    let prelude = &checked.cx.prelude;
    let compiler = Compiler {
        data: &checked.program.data,
        prelude,
        symbols: &checked.cx.symbols,
        run_out: RunOut::NonExhaustive,
        joins: &Joins::default(),
        bodies: &RefCell::default(),
        name: prelude.nat,
        clauses: None,
        steps: None,
    };
    let subjects = [Subject {
        value: Value(0),
        ty: Type::named(prelude.nat, Vec::new()),
    }];
    let body = compiler.value(zero(&checked)).unwrap();
    for (number, tested) in [(8u32, false), (9, true)] {
        let rows = [
            row(
                Pattern::Number {
                    magnitude: number.into(),
                    sign: Sign::Nonnegative,
                },
                body,
            ),
            row(Pattern::Wild, body),
        ];
        let plan = compiler.plan(&rows, &subjects, &mut 1).unwrap();
        assert_eq!(matches!(plan, Decision::Numeral { .. }), tested);
        assert_eq!(matches!(plan, Decision::Match { .. }), !tested);
    }
    let mut guarded = row(Pattern::Wild, body);
    guarded.guard = vec![GuardTest::new(Expr {
        ty: Type::named(prelude.bool_, Vec::new()),
        kind: ExprKind::Construct(prelude.bool_false, Vec::new()),
        ..zero(&checked)
    })];
    let plan = compiler
        .plan(&[guarded, row(Pattern::Wild, body)], &subjects, &mut 1)
        .unwrap();
    let Decision::Guard {
        matched, otherwise, ..
    } = plan
    else {
        panic!("a guard must retain both continuations")
    };
    assert!(matches!(*matched, Decision::Body { .. }));
    assert!(matches!(*otherwise, Decision::Body { .. }));
}

#[test]
fn orders_unpacks_and_locates_errors() {
    let mut checked = checked();
    let a = checked.cx.symbols.intern("a");
    let b = checked.cx.symbols.intern("b");
    let prelude = &checked.cx.prelude;
    let compiler = Compiler {
        data: &checked.program.data,
        prelude,
        symbols: &checked.cx.symbols,
        run_out: RunOut::NonExhaustive,
        joins: &Joins::default(),
        bodies: &RefCell::default(),
        name: prelude.nat,
        clauses: None,
        steps: None,
    };
    let nat = Type::named(prelude.nat, Vec::new());
    let record = Type::new(TypeKind::Record(vec![(a, nat), (b, nat)]));
    let unpack = compiler
        .unpack(
            Pattern::Record(vec![(b, Pattern::Bind(LocalId(3)))]),
            record,
        )
        .unwrap();
    let Unpack::Fields { fields, .. } = unpack else {
        panic!("a record becomes an unpack")
    };
    assert!(matches!(
        fields.as_slice(),
        [Unpack::Ignore, Unpack::Bind(LocalId(3))]
    ));
    let value = zero(&checked);
    let constructor = compiler.data[&prelude.nat].constructors[0].name;
    let failure = compiler
        .selected(
            d::Body {
                bindings: vec![d::Binding {
                    pattern: Pattern::Constructor(constructor, Vec::new()),
                    value: value.clone(),
                }],
                result: value.clone(),
            },
            nat,
        )
        .unwrap_err();
    assert_eq!(
        failure,
        defect("a binding's constructor is one of several")
            .at(value.site())
            .into()
    );
}

#[test]
fn a_failed_guard_jumps_to_the_remaining_clauses() {
    use crate::specialize::Instance;

    let files = crate::scratch::Scratch::new("joins");
    let entry = files.write(
        "main.fn",
        "pick : Nat -> Nat
pick(n) if n > 4 then 1
pick(0) -> 2
pick(n) -> n

answer : Nat
answer = pick(3)
",
    );
    let checked = crate::checked_for_test(&entry);
    let answer = checked
        .program
        .functions
        .iter()
        .find(|function| checked.cx.symbols.text(function.name).ends_with("$$answer"))
        .unwrap();
    let specialized =
        crate::specialize::monomorphize_from_entry(&checked.program, &checked.cx, answer).unwrap();
    let first_order = crate::callbacks::lower(specialized).unwrap();
    let compiled = compile(first_order, &checked.cx).unwrap();
    let pick = compiled
        .functions
        .iter()
        .find(|f| {
            matches!(f.key.instance, Instance::Written)
                && checked.cx.symbols.text(f.key.name).ends_with("$$pick")
        })
        .unwrap();
    let Definition::Body(decision) = &pick.definition else {
        panic!("expected a body")
    };
    let Decision::Guard { otherwise, .. } = decision.as_ref() else {
        panic!("expected a guard")
    };
    let Decision::Body { body, .. } = otherwise.as_ref() else {
        panic!("expected a fallback")
    };
    let body = &compiled.bodies[*body];
    let ExprKind::DirectCall(key, _) = &body.result.kind else {
        panic!("expected a join call")
    };
    assert!(matches!(key.instance, Instance::Join(_)));
    assert_eq!(
        compiled.functions.iter().filter(|f| &f.key == key).count(),
        1
    );
}

/// How many functions `clauses` compile to, after a clause for the empty list
/// and before one for the rest.
fn functions_of_clauses(clauses: &str) -> usize {
    let source = format!(
        "export {{answer}}

pick : (List(U8), Nat) -> Nat
pick([], size) -> size
{clauses}
pick(bytes, size) if size == 7 & bytes.size() == 2 then 5
pick(bytes, size) if bytes.size() == size then 6
pick([byte, *_], size) -> size + byte.to_nat()

answer = pick([1], 2)
"
    );
    let (program, checked) = compiled(&source);
    let named = |function: &&Function| {
        let name = checked.cx.symbols.text(function.key.name);
        name.ends_with("$$pick")
    };
    program.functions.iter().filter(named).count()
}

/// A guard that fails after any of several first bytes leaves the same
/// clauses.
#[test]
fn guards_after_different_heads_share_the_remaining_clauses() {
    let guarded = |bytes: &[&str]| {
        let clauses: Vec<_> = bytes
            .iter()
            .enumerate()
            .map(|(at, byte)| {
                format!("pick(['{byte}', *rest], _) if rest.size() == {at} then {at}")
            })
            .collect();
        functions_of_clauses(&clauses.join("\n"))
    };
    let one = guarded(&["a"]);
    assert_eq!(guarded(&["a", "b", "c", "d", "e"]), one);
    // What is left after the first of two guards on one byte is not what is
    // left after the second.
    assert_eq!(guarded(&["a", "a"]), one + 1);
}

/// Compile `source` with `answer` as the entry.
fn compiled(source: &str) -> (Program, crate::Checked) {
    let files = crate::scratch::Scratch::new("decisions");
    let entry = files.write("main.fn", source);
    let checked = crate::checked_for_test(&entry);
    let answer = checked
        .program
        .functions
        .iter()
        .find(|function| checked.cx.symbols.text(function.name).ends_with("$$answer"))
        .unwrap();
    let specialized =
        crate::specialize::monomorphize_from_entry(&checked.program, &checked.cx, answer).unwrap();
    let first_order = crate::callbacks::lower(specialized).unwrap();
    (compile(first_order, &checked.cx).unwrap(), checked)
}

/// The decision for `name`, compiled from `source` with `answer` as the
/// entry.
fn decision_of(source: &str, name: &str) -> Decision {
    use crate::specialize::Instance;

    let (program, checked) = compiled(source);
    let suffix = format!("$${name}");
    let function = program
        .functions
        .into_iter()
        .find(|f| {
            matches!(f.key.instance, Instance::Written)
                && checked.cx.symbols.text(f.key.name).ends_with(&suffix)
        })
        .unwrap();
    let Definition::Body(decision) = function.definition else {
        panic!("expected a body")
    };
    *decision
}

/// How many arms `decision` has at every depth.
fn arms_in(decision: &Decision) -> usize {
    match decision {
        Decision::Match { arms, .. } => arms.iter().map(|arm| 1 + arms_in(&arm.decision)).sum(),
        Decision::Body { .. } | Decision::Unreachable { .. } => 0,
        _ => panic!("tags alone need only matches"),
    }
}

/// How many arms compare four values of a type with `tags` tags, and how many
/// joins they share.
fn arms_of_neighbors(tags: usize) -> (usize, usize) {
    use crate::specialize::Instance;

    let names: Vec<String> = (0..tags).map(|tag| format!("K{tag}")).collect();
    let source = format!(
        "Tag : [{}]

pick : (Tag, Tag, Tag, Tag) -> Nat
pick(K0, K1, _, _) -> 1
pick(_, K0, K1, _) -> 2
pick(_, _, K0, K1) -> 3
pick(_, _, _, _) -> 0

answer : Nat
answer = pick(K1, K0, K1, K0)
",
        names.join(", ")
    );
    let (program, checked) = compiled(&source);
    let picks: Vec<&Function> = program
        .functions
        .iter()
        .filter(|function| {
            checked
                .cx
                .symbols
                .text(function.key.name)
                .ends_with("$$pick")
        })
        .collect();
    let arms = picks
        .iter()
        .map(|function| match &function.definition {
            Definition::Body(decision) => arms_in(decision),
            Definition::External(_) => 0,
        })
        .sum();
    let joins = picks
        .iter()
        .filter(|function| matches!(function.key.instance, Instance::Join(_)))
        .count();
    (arms, joins)
}

#[test]
fn unnamed_constructors_share_the_remaining_clauses() {
    let (arms, joins) = arms_of_neighbors(4);
    assert_eq!(joins, 0, "a few arms are copied");
    assert!(arms <= 4 * 4 * 4 * 4);
    for tags in [40, 80] {
        let (arms, joins) = arms_of_neighbors(tags);
        assert!(joins > 0);
        assert!(arms <= 16 * tags, "{arms} arms for {tags} tags");
    }
}

/// How many functions the `count` arms of `chained`, each with a guard that
/// can fail in two places, are compiled to.
fn functions_of_guarded_arms(count: usize) -> usize {
    let arms: Vec<String> = (0..count)
        .map(|at| format!("  _ if above(limit, {at}) is Found(x) & x > {at} then x + limit"))
        .collect();
    let source = format!(
        "
Search : [Found(Nat), Missing]

above : (Nat, Nat) -> Search
above(a, b) -> if a > b then Found(a) else Missing

chained : (Nat, Nat) -> Nat
chained(n, limit) -> n is (
{}
  _ then 0
)

answer : Nat
answer = chained(1, 2)
",
        arms.join("\n")
    );
    let (program, checked) = compiled(&source);
    let named = |function: &&Function| {
        let name = checked.cx.symbols.text(function.key.name);
        name.ends_with("$$chained")
    };
    program.functions.iter().filter(named).count()
}

#[test]
fn a_match_in_a_body_shares_its_arms_past_a_limit() {
    assert_eq!(functions_of_guarded_arms(4), 1, "a few arms are copied");
    let functions = functions_of_guarded_arms(40);
    assert!(
        (3..100).contains(&functions),
        "{functions} functions for 40 arms"
    );
}

/// The decision taken where `decision` matches a `Cons`, and the head and
/// tail it binds.
fn cons_arm(decision: &Decision) -> (&Decision, Value, Value) {
    let Decision::Match { arms, .. } = decision else {
        panic!("expected a match on the list, found {decision:?}")
    };
    let arm = arms
        .iter()
        .find(|arm| arm.fields.len() == 2)
        .expect("a `Cons` arm");
    (&arm.decision, arm.fields[0], arm.fields[1])
}

/// The numeral a word in `subject` is tested against first, past the
/// match taking the word's natural out.
fn tested_word(
    decision: &Decision,
    subject: Value,
) -> (&num_bigint::BigUint, &Decision, &Decision) {
    let Decision::Match {
        subject: matched,
        arms,
        ..
    } = decision
    else {
        panic!("expected a match on the word, found {decision:?}")
    };
    assert_eq!(*matched, subject, "the word is taken apart first");
    let [arm] = arms.as_slice() else {
        panic!("a word has one constructor")
    };
    let Decision::Numeral {
        subject: natural,
        number,
        equal,
        otherwise,
    } = arm.decision.as_ref()
    else {
        panic!("expected a numeral test, found {:?}", arm.decision)
    };
    assert_eq!(*natural, arm.fields[0]);
    (number, equal, otherwise)
}

#[test]
fn a_list_head_numeral_is_tested_before_the_cells_after_it() {
    let decision = decision_of(
        "has_hot : List(U8) -> Bool
has_hot(['h', 'o', 't', ',', *_]) -> True
has_hot([_, *rest]) -> has_hot(rest)
has_hot([]) -> False

answer : Bool
answer = has_hot([])
",
        "has_hot",
    );
    let (after_head, head, tail) = cons_arm(&decision);
    let (number, equal, otherwise) = tested_word(after_head, head);
    assert_eq!(*number, 104u32.into());
    // A head other than `h` goes on to the tail without matching it.
    assert!(matches!(otherwise, Decision::Body { .. }));
    let Decision::Match { subject, .. } = equal else {
        panic!("expected the tail to be matched once the head is `h`")
    };
    assert_eq!(*subject, tail);
    let (after_second, second, _) = cons_arm(equal);
    let (number, _, otherwise) = tested_word(after_second, second);
    assert_eq!(*number, 111u32.into());
    assert!(matches!(otherwise, Decision::Body { .. }));
}

#[test]
fn a_bound_head_leaves_the_tail_matched_first() {
    let decision = decision_of(
        "second_is_a : List(U8) -> Bool
second_is_a([_, 'a', *_]) -> True
second_is_a(_) -> False

answer : Bool
answer = second_is_a([])
",
        "second_is_a",
    );
    let (after_head, _, tail) = cons_arm(&decision);
    let Decision::Match { subject, .. } = after_head else {
        panic!("expected the tail to be matched, found {after_head:?}")
    };
    assert_eq!(*subject, tail);
}

#[test]
fn a_matched_numeral_drops_rows_with_another() {
    let decision = decision_of(
        "keyword : List(U8) -> Nat
keyword(['n', *_]) -> 1
keyword(['t', *_]) -> 2
keyword(_) -> 3

answer : Nat
answer = keyword([])
",
        "keyword",
    );
    let (after_head, head, _) = cons_arm(&decision);
    let (number, equal, otherwise) = tested_word(after_head, head);
    assert_eq!(*number, 110u32.into());
    // Where the head is `n` it is not `t`, so `t` is not tested again.
    assert!(matches!(equal, Decision::Body { .. }));
    let Decision::Numeral { number, .. } = otherwise else {
        panic!("expected `t` to be tested where `n` failed, found {otherwise:?}")
    };
    assert_eq!(*number, 116u32.into());
}

/// How many expressions `source` emits, where each path evaluates its own copy
/// of the body it selects.
fn emitted_expressions(source: &str) -> usize {
    let (program, _) = compiled(source);
    let mut each = Vec::new();
    for id in program.bodies.ids() {
        each.push(shared::emitted_expressions(&program.bodies[id], &each));
    }
    let mut total: usize = 0;
    for function in &program.functions {
        if let Definition::Body(decision) = &function.definition {
            decision.for_each_selection(&mut |selection| {
                total = total.saturating_add(each[selection.body.index()]);
            });
        }
    }
    total
}

/// `nested`, whose body puts one more level around the last at each step.
fn nested(depth: usize, level: impl Fn(usize, &str) -> String) -> String {
    let body = (0..depth).fold("n".to_owned(), |inner, at| level(at, &inner));
    format!(
        "Shade : [Red, Green, Blue, Black]

shade : Nat -> Shade
shade(0) -> Red
shade(1) -> Green
shade(2) -> Blue
shade(_) -> Black

nested : (Nat, List(Nat)) -> Nat
nested(n, list) -> {body}

answer : Nat
answer = nested(1, [2])
"
    )
}

type Level = fn(usize, &str) -> String;

const LEVELS: [(&str, Level); 9] = [
    ("one scrutinee", |_, inner| {
        format!("n is (1 then 2 _ then {inner})")
    }),
    ("a scrutinee of its own", |at, inner| {
        format!("(n + {at}) is (1 then 2 _ then {inner})")
    }),
    ("names read further in", |at, inner| {
        format!("(n + {at}) is (1 then 2 m{at} then m{at} + ({inner}))")
    }),
    ("tags", |at, inner| {
        format!("shade(n + {at}) is (Red then 1 _ then {inner})")
    }),
    ("lists", |at, inner| {
        format!("list is ([{at}] then 1 _ then {inner})")
    }),
    ("a match in a guard", |at, inner| {
        format!("(n + {at}) is (1 then 2 _ if ({inner}) > 3 then 4 _ then 5)")
    }),
    ("a guard", |at, inner| {
        format!("n is (m if m > {at} then 1 0 then 2 _ then {inner})")
    }),
    ("an `if` and a pattern", |_, inner| {
        format!("if n is 1 then 2 else ({inner})")
    }),
    ("an `if` and two patterns", |at, inner| {
        format!("if n is 1 & (n + {at}) is 2 then 3 else ({inner})")
    }),
];

#[test]
fn a_nested_match_costs_the_same_at_every_level() {
    for (name, level) in LEVELS {
        let [few, more, most] =
            [16, 32, 64].map(|depth| emitted_expressions(&nested(depth, level)));
        assert!(
            most - more <= 3 * (more - few),
            "{name}: {few} expressions at 16 levels, {more} at 32 and {most} at 64"
        );
    }
}

#[test]
fn a_few_nested_matches_are_copied() {
    use crate::specialize::Instance;

    for (name, level) in LEVELS {
        let (program, _) = compiled(&nested(3, level));
        let joins = program
            .functions
            .iter()
            .filter(|function| matches!(function.key.instance, Instance::Join(_)));
        assert_eq!(joins.count(), 0, "{name}");
    }
}
