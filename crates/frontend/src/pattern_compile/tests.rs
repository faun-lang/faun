use super::*;

fn checked() -> crate::Checked {
    let entry =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/lowering.fn");
    crate::checked_for_test(&entry)
}

fn row(pattern: Pattern, checked: &crate::Checked) -> Row {
    let prelude = &checked.cx.prelude;
    Row {
        patterns: vec![pattern],
        guard: Vec::new(),
        locals: HashMap::default(),
        body: Body {
            bindings: Vec::new(),
            result: Expr {
                module: checked.program.functions[0].module,
                span: crate::ast::Span::default(),
                ty: Type::named(prelude.nat, Vec::new()),
                kind: ExprKind::Natural(0u32.into()),
            },
        },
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
        clauses: None,
    };
    let subjects = [Subject {
        value: Value(0),
        ty: Type::named(prelude.nat, Vec::new()),
    }];
    for (number, tested) in [(8u32, false), (9, true)] {
        let rows = [
            row(
                Pattern::Number {
                    magnitude: number.into(),
                    sign: Sign::Nonnegative,
                },
                &checked,
            ),
            row(Pattern::Wild, &checked),
        ];
        let plan = compiler.plan(&rows, &subjects, &mut 1).unwrap();
        assert_eq!(matches!(plan, Decision::Numeral { .. }), tested);
        assert_eq!(matches!(plan, Decision::Match { .. }), !tested);
    }
    let mut guarded = row(Pattern::Wild, &checked);
    guarded.guard = vec![Expr {
        ty: Type::named(prelude.bool_, Vec::new()),
        kind: ExprKind::Construct(prelude.bool_false, Vec::new()),
        ..guarded.body.result.clone()
    }];
    let plan = compiler
        .plan(&[guarded, row(Pattern::Wild, &checked)], &subjects, &mut 1)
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
        clauses: None,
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
    let value = row(Pattern::Wild, &checked).body.result;
    let constructor = compiler.data[&prelude.nat].constructors[0].name;
    let failure = compiler
        .body(d::Body {
            bindings: vec![d::Binding {
                pattern: Pattern::Constructor(constructor, Vec::new()),
                value: value.clone(),
            }],
            result: value.clone(),
        })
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
    let ExprKind::DirectCall(key, _) = &body.result.kind else {
        panic!("expected a join call")
    };
    assert!(matches!(key.instance, Instance::Join(_)));
    assert_eq!(
        compiled.functions.iter().filter(|f| &f.key == key).count(),
        1
    );
}
