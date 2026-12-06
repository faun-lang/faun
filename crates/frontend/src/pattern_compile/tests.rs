use super::*;

fn checked() -> crate::Checked {
    let entry = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/lowering.fn");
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
        assert_eq!(plan.tests_numerals(), tested);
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
        failure.at,
        Some(crate::diagnostic::ModuleSite {
            module: value.module,
            span: value.span
        })
    );
    assert!(failure.message.contains("one of several constructors"));
}
