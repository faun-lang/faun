use super::ast::{BinaryOp, Clause, ExprId, ExprKind, Item, Pattern, Statement, Tree, UnaryOp};
use super::parse;

#[test]
fn errors_report_the_source_position() {
    let error = parse("id(x) -> x\nnext(x) -> @").unwrap_err();
    assert_eq!((error.line, error.column), (2, 12));
    assert!(error.message.contains("invalid token `@`"));
}

#[test]
fn an_unfinished_type_lists_what_could_come_next() {
    let error = parse("main! : Host -> \n").unwrap_err();
    assert_eq!(
        error.message,
        "expected one of `(`, `[`, `_`, `{`, a name, a type name before the end of the file"
    );
}

/// The one body of `source`'s one clause, and the tree it is in.
fn body(source: &str) -> (Tree, ExprId) {
    let mut module = parse(source).unwrap();
    match module.items.pop() {
        Some(Item::Clause(clause)) => (module.tree, clause.body),
        other => panic!("expected a clause, found {other:?}"),
    }
}

/// The lines of the block `body` is, or none where it is no block.
fn lines(tree: &Tree, body: ExprId) -> Vec<Statement> {
    match tree[body].kind {
        ExprKind::Block(lines) => tree[lines].to_vec(),
        _ => Vec::new(),
    }
}

#[test]
fn items_and_statements_end_with_their_lines() {
    let error = parse("main! : Host -> [] main!(host) -> host.exit!(0)").unwrap_err();
    assert!(error.message.contains("a new line"), "{}", error.message);
}

#[test]
fn a_body_of_several_lines_is_a_block() {
    for (source, said) in [
        ("f(x) ->\n  y = x\n  y\n", "a binding belongs to a block"),
        (
            "expect\n  y = 1\n  y == 1\n",
            "a binding belongs to a block",
        ),
        ("f(x) -> x\n  x\n", "belongs to no definition"),
        (
            "f(x) -> (\n  y = x\n  y\ng(x) -> x\n",
            "this `(` is not closed: its block runs on into the next item",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
}

#[test]
fn a_definition_of_no_parameters_is_a_value() {
    let (_, read) = clauses("origin = (0, 0)\n");
    assert!(read[0].patterns.is_empty());
    for (source, said) in [
        (
            "origin() -> (0, 0)\n",
            "`origin()` takes no parameters: define it as a value, `origin = ...`",
        ),
        ("(x, y) = (0, 0)\n", "begins with the name it defines"),
        ("(origin) = (0, 0)\n", "begins with the name it defines"),
        ("f(x).y -> 1\n", "expected one of"),
        ("Origin = (0, 0)\n", "expected"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
}

#[test]
fn an_update_names_a_field_of_a_field_by_its_path() {
    let (tree, written) = body("f(c) -> {asm.macros: m, depth, *c}\n");
    let ExprKind::Update(fields, _) = tree[written].kind else {
        panic!("an update, found {:?}", tree[written].kind);
    };
    let lengths: Vec<_> = tree[fields].iter().map(|field| field.path.len()).collect();
    assert_eq!(lengths, [2, 1]);
    // A field alone puns its name; a path is no name, so it is given its
    // value.
    let error = parse("f(c, macros) -> {asm.macros, *c}\n").unwrap_err();
    assert!(
        error
            .message
            .contains("a field of a field is given its value"),
        "{}",
        error.message
    );
}

#[test]
fn a_block_stands_wherever_an_expression_does() {
    let (tree, written) = body("f(x) -> [1].map(|y| (\n  z = y\n  z + x\n))\n");
    let ExprKind::Method { arguments, .. } = tree[written].kind else {
        panic!("a method call, found {:?}", tree[written].kind);
    };
    assert!(matches!(
        tree[tree.get(arguments, 0)].kind,
        ExprKind::Lambda(_, body) if lines(&tree, body).len() == 2
    ));
    let (tree, read) = clauses("f(x) if (\n  y = x\n  y > 1\n) -> x\n");
    assert!(matches!(
        read[0].guard.map(|guard| tree[guard].kind),
        Some(ExprKind::Block(_))
    ));
    let (tree, written) = body("f(x) -> (\n  y = (\n    z = x\n    z\n  )\n  (y, (y))\n)\n");
    let written = lines(&tree, written);
    assert!(matches!(
        written[0],
        Statement::Binding { value, .. } if matches!(tree[value].kind, ExprKind::Block(_))
    ));
    assert!(matches!(
        written[1],
        Statement::Value(answer) if matches!(tree[answer].kind, ExprKind::Tuple(members) if members.len() == 2)
    ));
}

#[test]
fn a_body_is_its_lines_and_its_last_line_is_its_answer() {
    let (tree, written) = body("f(x) -> (\n  log!(x)\n  y = x\n  -y\n)\n");
    let written = lines(&tree, written);
    assert!(matches!(
        written[..],
        [Statement::Value(_), Statement::Binding { .. }, Statement::Value(answer)]
            if matches!(tree[answer].kind, ExprKind::Unary(UnaryOp::Negate, _))
    ));
}

#[test]
fn a_line_goes_on_after_an_arrow_or_an_operator_and_into_a_chain() {
    let (tree, written) = body("f(x) ->\n  x\n    .g()\n    + 1 *\n    2\n");
    assert!(matches!(
        tree[written].kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            ..
        }
    ));
    let module = parse(
        "sum : List(a) -> a where\n  a.zero : a,\n  a.add : (a, a) -> a\nsum(values) -> values\n",
    )
    .unwrap();
    assert!(matches!(
        &module.items[0],
        Item::Signature(signature) if signature.constraints.len() == 2
    ));
}

#[test]
fn a_where_list_s_constraints_are_parted_by_commas() {
    let module = parse("f : a -> a where a.zero : a, Show(a), a.add : (a, a) -> a\n").unwrap();
    assert!(matches!(
        &module.items[0],
        Item::Signature(signature) if signature.constraints.len() == 3
    ));
    for (source, said) in [
        (
            "f : a -> a where\n  a.zero : a\n  a.add : (a, a) -> a\n",
            "parted by commas",
        ),
        (
            "f : a -> a where\n  a.zero : a,\nf(x) -> x\n",
            "last constraint takes no comma",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
}

#[test]
fn elements_are_parted_by_commas_however_they_are_spaced() {
    let (tree, written) = body("f(a, b) ->\n  [a - b, a- b, a-b,]\n");
    assert!(matches!(
        tree[written].kind,
        ExprKind::List(elements, None) if elements.len() == 3
            && tree[elements].iter().all(|&element| matches!(tree[element].kind, ExprKind::Binary { .. }))
    ));
    // A prefix touches what it takes, so `a -b` would be two values.
    for (source, said) in [
        ("f(a, b) -> [a -b]\n", "touches what it negates"),
        ("f(a) -> - a\n", "touches what it negates"),
        ("f(a) -> ! a\n", "touches what it negates"),
        ("f(a, b) -> [a *b]\n", "touches the rest it takes"),
        ("f([a, * rest]) -> a\n", "touches the rest it takes"),
        (
            "f(a, b) -> a ==b\n",
            "touches the name a pattern compares with",
        ),
        (
            "f(xs, b) -> xs is [== b]\n",
            "touches the name a pattern compares with",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
    let error = parse("f(a b) -> a\n").unwrap_err();
    assert!(error.message.contains("`,`"), "{}", error.message);
    let error = parse("f(a) -> (a,)\n").unwrap_err();
    assert!(
        error.message.contains("at least two members"),
        "{}",
        error.message
    );
    let (tree, written) = body("f(a) ->\n  [-4, -5, *a]\n");
    assert!(matches!(tree[written].kind, ExprKind::List(elements, Some(_)) if elements.len() == 2));
}

#[test]
fn parentheses_nest_without_trying_each_reading_again() {
    let depth = 200;
    let source = format!("f(x) -> {}x{}\n", "(".repeat(depth), ")".repeat(depth));
    let (tree, written) = body(&source);
    assert!(matches!(tree[written].kind, ExprKind::Paren(_)));
    assert!(matches!(tree[tree.bare(written)].kind, ExprKind::Name(_)));
    let types = parse("f : ((a, b) -> c, (a, b), (a)) -> {x: a, *}\n").unwrap();
    assert!(matches!(
        &types.items[0],
        Item::Signature(signature) if signature.parameters.len() == 3
    ));
}

/// Each tag row a signature's parameters are, as how many tags it holds
/// and whether it is open.
fn rows(source: &str) -> Vec<(usize, bool)> {
    let mut module = parse(source).unwrap();
    match module.items.pop() {
        Some(Item::Signature(signature)) => module.tree[signature.parameters]
            .iter()
            .map(|&ty| match module.tree[ty] {
                super::ast::Type::Variants {
                    constructors, open, ..
                } => (constructors.len(), open),
                other => panic!("expected a tag row, found {other:?}"),
            })
            .collect(),
        other => panic!("expected a signature, found {other:?}"),
    }
}

/// A tag row may end in `*`, as a record does: last, once, unnamed, with
/// or without a comma after it, and alone.
#[test]
fn a_tag_row_may_end_in_a_star() {
    assert_eq!(
        rows("f : ([A, B(Nat), *], [A, *,], [*], [A], [A,], []) -> Nat\n"),
        [
            (2, true),
            (1, true),
            (0, true),
            (1, false),
            (1, false),
            (0, false)
        ]
    );
    for (source, said) in [
        ("f : [*, A] -> Nat\n", "comes after all its tags"),
        ("f : [A, *r] -> Nat\n", "expected `]`, found `r`"),
        ("f : [A, *, *] -> Nat\n", "a tag row holds one `*`"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
    let error = parse("f : [A, \n").unwrap_err();
    assert!(
        error.message.contains("`*`") && error.message.contains("`]`"),
        "{}",
        error.message
    );
}

/// The patterns of `source`'s one clause.
fn patterns(source: &str) -> Vec<Pattern> {
    let mut module = parse(source).unwrap();
    match module.items.pop() {
        Some(Item::Clause(clause)) => module.tree[clause.patterns]
            .iter()
            .map(|&pattern| module.tree[pattern])
            .collect(),
        other => panic!("expected a clause, found {other:?}"),
    }
}

#[test]
fn a_pattern_is_the_expression_that_builds_what_it_matches() {
    let written = patterns(
        "f(x, _, Some(y), Opt.None, [a, *], [b, *rest], {c, *}, {d, e: 1}, (g, h), 1..9, -2, 'z', \"s\", A | B) -> x\n",
    );
    assert!(matches!(
        written[..],
        [
            Pattern::Bind(_),
            Pattern::Wild(_),
            Pattern::Constructor {
                qualifier: None,
                ..
            },
            Pattern::Constructor {
                qualifier: Some(_),
                ..
            },
            Pattern::List { rest: Some(_), .. },
            Pattern::List { rest: Some(_), .. },
            Pattern::Record { open: true, .. },
            Pattern::Record { open: false, .. },
            Pattern::Tuple { .. },
            Pattern::Range { .. },
            Pattern::Number { negative: true, .. },
            Pattern::Number {
                negative: false,
                ..
            },
            Pattern::String { .. },
            Pattern::Or { .. },
        ]
    ));
    let (tree, written) = body("f(xs) -> (\n  Some(y) = xs.first()\n  xs.map(|Some(z), _| z)\n)\n");
    let written = lines(&tree, written);
    assert!(matches!(
        written[0],
        Statement::Binding { pattern, .. } if matches!(tree[pattern], Pattern::Constructor { .. })
    ));
    assert!(
        matches!(written[1], Statement::Value(answer) if matches!(tree[answer].kind, ExprKind::Method { .. }))
    );
}

#[test]
fn what_is_not_a_pattern_or_only_a_pattern_says_so() {
    for (source, said) in [
        ("f(x + 1) -> x\n", "`x + 1` is not a pattern"),
        ("f(g(x)) -> x\n", "`g(x)` is not a pattern"),
        ("f(x) -> _\n", "`_` stands only in a pattern"),
        ("f(x) -> [x, *]\n", "a list's rest names what follows"),
        ("f(x) -> 1..2\n", "a range stands only in a pattern"),
        ("f(9..0) -> 1\n", "`9..0` is reversed"),
        ("f(-1..-5) -> 1\n", "`-1..-5` is reversed"),
        ("f(1..-1) -> 1\n", "`1..-1` is reversed"),
        ("f(_.._) -> 1\n", "`_.._` bounds nothing"),
        ("f(-(1..3)) -> 1\n", "`-(1..3)` is not a pattern"),
        ("f(x) -> x\nf : Nat -> Nat\nz\n", "belongs to no definition"),
        (
            "F(x) -> x\n",
            "a clause begins with its name and its patterns",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
}

#[test]
fn every_line_that_cannot_be_read_is_told_at_once() {
    let error =
        parse("f(x) -> x .y\ng(y) -> y\nh(z) -> [z w]\nk(w) -> w)\nm(v) -> v\n").unwrap_err();
    let messages: Vec<_> = std::iter::once(&error)
        .chain(&error.also)
        .map(|error| (error.line, error.message.as_str()))
        .collect();
    assert_eq!(messages.len(), 3, "{messages:?}");
    assert_eq!(messages[0].0, 1);
    assert!(messages[0].1.contains("no space around it"), "{messages:?}");
    assert_eq!(messages[1].0, 3);
    assert!(messages[1].1.contains("`,`"), "{messages:?}");
    assert_eq!(messages[2].0, 4);
    assert!(messages[2].1.contains("found `)`"), "{messages:?}");
}

/// Each source is refused with the message and help given: a row's `*`
/// misplaced is told with the row written as it should be.
fn assert_errors(cases: &[(&str, &str, &str)]) {
    for &(source, message, help) in cases {
        let error = parse(source).unwrap_err();
        assert_eq!(error.message, message, "{source}");
        assert_eq!(error.advice.help, [help], "{source}");
    }
}

/// A tag row's `*` is one rest, after a comma and its tags: a second `*`,
/// one with no comma before it, or tags after it, is told so with the row
/// written as it should be, not with a list's advice.
#[test]
fn a_tag_row_s_star_is_one_rest_after_a_comma() {
    let any = "for these tags or any others, write";
    assert_errors(&[
        (
            "f : [A, B(Nat), *, *] -> Nat\n",
            "a tag row holds one `*`, written last",
            &format!("{any} `[A, B(Nat), *]`"),
        ),
        (
            "f : [*, *] -> Nat\n",
            "a tag row holds one `*`, written last",
            "for any tags, write `[*]`",
        ),
        (
            "f : [A *] -> Nat\n",
            "a tag row's `*` follows its tags after a comma",
            &format!("{any} `[A, *]`"),
        ),
        (
            "f : [A*] -> Nat\n",
            "a tag row's `*` follows its tags after a comma",
            &format!("{any} `[A, *]`"),
        ),
        (
            "f : [A, *, B(Nat), C] -> Nat\n",
            "a tag row's `*` comes after all its tags",
            &format!("{any} `[A, B(Nat), C, *]`"),
        ),
        (
            "f : [*, A] -> Nat\n",
            "a tag row's `*` comes after all its tags",
            &format!("{any} `[A, *]`"),
        ),
    ]);
}

/// A signature written with a definition's parameters is told to name the
/// function alone, rather than read as a type's head.
#[test]
fn a_signature_names_the_function_without_its_parameters() {
    let help = "write `parse : ...` with the parameters' types, and the parameters where it is defined, `parse(...) -> ...`";
    assert_errors(&[
        (
            "parse([a, b]) : Result(Nat, [Bad])\n",
            "a signature names the function without its parameters",
            help,
        ),
        (
            "parse(text) : Str -> Nat\n",
            "a signature names the function without its parameters",
            help,
        ),
    ]);
}

/// A record type's `*` is told as a tag row's is, of its fields.
#[test]
fn a_record_type_s_star_is_one_rest_after_a_comma() {
    let any = "for these fields or any others, write";
    assert_errors(&[
        (
            "f : {x: Nat, *, *} -> Nat\n",
            "a record type holds one `*`, written last",
            &format!("{any} `{{x: Nat, *}}`"),
        ),
        (
            "f : {*, *} -> Nat\n",
            "a record type holds one `*`, written last",
            "for any fields, write `{*}`",
        ),
        (
            "f : {x: Nat *} -> Nat\n",
            "a record type's `*` follows its fields after a comma",
            &format!("{any} `{{x: Nat, *}}`"),
        ),
        (
            "f : {x: Nat*} -> Nat\n",
            "a record type's `*` follows its fields after a comma",
            &format!("{any} `{{x: Nat, *}}`"),
        ),
        (
            "f : {x: Nat, *, y: Nat -> Nat} -> Nat\n",
            "a record type's `*` comes after all its fields",
            &format!("{any} `{{x: Nat, y: Nat -> Nat, *}}`"),
        ),
        (
            "f : {*, x: Nat} -> Nat\n",
            "a record type's `*` comes after all its fields",
            &format!("{any} `{{x: Nat, *}}`"),
        ),
    ]);
    // A rest named where a record type has none is not a field after it.
    let error = parse("f : {x: Nat, *r} -> Nat\n").unwrap_err();
    assert!(error.message.contains("found `r`"), "{}", error.message);
}

/// A file that is not Faun is read for its first twenty errors and no
/// further, each of which would otherwise cost as much as the text before it.
#[test]
fn a_file_is_read_no_further_than_its_first_twenty_errors() {
    let error = parse(&"x = )\n".repeat(25)).unwrap_err();
    assert_eq!(error.also.len() + 1, 20);
    assert_eq!(error.also.last().map(|last| last.line), Some(20));
    assert!(
        error
            .advice
            .notes
            .iter()
            .any(|note| note.contains("first 20 errors")),
        "{:?}",
        error.advice.notes
    );
}

/// An error inside a block passes over the rest of the line holding it,
/// so the block's later lines are not read as lines of the file.
#[test]
fn an_error_inside_a_block_passes_over_its_line_whole() {
    let error = parse(
        "f(x) -> (\n  y = x is (\n    0 then (\n      z = 1 1\n    )\n    _ then 2\n  )\n  y\n)\ng(y) -> y +\n",
    )
    .unwrap_err();
    let messages: Vec<_> = std::iter::once(&error)
        .chain(&error.also)
        .map(|error| (error.line, error.message.as_str()))
        .collect();
    assert_eq!(messages.len(), 2, "{messages:?}");
    assert_eq!(messages[0].0, 4, "{messages:?}");
    assert_eq!(messages[1].0, 11);
}

/// The clauses of `source`, in order, and the tree they are in.
fn clauses(source: &str) -> (Tree, Vec<Clause>) {
    let module = parse(source).unwrap();
    let clauses = module
        .items
        .into_iter()
        .filter_map(|item| match item {
            Item::Clause(clause) => Some(clause),
            _ => None,
        })
        .collect();
    (module.tree, clauses)
}

#[test]
fn a_guard_stands_between_a_clause_s_patterns_and_its_arrow() {
    let (tree, read) = clauses(
        "f(Some(x), y) if x > 1 & y.ok() | !x -> (\n  z = x\n  z\n)\nf(_, _) -> 0\ng(x) if\n  x -> x\n",
    );
    let [guarded, fallback, continued] = &read[..] else {
        panic!("three clauses, found {read:?}");
    };
    assert!(matches!(
        guarded.guard.map(|guard| tree[guard].kind),
        Some(ExprKind::Binary {
            op: BinaryOp::Or,
            ..
        })
    ));
    assert_eq!(lines(&tree, guarded.body).len(), 2);
    assert!(fallback.guard.is_none());
    assert!(matches!(
        continued.guard.map(|guard| tree[guard].kind),
        Some(ExprKind::Name(_))
    ));
}

#[test]
fn a_guard_is_one_expression_and_only_a_clause_has_one() {
    for (source, said) in [
        ("f(x) if -> x\n", "expected an expression, found `->`"),
        ("f(x) if x\n", "expected `->`"),
        ("f(x) if x if y -> x\n", "expected `->`, found `if`"),
        ("f(x) if x = 1 -> x\n", "expected `->`, found `=`"),
        ("f(x) -> x if x\n", "found `if`"),
        ("f : Nat if x -> Nat\n", "found `if`"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(said), "{source}: {}", error.message);
    }
}

#[test]
fn a_range_s_ends_may_be_negated_or_left_open() {
    let written = patterns("f(_..-1, -3..5, 0.._, -2..-1) -> 1\n");
    let ends: Vec<_> = written
        .iter()
        .map(|pattern| match pattern {
            Pattern::Range { start, end, .. } => (
                start.map(|bound| bound.negative),
                end.map(|bound| bound.negative),
            ),
            other => panic!("a range, found {other:?}"),
        })
        .collect();
    assert_eq!(
        ends,
        [
            (None, Some(true)),
            (Some(true), Some(false)),
            (Some(false), None),
            (Some(true), Some(true)),
        ]
    );
}

#[test]
fn decimal_limits_do_not_depend_on_other_literals_in_the_file() {
    for suffix in ["", "\ntext = \"text\"", "\ncharacter = 'x'"] {
        for exponent in ["10001", "-10001", "4294967296"] {
            let source = format!("number = 1.0e{exponent}{suffix}");
            let error = parse(&source).unwrap_err();
            assert!(error.message.contains("reaches past 10000"), "{error}");
            assert_eq!((error.line, error.column), (1, 10));
        }
    }
    for exponent in ["10000", "-10000"] {
        parse(&format!("number = 1.0e{exponent}")).unwrap();
    }
}

#[test]
fn literal_validation_reaches_every_syntactic_position() {
    for source in [
        r#"value = "\q""#,
        r#"match("\q") -> 0"#,
        r"match('\q'..'z') -> 0",
        r"match(x) if x == '\q' -> 0",
        "value = (\n  x = '\\q'\n  x\n)",
        r"value = map(|'\q'| 0)",
        r#"value = "${'\q'}""#,
        r#"value = "${"\q"}""#,
        "T : Nat.(\n  value = \"\\q\"\n)",
        r#"expect "\q" == """#,
        r#"package {uses: {dep: "\q"}}"#,
        r#"package {faun: "\q"}"#,
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.contains("unknown escape"),
            "{source}: {error}"
        );
    }
}

#[test]
fn literal_errors_cover_the_literal_at_its_unicode_source_position() {
    let source = "value = (\"é\", '\\q')";
    let error = parse(source).unwrap_err();
    let start = source.find("'\\q'").unwrap();
    assert_eq!((error.offset, error.end), (start, start + 4));
    assert_eq!((error.line, error.column), (1, 15));
}

#[test]
fn a_discarded_value_must_be_an_effect_in_every_kind_of_body() {
    for source in [
        "value(x) -> (\n  x\n  x\n)",
        "value(x) -> (\n  f(x)\n  x\n)",
        "value(x) -> (\n  x.f()\n  x\n)",
        "T : Nat.(\n  value(x) -> (\n    x\n    x\n  )\n)",
        "expect (\n  True\n  True\n)",
        "value(x) -> [(\n  x\n  x\n)]",
        "value(x) -> (\n  f(x)?\n  x\n)",
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.contains("then thrown away"),
            "{source}: {error}"
        );
    }
    for source in [
        "value(x) -> (\n  f!(x)\n  x\n)",
        "value(x) -> (\n  x.f!()\n  x\n)",
        "value(x) -> (\n  f!(x)?\n  x\n)",
        "value(x) -> (\n  x.f!()?\n  x\n)",
        "value(x) -> (\n  _ = f(x)\n  x\n)",
        "value(x) -> x",
        "T : Nat.(\n  value(x) -> (\n    f!(x)\n    x\n  )\n)",
        "expect (\n  f!()\n  True\n)",
    ] {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

/// An `if` takes everything after its `else`, so as an operand it is
/// refused, saying to put it in parentheses, and in parentheses it is read.
#[test]
fn an_if_as_an_operand_is_written_in_parentheses() {
    let error = parse("offset(late) -> 1 + if late then 10 else 0").unwrap_err();
    assert!(error.message.contains("written in parentheses"), "{error}");
    assert!(parse("offset(late) -> 1 + (if late then 10 else 0)").is_ok());
}

/// A test answers a `Bool`, so testing it again or comparing it is refused,
/// each saying what to write instead.
#[test]
fn a_test_is_not_tested_again_or_compared() {
    let error = parse("f(x) -> x is A is B").unwrap_err();
    assert!(error.message.contains("join tests with `&`"), "{error}");
    let error = parse("f(x) -> x is 3 == y").unwrap_err();
    assert!(error.message.contains("put it in parentheses"), "{error}");
    assert!(parse("f(x) -> (x is 3) == y").is_ok());
}

/// `^` has no order with `&` or `|`: beside either unparenthesized it is
/// refused at the second operator, offering both groupings, which are
/// read.
#[test]
fn xor_takes_parentheses_beside_and_or_or() {
    for (source, first, second) in [
        ("f(a, b, c) -> a ^ b & c", "^", "&"),
        ("f(a, b, c) -> a & b ^ c", "&", "^"),
        ("f(a, b, c) -> a ^ b | c", "^", "|"),
        ("f(a, b, c) -> a | b ^ c", "|", "^"),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(
            error.message,
            format!(
                "`{first}` and `{second}` need parentheses together: \
                 write `(a {first} b) {second} c` or `a {first} (b {second} c)`"
            ),
            "{source}"
        );
        assert_eq!(&source[error.offset..error.end], second, "{source}");
        for grouped in [
            format!("f(a, b, c) -> (a {first} b) {second} c"),
            format!("f(a, b, c) -> a {first} (b {second} c)"),
        ] {
            parse(&grouped).unwrap_or_else(|error| panic!("{grouped}: {error}"));
        }
    }
}

/// A refusal of `^` beside `&` or `|` shows the operands as written, the
/// nearest operator on the left being the one it stands beside, and falls
/// on a line beginning with the second, which goes on with the line before.
#[test]
fn xor_beside_and_or_or_is_refused_as_written() {
    let error = parse("f(x, y) -> x == 1 ^ y < 2 ^ !x & y").unwrap_err();
    assert!(
        error
            .message
            .ends_with("write `(x == 1 ^ y < 2 ^ !x) & y` or `x == 1 ^ y < 2 ^ (!x & y)`"),
        "{error}"
    );
    let error = parse("f(a, b, c, d) -> a | b & c ^ d").unwrap_err();
    assert!(
        error
            .message
            .starts_with("`&` and `^` need parentheses together: write `(b & c) ^ d`"),
        "{error}"
    );
    let error = parse("f(a, b, c) -> a & b\n  ^ c").unwrap_err();
    assert!(
        error.message.contains("need parentheses together"),
        "{error}"
    );
    assert_eq!((error.line, error.column), (2, 3), "{error}");
}

/// `&` binds tighter than `|` without parentheses, and each of `&`, `|`
/// and `^` chains with itself, left first.
#[test]
fn and_binds_before_or_and_each_chains() {
    for (source, outer, inner_left) in [
        ("f(a, b, c) -> a & b | c", BinaryOp::Or, Some(BinaryOp::And)),
        ("f(a, b, c) -> a | b & c", BinaryOp::Or, None),
        (
            "f(a, b, c) -> a & b & c",
            BinaryOp::And,
            Some(BinaryOp::And),
        ),
        ("f(a, b, c) -> a | b | c", BinaryOp::Or, Some(BinaryOp::Or)),
        (
            "f(a, b, c) -> a ^ b ^ c",
            BinaryOp::Xor,
            Some(BinaryOp::Xor),
        ),
    ] {
        let (tree, mut read) = clauses(source);
        let clause = read.remove(0);
        let ExprKind::Binary { op, left, right } = tree[clause.body].kind else {
            panic!("{source}: {:?}", tree[clause.body]);
        };
        assert_eq!(op, outer, "{source}");
        match inner_left {
            Some(inner) => assert!(
                matches!(tree[left].kind, ExprKind::Binary { op, .. } if op == inner),
                "{source}: left first"
            ),
            None => assert!(
                matches!(
                    tree[right].kind,
                    ExprKind::Binary {
                        op: BinaryOp::And,
                        ..
                    }
                ),
                "{source}: `&` first"
            ),
        }
    }
}

/// `&`, `|` and `^` are looser than comparisons and arithmetic, so
/// conditions join without parentheses, and parenthesized and broken
/// across lines they are read.
#[test]
fn and_or_and_xor_join_comparisons() {
    for source in [
        "f(x, y) -> x == 3 & y == 5",
        "f(x, y) -> x + 1 < y * 2 | x - 1 >= y % 3",
        "f(x, y) -> x == 1 ^ y + 1 > 2",
        "f(x, y) -> x is Ok(v) & v < 100",
        "f(x, y) -> (x & y) == y ^ x != y",
        "f(x, y, z) -> ((x ^ y) | z) == x",
        "f(a, b, c) -> a ^ (b | c) ^ (a & b)",
        "f(a, b, c) -> a &\n  b |\n  c",
        "f(a, b, c) -> a\n  ^ b\n  ^ c",
        "f(a, b, c) -> (a ^ b)\n  | c",
    ] {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let (tree, read) = clauses("f(x, y) -> x == 3 ^ y + 1 > 5");
    let ExprKind::Binary {
        op: BinaryOp::Xor,
        left,
        right,
    } = tree[read[0].body].kind
    else {
        panic!("{:?}", tree[read[0].body]);
    };
    assert!(matches!(
        tree[left].kind,
        ExprKind::Binary {
            op: BinaryOp::Equal,
            ..
        }
    ));
    assert!(matches!(
        tree[right].kind,
        ExprKind::Binary {
            op: BinaryOp::Greater,
            ..
        }
    ));
}

/// A shift has no order with arithmetic, `&`, `|`, `^` or the other shift:
/// beside any of them unparenthesized it is refused at the second
/// operator, either way round, offering both groupings, which are read.
#[test]
fn a_shift_takes_parentheses_beside_arithmetic_and_bits() {
    for shift in ["<<", ">>"] {
        for other in ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"] {
            if other == shift {
                continue;
            }
            for (first, second) in [(shift, other), (other, shift)] {
                let source = format!("f(a, b, c) -> a {first} b {second} c");
                let error = parse(&source).unwrap_err();
                assert_eq!(
                    error.message,
                    format!(
                        "`{first}` and `{second}` need parentheses together: \
                         write `(a {first} b) {second} c` or `a {first} (b {second} c)`"
                    ),
                    "{source}"
                );
                assert_eq!(&source[error.offset..error.end], second, "{source}");
                for grouped in [
                    format!("f(a, b, c) -> (a {first} b) {second} c"),
                    format!("f(a, b, c) -> a {first} (b {second} c)"),
                ] {
                    parse(&grouped).unwrap_or_else(|error| panic!("{grouped}: {error}"));
                }
            }
        }
    }
}

/// A shift does not chain: `x << a << b` is refused at the second, which
/// offers the grouping a chain would read.
#[test]
fn a_shift_does_not_chain() {
    for shift in ["<<", ">>"] {
        let source = format!("f(x, a, b) -> x {shift} a {shift} b");
        let error = parse(&source).unwrap_err();
        assert_eq!(
            error.message,
            format!("`{shift}` does not chain: write `(x {shift} a) {shift} b`"),
            "{source}"
        );
        assert_eq!(&source[error.offset..error.end], shift, "{source}");
        for grouped in [
            format!("f(x, a, b) -> (x {shift} a) {shift} b"),
            format!("f(x, a, b) -> x {shift} (a {shift} b)"),
        ] {
            parse(&grouped).unwrap_or_else(|error| panic!("{grouped}: {error}"));
        }
    }
}

/// A refusal of a shift shows the operands as written, the operator it
/// stands beside being the nearest, across a call, a prefix or a line
/// beginning with it; one a comparison takes in is ordered by it, on
/// either side.
#[test]
fn a_shift_is_refused_as_written() {
    for (source, message) in [
        (
            "f(x, y) -> x.low() << 8 | y",
            "`<<` and `|` need parentheses together: write `(x.low() << 8) | y` or `x.low() << (8 | y)`",
        ),
        (
            "f(x, y) -> x * 2 + y >> 1",
            "`+` and `>>` need parentheses together: write `(x * 2 + y) >> 1` or `x * 2 + (y >> 1)`",
        ),
        (
            "f(x, y) -> x | y & x << 2",
            "`&` and `<<` need parentheses together: write `(y & x) << 2` or `y & (x << 2)`",
        ),
        (
            "f(x, y) -> x ^ -y << 2",
            "`^` and `<<` need parentheses together: write `(x ^ -y) << 2` or `x ^ (-y << 2)`",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(error.message, message, "{source}");
    }
    let error = parse("f(x, y) -> x\n  << 8\n  | y").unwrap_err();
    assert!(
        error
            .message
            .starts_with("`<<` and `|` need parentheses together"),
        "{error}"
    );
    assert_eq!((error.line, error.column), (3, 3), "{error}");
    let error = parse("f(x, y) -> x & y\n  << 8").unwrap_err();
    assert_eq!((error.line, error.column), (2, 3), "{error}");
}

const SHIFTS_BESIDE_COMPARISONS: [&str; 13] = [
    "f(x, y) -> x << 3 == y",
    "f(x, y) -> y == x << 3",
    "f(x, y) -> x >> 1 < y << 1",
    "f(x, y) -> x == 1 & y >> 3 == 2",
    "f(x, y) -> y >> 3 == 2 & x == 1",
    "f(x, y) -> x & y << 2 == y",
    "f(x, y) -> x == y << 2 | y",
    "f(x, y) -> x << 2 is 8",
    "f(x, y) -> (x >> 5) & 7",
    "f(x, y) -> (x << 8) | y",
    "f(x, y) -> ((x << 8) | y) >> 4 == (x + 1) << 2",
    "f(x, y) -> x.shift_left(3) == x << 3",
    "f(x, y) -> x\n  << 3\n  == y",
];

/// A shift binds tighter than a comparison and looser than a call or a
/// prefix, so a comparison of shifts, and shifts joined by comparisons,
/// need no parentheses, and parenthesized shifts mix with anything.
#[test]
fn a_shift_binds_tighter_than_a_comparison() {
    for source in SHIFTS_BESIDE_COMPARISONS {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let (tree, read) = clauses("f(x, y) -> -x.low() << 3 == y >> 1");
    let ExprKind::Binary {
        op: BinaryOp::Equal,
        left,
        right,
    } = tree[read[0].body].kind
    else {
        panic!("{:?}", tree[read[0].body]);
    };
    let ExprKind::Binary {
        op: BinaryOp::ShiftLeft,
        left: shifted,
        ..
    } = tree[left].kind
    else {
        panic!("{:?}", tree[left]);
    };
    assert!(
        matches!(tree[shifted].kind, ExprKind::Unary(..)),
        "{:?}",
        tree[shifted]
    );
    assert!(matches!(
        tree[right].kind,
        ExprKind::Binary {
            op: BinaryOp::ShiftRight,
            ..
        }
    ));
}

/// A block answers its last line where that is a value, and `{}` where it
/// is a binding or a leaving line.
#[test]
fn a_block_ending_in_no_value_answers_nothing() {
    for source in [
        "f(x) -> (\n  y = x\n)",
        "f(x) -> (y = x)",
        "f(x) -> (\n  y = x\n  y > 0 else return 0\n)",
        "f(x) -> (\n  y = x\n  if y return 0\n)",
    ] {
        // As written, the block's last line is no value; it answers `{}`
        // once resolved.
        let (tree, read) = clauses(source);
        let written = lines(&tree, read[0].body);
        assert!(
            !matches!(written.last(), Some(Statement::Value(_))),
            "{source}: {written:?}"
        );
    }
}

/// A parenthesis holds lines; a tuple's member and an arm's pattern are
/// values, so a binding, a leaving line or a loop before a `,` or `->` is
/// refused, saying where it stands.
#[test]
fn a_tuple_s_member_and_an_arm_s_pattern_are_values() {
    for source in [
        "f(x) -> (y = x, 2)",
        "f(x) -> (x > 0 else return 0, 2)",
        "f(x) -> (if x return 0, 2)",
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.contains("a tuple's member is a value"),
            "{error}"
        );
    }
    let error = parse("f(x) -> x is (\n  y = 1 then y\n)").unwrap_err();
    assert!(
        error.message.contains("an arm's pattern is a value"),
        "{error}"
    );
    assert!(parse("f(x) -> (if x then 1 else 2, 3)").is_ok());
}

/// A lambda stands only as an argument, with a parameter or more, and a
/// list holds one rest; each refusal says what to write instead.
#[test]
fn a_lambda_is_an_argument_and_a_list_holds_one_rest() {
    let error = parse("f(n) -> (|x| x + 1)(n)\n").unwrap_err();
    assert!(
        error.message.contains("only as a call's argument"),
        "{error}"
    );
    let error = parse("f(n) -> [n].map(|| 3)\n").unwrap_err();
    assert!(error.message.contains("one parameter or more"), "{error}");
    let error = parse("f(a, b) -> a | | b\n").unwrap_err();
    assert!(error.message.contains("expected"), "{error}");
    let error = parse("f(xs) -> [*xs, *xs]\n").unwrap_err();
    assert!(error.message.contains("one rest"), "{error}");
    assert!(parse("f(xs) -> [[*xs], *xs]\n").is_ok());
}

/// `==name` compares a part, so an arm cannot begin with one, and the
/// message says how to compare the whole value.
#[test]
fn an_arm_does_not_begin_with_equals() {
    let error = parse("f(n) -> n is (\n  0 then 1\n  ==limit then 2\n  _ then 3\n)").unwrap_err();
    assert!(error.message.contains("no line begins"), "{error}");
    assert!(parse("f(n) -> n is (\n  0 then 1\n    == 2\n  _ then 3\n)").is_ok());
}

/// A body leaves only by a leaving line, whose `else` is followed by a
/// leave: `return` stands nowhere else, and an `else` going on is refused.
#[test]
fn a_body_leaves_only_by_a_leaving_line() {
    let error = parse("f(n) -> return n").unwrap_err();
    assert!(error.message.contains("only by a leaving line"), "{error}");
    let error = parse("f(n) -> (\n  n > 0 else 0\n  n\n)").unwrap_err();
    assert!(error.message.contains("`return`"), "{error}");
    let error = parse("f(xs) -> (\n  for x in xs do (\n    x\n  )\n  0\n)").unwrap_err();
    assert!(error.message.contains("no `for` loop"), "{error}");
    let error = parse("f(xs) -> (\n  while xs is [_, *xs] do (\n    xs\n  )\n  0\n)").unwrap_err();
    assert!(error.message.contains("no `while` loop"), "{error}");
    let error = parse("f(x) -> g (x)").unwrap_err();
    assert!(error.message.contains("touches what it calls"), "{error}");
}

/// An arm's value follows `then`, or the arm leaves, where the `is` is a
/// line's value or a body's answer; on a line of its own, arms go on with
/// `{}`.
#[test]
fn an_arm_answers_after_then_or_leaves() {
    let bound = "f(r) -> (\n  y = r is (\n    Ok(v) then v\n    Err(e) return 0\n  )\n  y\n)\n";
    assert!(parse(bound).is_ok());
    let alone = "f(x) -> (\n  x is (\n    0 return 1\n    _ then {}\n  )\n  0\n)\n";
    let (tree, written) = body(alone);
    assert!(
        matches!(lines(&tree, written)[0], Statement::Value(arms) if tree.is_unit_valued(arms)),
        "arms on a line of their own go on with nothing"
    );
    let error = parse("f(r) -> g(r is (\n  Ok(v) then v\n  Err(_) return 0\n))\n").unwrap_err();
    assert!(
        error.message.contains("an arm leaves only where"),
        "{error}"
    );
    let error = parse("f(r) -> r is (\n  Ok(v) -> v\n)\n").unwrap_err();
    assert!(error.message.contains("follows `then`"), "{error}");
}
