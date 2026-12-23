use super::ast::{
    BinaryOp, Branch, Clause, ExprId, ExprKind, Item, Pattern, Statement, Tree, UnaryOp,
};
use super::parse;

#[test]
fn reports_token_position() {
    let error = parse("id(x) -> x\nnext(x) -> @").unwrap_err();
    assert_eq!((error.line, error.column), (2, 12));
    assert!(error.message.text.contains("unknown character `@`"));
}

#[test]
fn expects_type_after_arrow() {
    let error = parse("main! : Host => \n").unwrap_err();
    assert_eq!(
        error.message.text,
        "expected a type before the end of the file"
    );
}

/// The one body of `source`'s one clause, and the tree it is in.
fn body(source: &str) -> (Tree, ExprId) {
    let mut module = parse(source).unwrap();
    match module.items.pop() {
        Some(Item::Clause(clause)) => {
            let body = first_branch(&module.tree, &clause).result;
            (module.tree, body)
        }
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
fn requires_multiline_body_block() {
    for (source, said) in [
        ("f(x) ->\n  y = x\n  y\n", "this binding is outside a block"),
        (
            "expect\n  y = 1\n  y == 1\n",
            "this binding is outside a block",
        ),
        ("f(x) -> x\n  x\n", "this line defines nothing"),
        (
            "f(x) -> (\n  y = x\n  y\ng(x) -> x\n",
            "this `(` needs a closing `)`",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
}

#[test]
fn parses_parameterless_values() {
    let (_, read) = clauses("origin = (0, 0)\n");
    assert!(read[0].patterns.is_empty());
    for (source, said) in [
        (
            "origin() -> (0, 0)\n",
            "function `origin` needs a parameter",
        ),
        ("(x, y) = (0, 0)\n", "this line needs a name to define"),
        ("(origin) = (0, 0)\n", "this line needs a name to define"),
        ("f(x).y -> 1\n", "this line defines nothing"),
        ("Origin = (0, 0)\n", "expected"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
}

#[test]
fn parses_nested_field_updates() {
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
            .text
            .contains("field `asm.macros` needs a value"),
        "{}",
        error.message.text
    );
}

#[test]
fn accepts_block_expressions() {
    let (tree, written) = body("f(x) -> [1].map(|y| (\n  z = y\n  z + x\n))\n");
    let ExprKind::Method { arguments, .. } = tree[written].kind else {
        panic!("a method call, found {:?}", tree[written].kind);
    };
    assert!(matches!(
        tree[tree.get(arguments, 0)].kind,
        ExprKind::Lambda(_, body) if lines(&tree, body).len() == 2
    ));
    let (tree, read) = clauses("f(x) if (\n  y = x\n  y > 1\n) then x\n");
    assert!(matches!(
        first_branch(&tree, &read[0])
            .guard
            .map(|guard| tree[guard].kind),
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
fn preserves_block_statement_order() {
    let (tree, written) = body("f(x) -> (\n  log!(x)\n  y = x\n  (-y)\n)\n");
    let written = lines(&tree, written);
    assert!(matches!(
        written[..],
        [Statement::Value(_), Statement::Binding { .. }, Statement::Value(answer)]
            if matches!(tree[answer].kind, ExprKind::Paren(negated)
                if matches!(tree[negated].kind, ExprKind::Unary(UnaryOp::Negate, _)))
    ));
}

#[test]
fn continues_multiline_expressions() {
    let (tree, written) = body("f(x) ->\n  x\n    .g() +\n    1 *\n    2\n");
    assert!(matches!(
        tree[written].kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            ..
        }
    ));
    let module = parse(
        "sum : List(a) -> a where\n  a.zero : a &\n  a.add : (a, a) -> a\nsum(values) -> values\n",
    )
    .unwrap();
    assert!(matches!(
        &module.items[0],
        Item::Signature(signature) if signature.constraints.len() == 2
    ));
}

#[test]
fn joins_bounds_with_and() {
    let module = parse("f : a -> a where a.zero : a & Show(a) & a.add : (a, a) -> a\n").unwrap();
    assert!(matches!(
        &module.items[0],
        Item::Signature(signature) if signature.constraints.len() == 3
    ));
    for (source, said) in [
        (
            "f : a -> a where\n  a.zero : a\n  a.add : (a, a) -> a\n",
            "this constraint needs `&` before it",
        ),
        (
            "f : a -> a where a.zero : a, Show(a)\n",
            "constraints are joined by `&`",
        ),
        (
            "f : a -> a where\n  a.zero : a &\nf(x) -> x\n",
            "this `&` has nothing after it",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
}

#[test]
fn requires_commas_between_elements() {
    let (tree, written) = body("f(a, b) ->\n  [a - b, a- b, a-b,]\n");
    assert!(matches!(
        tree[written].kind,
        ExprKind::List(elements, None) if elements.len() == 3
            && tree[elements].iter().all(|&element| matches!(tree[element].kind, ExprKind::Binary { .. }))
    ));
    // Space means nothing: a spaced prefix or operator reads as a tight one,
    // so a missing comma before `-b` makes one subtraction.
    for source in [
        "f(a, b) -> [a -b]\n",
        "f(a) -> - a\n",
        "f(a) -> ! a\n",
        "f(a, b) -> [a *b]\n",
        "f(a, b) -> a ==b\n",
        "f(xs, b) -> xs is [== b]\n",
    ] {
        assert!(parse(source).is_ok(), "{source}");
    }
    let error = parse("f(a b) -> a\n").unwrap_err();
    assert!(error.message.text.contains("`,`"), "{}", error.message.text);
    let error = parse("f(a) -> (a,)\n").unwrap_err();
    assert!(
        error.message.text.contains("only one member"),
        "{}",
        error.message.text
    );
    let (tree, written) = body("f(a) ->\n  [-4, -5, *a]\n");
    assert!(matches!(tree[written].kind, ExprKind::List(elements, Some(_)) if elements.len() == 2));
}

#[test]
fn parses_deep_parentheses() {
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
fn accepts_open_tag_rows() {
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
        ("f : [*, A] -> Nat\n", "cannot have tags after its `*`"),
        ("f : [A, *r] -> Nat\n", "expected `]`, found `r`"),
        ("f : [A, *, *] -> Nat\n", "cannot have a second `*`"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
    let error = parse("f : [A, \n").unwrap_err();
    assert_eq!(error.message.text, "this `[` needs a closing `]`");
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
fn parses_pattern_forms() {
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
fn rejects_misplaced_patterns() {
    for (source, said) in [
        ("f(x + 1) -> x\n", "`x + 1` is not a pattern"),
        ("f(g(x)) -> x\n", "`g(x)` is not a pattern"),
        ("f(x) -> _\n", "`_` is a pattern, not a value"),
        ("f(x) -> [x, *]\n", "this `*` needs a list after it"),
        ("f(x) -> 1..2\n", "`1..2` is a pattern, not a value"),
        ("f(9..0) -> 1\n", "`9..0` is reversed"),
        ("f(-1..-5) -> 1\n", "`-1..-5` is reversed"),
        ("f(1..-1) -> 1\n", "`1..-1` is reversed"),
        ("f(_.._) -> 1\n", "no start and no end"),
        ("f(-(1..3)) -> 1\n", "`-(1..3)` is not a pattern"),
        (
            "f(x) -> x\nf : Nat -> Nat\nz\n",
            "this line defines nothing",
        ),
        ("F(x) -> x\n", "`F` is a type's name, not a function's"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
}

#[test]
fn reports_multiple_parse_errors() {
    let error =
        parse("f(x) -> [x,,]\ng(y) -> y\nh(z) -> [z w]\nk(w) -> w)\nm(v) -> v\n").unwrap_err();
    let messages: Vec<_> = std::iter::once(&error)
        .chain(&error.also)
        .map(|error| (error.line, error.message.text.as_str()))
        .collect();
    assert_eq!(messages.len(), 3, "{messages:?}");
    assert_eq!(messages[0].0, 1);
    assert!(messages[0].1.contains("found `,`"), "{messages:?}");
    assert_eq!(messages[1].0, 3);
    assert!(messages[1].1.contains("`,`"), "{messages:?}");
    assert_eq!(messages[2].0, 4);
    assert!(messages[2].1.contains("no opening `(`"), "{messages:?}");
}

/// Each source is rejected with the message and help given: a row's `*`
/// misplaced is told with the row written as it should be.
fn assert_errors(cases: &[(&str, &str, &str)]) {
    for &(source, message, help) in cases {
        let error = parse(source).unwrap_err();
        assert_eq!(error.message.text, message, "{source}");
        assert_eq!(error.message.advice.help, [help], "{source}");
    }
}

/// A tag row's `*` is one rest, after a comma and its tags: a second `*`,
/// one with no comma before it, or tags after it, is told so with the row
/// written as it should be, not with a list's advice.
#[test]
fn validates_tag_row_rest() {
    let any = "for these tags or any others";
    assert_errors(&[
        (
            "f : [A, B(Nat), *, *] -> Nat\n",
            "this tag row cannot have a second `*`",
            &format!("write `[A, B(Nat), *]` {any}"),
        ),
        (
            "f : [*, *] -> Nat\n",
            "this tag row cannot have a second `*`",
            "write `[*]` for any tags",
        ),
        (
            "f : [A *] -> Nat\n",
            "this `*` needs a comma before it",
            &format!("write `[A, *]` {any}"),
        ),
        (
            "f : [A*] -> Nat\n",
            "this `*` needs a comma before it",
            &format!("write `[A, *]` {any}"),
        ),
        (
            "f : [A, *, B(Nat), C] -> Nat\n",
            "this tag row cannot have tags after its `*`",
            &format!("write `[A, B(Nat), C, *]` {any}"),
        ),
        (
            "f : [*, A] -> Nat\n",
            "this tag row cannot have tags after its `*`",
            &format!("write `[A, *]` {any}"),
        ),
    ]);
}

/// A signature written with a definition's parameters is told to name the
/// function alone, rather than read as a type's head.
#[test]
fn rejects_signature_parameter_names() {
    let help = "write only the types: `parse : … -> …`";
    assert_errors(&[
        (
            "parse([a, b]) : Result(Nat, [Bad])\n",
            "signature `parse` cannot name parameters",
            help,
        ),
        (
            "parse(text) : Str -> Nat\n",
            "signature `parse` cannot name parameters",
            help,
        ),
    ]);
}

#[test]
fn validates_record_type_rest() {
    let any = "for these fields or any others";
    assert_errors(&[
        (
            "f : {x: Nat, *, *} -> Nat\n",
            "this record type cannot have a second `*`",
            &format!("write `{{x: Nat, *}}` {any}"),
        ),
        (
            "f : {*, *} -> Nat\n",
            "this record type cannot have a second `*`",
            "write `{*}` for any fields",
        ),
        (
            "f : {x: Nat *} -> Nat\n",
            "this `*` needs a comma before it",
            &format!("write `{{x: Nat, *}}` {any}"),
        ),
        (
            "f : {x: Nat*} -> Nat\n",
            "this `*` needs a comma before it",
            &format!("write `{{x: Nat, *}}` {any}"),
        ),
        (
            "f : {x: Nat, *, y: Nat -> Nat} -> Nat\n",
            "this record type cannot have fields after its `*`",
            &format!("write `{{x: Nat, y: Nat -> Nat, *}}` {any}"),
        ),
        (
            "f : {*, x: Nat} -> Nat\n",
            "this record type cannot have fields after its `*`",
            &format!("write `{{x: Nat, *}}` {any}"),
        ),
    ]);
    // A rest named where a record type has none is not a field after it.
    let error = parse("f : {x: Nat, *r} -> Nat\n").unwrap_err();
    assert!(
        error.message.text.contains("found `r`"),
        "{}",
        error.message.text
    );
}

/// A file that is not Faun is read for its first twenty errors and no
/// further, each of which would otherwise cost as much as the text before it.
#[test]
fn caps_parse_errors_at_twenty() {
    let error = parse(&"x = )\n".repeat(25)).unwrap_err();
    assert_eq!(error.also.len() + 1, 20);
    assert_eq!(error.also.last().map(|last| last.line), Some(20));
    assert!(
        error
            .message
            .advice
            .notes
            .iter()
            .any(|note| note.contains("after 20 errors")),
        "{:?}",
        error.message.advice.notes
    );
}

/// An error inside a block passes over the rest of the line holding it,
/// so the block's later lines are not read as lines of the file.
#[test]
fn recovers_after_bad_block_line() {
    let error = parse(
        "f(x) -> (\n  y = x is (\n    0 then (\n      z = 1 @\n    )\n    _ then 2\n  )\n  y\n)\ng(y) -> y +\n",
    )
    .unwrap_err();
    let messages: Vec<_> = std::iter::once(&error)
        .chain(&error.also)
        .map(|error| (error.line, error.message.text.as_str()))
        .collect();
    assert_eq!(messages.len(), 2, "{messages:?}");
    assert_eq!(messages[0].0, 4, "{messages:?}");
    assert_eq!(messages[1].0, 10);
}

fn first_branch(tree: &Tree, clause: &Clause) -> Branch {
    let branch = tree.branches(clause.results).next();
    branch.expect("a clause has a result")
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
fn parses_clause_guard() {
    let (tree, read) = clauses(
        "f(Some(x), y) if x > 1 & y.ok() | !x then (\n  z = x\n  z\n)\nf(_, _) -> 0\ng(x) if\n  x then x\n",
    );
    let [guarded, fallback, continued] = &read[..] else {
        panic!("three clauses, found {read:?}");
    };
    assert!(matches!(
        first_branch(&tree, guarded)
            .guard
            .map(|guard| tree[guard].kind),
        Some(ExprKind::Binary {
            op: BinaryOp::Or,
            ..
        })
    ));
    assert_eq!(lines(&tree, first_branch(&tree, guarded).result).len(), 2);
    assert!(first_branch(&tree, fallback).guard.is_none());
    assert!(matches!(
        first_branch(&tree, continued)
            .guard
            .map(|guard| tree[guard].kind),
        Some(ExprKind::Name(_))
    ));
}

#[test]
fn rejects_invalid_guards() {
    for (source, said) in [
        ("f(x) if -> x\n", "expected an expression, found `->`"),
        ("f(x) if x\n", "expected `then`"),
        ("f(x) if x if y then x\n", "expected `then`, found `if`"),
        ("f(x) if x = 1 then x\n", "expected `then`, found `=`"),
        ("f(x) -> x if x\n", "after the clause's result"),
        ("f : Nat if x -> Nat\n", "found `if`"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains(said),
            "{source}: {}",
            error.message.text
        );
    }
}

#[test]
fn accepts_open_and_negative_ranges() {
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
fn validates_decimal_limits_independently() {
    for suffix in ["", "\ntext = \"text\"", "\ncharacter = 'x'"] {
        for exponent in ["10001", "-10001", "4294967296"] {
            let source = format!("number = 1.0e{exponent}{suffix}");
            let error = parse(&source).unwrap_err();
            assert!(error.message.text.contains("outside ±10000"), "{error}");
            assert_eq!((error.line, error.column), (1, 14));
        }
    }
    for exponent in ["10000", "-10000"] {
        parse(&format!("number = 1.0e{exponent}")).unwrap();
    }
}

#[test]
fn validates_literals_in_all_positions() {
    for source in [
        r#"value = "\q""#,
        r#"match("\q") -> 0"#,
        r"match('\q'..'z') -> 0",
        r"match(x) if x == '\q' then 0",
        "value = (\n  x = '\\q'\n  x\n)",
        r"value = map(|'\q'| 0)",
        r#"value = "${'\q'}""#,
        "T : Nat.(\n  value = \"\\q\"\n)",
        r#"expect "\q" == """#,
        r#"package {uses: {dep: "\q"}}"#,
        r#"package {faun: "\q"}"#,
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains("unknown escape"),
            "{source}: {error}"
        );
    }
}

#[test]
fn locates_literal_after_unicode() {
    let source = "value = (\"é\", '\\q')";
    let error = parse(source).unwrap_err();
    let start = source.find("\\q").unwrap();
    assert_eq!((error.offset, error.end), (start, start + 2));
    assert_eq!((error.line, error.column), (1, 16));
}

#[test]
fn requires_effect_for_discard() {
    for source in [
        "value(x) -> (\n  x\n  x\n)",
        "value(x) -> (\n  f(x)\n  x\n)",
        "value(x) -> (\n  x.f()\n  x\n)",
        "T : Nat.(\n  value(x) -> (\n    x\n    x\n  )\n)",
        "expect (\n  True\n  True\n)",
        "value(x) -> [(\n  x\n  x\n)]",
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains("result is discarded"),
            "{source}: {error}"
        );
    }
    for source in [
        "value(x) -> (\n  f!(x)\n  x\n)",
        "value(x) -> (\n  x.f!()\n  x\n)",
        "value(x) -> (\n  f!(x)?\n  x\n)",
        "value(x) -> (\n  x.f!()?\n  x\n)",
        "value(x) -> (\n  f(x)?\n  x\n)",
        "value(x) -> (\n  _ = f(x)\n  x\n)",
        "value(x) -> x",
        "T : Nat.(\n  value(x) -> (\n    f!(x)\n    x\n  )\n)",
        "expect (\n  f!()\n  True\n)",
    ] {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

/// An `if` takes everything after its `else`, so as an operand it is
/// rejected, saying to put it in parentheses, and in parentheses it is read.
#[test]
fn requires_parenthesized_if_operand() {
    let error = parse("offset(late) -> 1 + if late then 10 else 0").unwrap_err();
    assert!(error.message.text.contains("needs parentheses"), "{error}");
    assert!(parse("offset(late) -> 1 + (if late then 10 else 0)").is_ok());
}

/// A test answers a `Bool`, so testing it again or comparing it is rejected,
/// each saying what to write instead.
#[test]
fn rejects_chained_pattern_tests() {
    let error = parse("f(x) -> x is A is B").unwrap_err();
    assert!(error.message.text.contains("another `is`"), "{error}");
    let error = parse("f(x) -> x is 3 == y").unwrap_err();
    assert!(error.message.text.contains("needs parentheses"), "{error}");
    assert!(parse("f(x) -> (x is 3) == y").is_ok());
}

/// `^` has no order with `&` or `|`: beside either unparenthesized it is
/// rejected at the second operator, offering both groupings, which are
/// read.
#[test]
fn requires_grouped_xor() {
    for (source, first, second) in [
        ("f(a, b, c) -> a ^ b & c", "^", "&"),
        ("f(a, b, c) -> a & b ^ c", "&", "^"),
        ("f(a, b, c) -> a ^ b | c", "^", "|"),
        ("f(a, b, c) -> a | b ^ c", "|", "^"),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(
            error.message.text,
            format!("`{first}` beside `{second}` needs parentheses"),
            "{source}"
        );
        assert_eq!(
            error.message.advice.help,
            [format!(
                "write `(a {first} b) {second} c` or `a {first} (b {second} c)`"
            )],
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

/// An error of `^` beside `&` or `|` shows the operands as written, the
/// nearest operator on the left being the one it stands beside, and falls
/// on a line beginning with the second, which continues with the line before.
#[test]
fn suggests_xor_groupings() {
    let error = parse("f(x, y) -> x == 1 ^ y < 2 ^ !x & y").unwrap_err();
    assert_eq!(
        error.message.advice.help,
        ["write `(x == 1 ^ y < 2 ^ !x) & y` or `x == 1 ^ y < 2 ^ (!x & y)`"]
    );
    let error = parse("f(a, b, c, d) -> a | b & c ^ d").unwrap_err();
    assert_eq!(
        error.message.advice.help,
        ["write `(b & c) ^ d` or `b & (c ^ d)`"]
    );
    let error = parse("f(a, b, c) -> a & b ^\n  c").unwrap_err();
    assert!(error.message.text.contains("needs parentheses"), "{error}");
    assert_eq!((error.line, error.column), (1, 21), "{error}");
}

/// `&` binds tighter than `|` without parentheses, and each of `&`, `|`
/// and `^` chains with itself, left first.
#[test]
fn and_binds_before_or() {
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
        let ExprKind::Binary { op, left, right } = tree[first_branch(&tree, &clause).result].kind
        else {
            panic!("{source}: {:?}", tree[first_branch(&tree, &clause).result]);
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
fn combines_comparisons_with_connectives() {
    for source in [
        "f(x, y) -> x == 3 & y == 5",
        "f(x, y) -> x + 1 < y * 2 | x - 1 >= y % 3",
        "f(x, y) -> x == 1 ^ y + 1 > 2",
        "f(x, y) -> x is Ok(v) & v < 100",
        "f(x, y) -> (x & y) == y ^ x != y",
        "f(x, y, z) -> ((x ^ y) | z) == x",
        "f(a, b, c) -> a ^ (b | c) ^ (a & b)",
        "f(a, b, c) -> a &\n  b |\n  c",
        "f(a, b, c) -> a ^\n  b ^\n  c",
        "f(a, b, c) -> (a ^ b) |\n  c",
    ] {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let (tree, read) = clauses("f(x, y) -> x == 3 ^ y + 1 > 5");
    let ExprKind::Binary {
        op: BinaryOp::Xor,
        left,
        right,
    } = tree[first_branch(&tree, &read[0]).result].kind
    else {
        panic!("{:?}", tree[first_branch(&tree, &read[0]).result]);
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
/// beside any of them unparenthesized it is rejected at the second
/// operator, either way round, offering both groupings, which are read.
#[test]
fn requires_grouped_shift() {
    for shift in ["<<", ">>"] {
        for other in ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"] {
            if other == shift {
                continue;
            }
            for (first, second) in [(shift, other), (other, shift)] {
                let source = format!("f(a, b, c) -> a {first} b {second} c");
                let error = parse(&source).unwrap_err();
                assert_eq!(
                    error.message.text,
                    format!("`{first}` beside `{second}` needs parentheses"),
                    "{source}"
                );
                assert_eq!(
                    error.message.advice.help,
                    [format!(
                        "write `(a {first} b) {second} c` or `a {first} (b {second} c)`"
                    )],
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

/// A shift does not chain: `x << a << b` is rejected at the second, which
/// offers the grouping a chain would read.
#[test]
fn rejects_chained_shifts() {
    for shift in ["<<", ">>"] {
        let source = format!("f(x, a, b) -> x {shift} a {shift} b");
        let error = parse(&source).unwrap_err();
        assert_eq!(
            error.message.text,
            format!("`{shift}` beside `{shift}` needs parentheses"),
            "{source}"
        );
        assert_eq!(
            error.message.advice.help,
            [format!("write `(x {shift} a) {shift} b`")],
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

/// An error of a shift shows the operands as written, the operator it
/// stands beside being the nearest, across a call, a prefix or a line
/// beginning with it; one a comparison takes in is ordered by it, on
/// either side.
#[test]
fn suggests_shift_groupings() {
    for (source, help) in [
        (
            "f(x, y) -> x.low() << 8 | y",
            "write `(x.low() << 8) | y` or `x.low() << (8 | y)`",
        ),
        (
            "f(x, y) -> x * 2 + y >> 1",
            "write `(x * 2 + y) >> 1` or `x * 2 + (y >> 1)`",
        ),
        (
            "f(x, y) -> x | y & x << 2",
            "write `(y & x) << 2` or `y & (x << 2)`",
        ),
        (
            "f(x, y) -> x ^ -y << 2",
            "write `(x ^ -y) << 2` or `x ^ (-y << 2)`",
        ),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(error.message.advice.help, [help], "{source}");
    }
    let error = parse("f(x, y) -> x <<\n  8 |\n  y").unwrap_err();
    assert!(
        error
            .message
            .text
            .starts_with("`<<` beside `|` needs parentheses"),
        "{error}"
    );
    assert_eq!((error.line, error.column), (2, 5), "{error}");
    let error = parse("f(x, y) -> x & y <<\n  8").unwrap_err();
    assert_eq!((error.line, error.column), (1, 18), "{error}");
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
    "f(x, y) -> x <<\n  3 ==\n  y",
];

/// A shift binds tighter than a comparison and looser than a call or a
/// prefix, so a comparison of shifts, and shifts joined by comparisons,
/// need no parentheses, and parenthesized shifts mix with anything.
#[test]
fn shifts_bind_before_comparisons() {
    for source in SHIFTS_BESIDE_COMPARISONS {
        parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    let (tree, read) = clauses("f(x, y) -> -x.low() << 3 == y >> 1");
    let ExprKind::Binary {
        op: BinaryOp::Equal,
        left,
        right,
    } = tree[first_branch(&tree, &read[0]).result].kind
    else {
        panic!("{:?}", tree[first_branch(&tree, &read[0]).result]);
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
fn accepts_blocks_without_tail_value() {
    for source in [
        "f(x) -> (\n  y = x\n)",
        "f(x) -> (y = x)",
        "f(x) -> (\n  y = x\n  y > 0 else return 0\n)",
        "f(x) -> (\n  y = x\n  if y return 0\n)",
    ] {
        // As written, the block's last line is no value; it answers `{}`
        // once resolved.
        let (tree, read) = clauses(source);
        let written = lines(&tree, first_branch(&tree, &read[0]).result);
        assert!(
            !matches!(written.last(), Some(Statement::Value(_))),
            "{source}: {written:?}"
        );
    }
}

/// A parenthesis holds lines; a tuple's member and an arm's pattern are
/// values, so a binding, a leaving line or a loop before a `,` or `->` is
/// rejected, saying where it stands.
#[test]
fn rejects_statements_in_value_positions() {
    for source in [
        "f(x) -> (y = x, 2)",
        "f(x) -> (x > 0 else return 0, 2)",
        "f(x) -> (if x return 0, 2)",
    ] {
        let error = parse(source).unwrap_err();
        assert!(
            error.message.text.contains("this tuple cannot contain"),
            "{error}"
        );
    }
    let error = parse("f(x) -> x is (\n  y = 1 then y\n)").unwrap_err();
    assert!(
        error
            .message
            .text
            .contains("this arm's pattern cannot contain"),
        "{error}"
    );
    assert!(parse("f(x) -> (if x then 1 else 2, 3)").is_ok());
}

/// A lambda stands only as an argument, with a parameter or more, and a
/// list pattern holds one rest; each refusal says what to write instead.
#[test]
fn validates_lambdas_and_list_rests() {
    let error = parse("f(n) -> (|x| x + 1)(n)\n").unwrap_err();
    assert!(
        error.message.text.contains("outside a call's arguments"),
        "{error}"
    );
    let error = parse("f(n) -> [n].map(|| 3)\n").unwrap_err();
    assert!(error.message.text.contains("needs a parameter"), "{error}");
    let error = parse("f(a, b) -> a | | b\n").unwrap_err();
    assert!(error.message.text.contains("expected"), "{error}");
    let error = parse("f([*xs, *ys]) -> xs\n").unwrap_err();
    assert!(error.message.text.contains("a second `*`"), "{error}");
    assert!(parse("f(xs) -> [*xs, 1, *xs]\n").is_ok());
    assert!(parse("f(xs) -> [[*xs], *xs]\n").is_ok());
}

/// A line beginning `==` carries on the one before, so `==name` cannot
/// begin an arm; in parentheses it reads as a pattern, which the checker
/// then refuses with how to compare the whole value.
#[test]
fn continues_a_line_beginning_with_equality() {
    let error = parse("f(n) -> n is (\n  0 then 1\n  ==limit then 2\n  _ then 3\n)").unwrap_err();
    assert!(
        error.message.text.contains("cannot begin a line"),
        "{error}"
    );
    assert!(parse("f(n) -> n is (\n  0 then 1\n  (==limit) then 2\n  _ then 3\n)").is_ok());
    assert!(parse("f(n) -> n is (\n  0 then 1 ==\n    2\n  _ then 3\n)").is_ok());
    assert!(parse("f(n) -> n is (\n  0 then 1\n    == 2\n  _ then 3\n)").is_ok());
}

/// A body leaves only by a leaving line, whose `else` is followed by a
/// leave: `return` stands nowhere else, and an `else` continuing is rejected.
#[test]
fn rejects_misplaced_returns() {
    let error = parse("f(n) -> return n").unwrap_err();
    assert!(error.message.text.contains("needs a condition"), "{error}");
    let error = parse("f(n) -> (\n  n > 0 else 0\n  n\n)").unwrap_err();
    assert!(error.message.text.contains("`return`"), "{error}");
    let error = parse("f(xs) -> (\n  for x in xs do (\n    x\n  )\n  0\n)").unwrap_err();
    assert!(
        error.message.text.contains("unknown keyword `for`"),
        "{error}"
    );
    let error = parse("f(xs) -> (\n  while xs is [_, *xs] do (\n    xs\n  )\n  0\n)").unwrap_err();
    assert!(
        error.message.text.contains("unknown keyword `while`"),
        "{error}"
    );
}

/// An arm's value follows `then`, or the arm leaves, where the `is` is a
/// line's value or a body's answer; on a line of its own, arms go on with
/// `{}`.
#[test]
fn parses_arm_values_and_returns() {
    let bound = "f(r) -> (\n  y = r is (\n    Ok(v) then v\n    Error(e) return 0\n  )\n  y\n)\n";
    assert!(parse(bound).is_ok());
    let alone = "f(x) -> (\n  x is (\n    0 return 1\n    _ then {}\n  )\n  0\n)\n";
    let (tree, written) = body(alone);
    assert!(
        matches!(lines(&tree, written)[0], Statement::Value(arms) if tree.is_unit_valued(arms, alone)),
        "arms on a line of their own go on with nothing"
    );
    let error = parse("f(r) -> g(r is (\n  Ok(v) then v\n  Error(_) return 0\n))\n").unwrap_err();
    assert!(
        error.message.text.contains("this arm cannot return early"),
        "{error}"
    );
    let error = parse("f(r) -> r is (\n  Ok(v) -> v\n)\n").unwrap_err();
    assert!(error.message.text.contains("needs `then`"), "{error}");
}
