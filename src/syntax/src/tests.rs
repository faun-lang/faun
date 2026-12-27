//! Tests that the tree keeps the source as written.

use super::ast::{ExprId, ExprKind, Item, MethodItem, Module, Pattern, Statement};
use super::lex;
use super::visit::{self, Visit};
use super::{DEEPEST, LateCheck, parse, parse_lenient};

fn clause_body(source: &str) -> (Module, ExprId) {
    let module = parse(source).unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
    let Some(Item::Clause(clause)) = module.items.first() else {
        panic!("{source}: one clause");
    };
    let body = clause.results.otherwise.expect("an unguarded clause");
    (module, body)
}

#[test]
fn keeps_guards_under_one_head() {
    let source = "f(x, y)\n  if x then 1\n  if y then 2\n  else 3\nf(_, _) if y then 4\n";
    let module = parse(source).unwrap();
    let tree = &module.tree;
    let branches: Vec<Vec<_>> = module
        .items
        .iter()
        .map(|item| match item {
            Item::Clause(clause) => tree
                .branches(clause.results)
                .map(|branch| {
                    (
                        branch.guard.is_some(),
                        tree[branch.result].span.text(source),
                    )
                })
                .collect(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        branches,
        [
            vec![(true, "1"), (true, "2"), (false, "3")],
            vec![(true, "4")]
        ]
    );
}

#[test]
fn keeps_block_lines_as_written() {
    let source =
        "f(x) -> (\n  log!(x)\n  y = x\n  y > 0 else return 0\n  if y > 9 return 9\n  z = y\n)\n";
    let (module, body) = clause_body(source);
    let tree = &module.tree;
    let ExprKind::Block(lines) = tree[body].kind else {
        panic!("a block");
    };
    assert!(matches!(
        tree[lines],
        [
            Statement::Value(_),
            Statement::Binding { .. },
            Statement::Else { .. },
            Statement::If { .. },
            Statement::Binding { .. },
        ]
    ));
    // The block's span runs from its `(` to its `)`.
    assert_eq!(tree[body].span.text(source), &source[8..source.len() - 1]);
}

#[test]
fn keeps_parentheses_and_sections_as_nodes() {
    let source = "f(xs) -> ((xs.map(.trim().size())))\n";
    let (module, body) = clause_body(source);
    let tree = &module.tree;
    assert!(matches!(tree[body].kind, ExprKind::Paren(_)));
    assert_eq!(tree[body].span.text(source), "((xs.map(.trim().size())))");
    let ExprKind::Method { arguments, .. } = tree[tree.bare(body)].kind else {
        panic!("a method call");
    };
    let section = tree.get(arguments, 0);
    assert!(matches!(tree[section].kind, ExprKind::Section(_)));
    assert_eq!(tree[section].span.text(source), ".trim().size()");
    let (module, _) = clause_body("f((x)) -> x\n");
    let Some(Item::Clause(clause)) = module.items.first() else {
        panic!("a clause");
    };
    let parameter = module.tree.get(clause.patterns, 0);
    assert!(matches!(module.tree[parameter], Pattern::Paren { .. }));
}

#[test]
fn keeps_expect_in_method_block() {
    let source = "Box : [Box(Nat)].(\n  get : Box -> Nat\n  get(Box(n)) -> n\n  expect Box(1).get() == 1\n\n  expect Box(2).get() == 2\n)\n";
    let module = parse(source).unwrap_or_else(|errors| panic!("{errors:?}"));
    assert_eq!(module.items.len(), 1, "no example is moved out");
    let Item::Data(data) = &module.items[0] else {
        panic!("a type");
    };
    assert!(matches!(
        module.tree[data.methods],
        [
            MethodItem::Signature(_),
            MethodItem::Clause(_),
            MethodItem::Expect(_),
            MethodItem::Expect(_)
        ]
    ));
}

#[test]
fn stops_after_the_error_limit() {
    let source = "f(x) -> @\n".repeat(super::ERRORS_SHOWN + 1);
    let (_, errors) = parse_lenient(&source);
    assert_eq!(errors.len(), super::ERRORS_SHOWN);
    assert_eq!(
        errors[0].message.advice.notes(),
        [format!(
            "the compiler stops reading a file after {} errors",
            super::ERRORS_SHOWN
        )]
    );
}

#[test]
fn lenient_parse_marks_failed_lines_as_errors() {
    let source = "f(x) -> x\ng(x) -> @\nh(x) -> (x\n";
    let (module, errors) = parse_lenient(source);
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(matches!(
        module.items[..],
        [Item::Clause(_), Item::Error(_), Item::Error(_)]
    ));
    let Item::Error(span) = module.items[1] else {
        unreachable!("matched above")
    };
    assert_eq!(span.text(source), "g(x) -> @");
    assert!(parse(source).is_err());
    // A failed method line is an error inside the type, which is kept.
    let source = "Box : [Box(Nat)].(\n  get(Box(n)) -> @\n  put(Box(n)) -> n\n)\n";
    let (module, errors) = parse_lenient(source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let [Item::Data(data)] = &module.items[..] else {
        panic!("the type is kept: {:?}", module.items);
    };
    assert!(matches!(
        module.tree[data.methods],
        [MethodItem::Error(_), MethodItem::Clause(_)]
    ));
}

#[test]
fn lenient_parse_recovers_after_an_unclosed_delimiter() {
    let source = "f(x) -> x\ng(x) -> (x\nh(x) -> x\n";
    let (module, errors) = parse_lenient(source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let [Item::Clause(_), Item::Error(span), Item::Clause(_)] = module.items[..] else {
        panic!(
            "expected both valid clauses and one error: {:?}",
            module.items
        );
    };
    assert_eq!(span.text(source), "g(x) -> (x");
    assert!(parse(source).is_err());
}

#[test]
fn lenient_parse_skips_a_balanced_multiline_error_as_one_item() {
    let source = "g(x) -> (@\n  x\n)\nh(x) -> x\n";
    let (module, errors) = parse_lenient(source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let [Item::Error(span), Item::Clause(_)] = module.items[..] else {
        panic!("expected one error and a valid clause: {:?}", module.items);
    };
    assert_eq!(span.text(source), "g(x) -> (@\n  x\n)");

    let source = "g(x) -> (@\n  x\n)";
    let (module, errors) = parse_lenient(source);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let [Item::Error(span)] = module.items[..] else {
        panic!("expected one error: {:?}", module.items);
    };
    assert_eq!(span.text(source), source);
}

/// A program that nests by repeating `open` before `core` and `close` after.
struct Nesting {
    head: &'static str,
    open: &'static str,
    core: &'static str,
    close: &'static str,
}

impl Nesting {
    fn source(&self, levels: usize) -> String {
        let [open, close] = [self.open, self.close].map(|part| part.repeat(levels));
        format!("{}{open}{}{close}\n", self.head, self.core)
    }
}

fn nestings() -> impl Iterator<Item = Nesting> {
    let values = [
        ("(", "x", ")"),
        ("[", "x", "]"),
        ("{a: ", "x", "}"),
        ("g(", "x", ")"),
        ("g(|x| ", "x", ")"),
        ("xs.map(.g(", "x", "))"),
        ("g.{a: 1, b: ", "x", "}"),
        ("(y = ", "x", " y)"),
        ("(if x return x ", "x", ")"),
        ("x is (_ then ", "x", ")"),
        ("if x then x ", "else x", ""),
        ("x + (", "x", ")"),
        ("!", "x", ""),
        ("--", "x", ""),
        ("", "x", " + x"),
        ("", "x", " & x"),
        ("", "x", ".g(x)"),
        ("", "x", ".g"),
        ("", "x", "?"),
    ];
    let types = [
        ("List(", "Nat", ")"),
        ("(Nat, ", "Nat", ")"),
        ("[A(", "Nat", ")]"),
        ("{a: ", "Nat", "}"),
        ("((", "Nat", ") -> Nat)"),
    ];
    let with_head = |head| {
        move |(open, core, close)| Nesting {
            head,
            open,
            core,
            close,
        }
    };
    let values = values.into_iter().map(with_head("f(x) -> "));
    values.chain(types.into_iter().map(with_head("T = ")))
}

#[test]
fn rejects_what_nests_too_deeply() {
    let deepest = usize::try_from(DEEPEST).expect("u32 fits usize");
    for nesting in nestings() {
        // No nesting here adds more than four levels at a time.
        let source = nesting.source(deepest / 4 - 1);
        assert!(parse(&source).is_ok(), "{}", nesting.source(1));
        for levels in [deepest, 200 * deepest] {
            let errors = parse(&nesting.source(levels)).unwrap_err();
            let late = errors[0].late;
            assert_eq!(late, Some(LateCheck::Depth), "{}", nesting.source(1));
        }
    }
}

/// Each lambda is inside the one before. Checking a lambda twice would double
/// the work at every level, and this test would not finish.
#[test]
fn checks_nested_alternatives_once() {
    let nesting = Nesting {
        head: "f(x) -> ",
        open: "g(|A(n)| B(",
        core: "_",
        close: ") | n)",
    };
    let errors = parse(&nesting.source(60)).unwrap_err();
    assert_eq!(errors[0].late, Some(LateCheck::UngroupedAlternative));
}

/// A long chain inside another counts in full, though neither is too deep.
#[test]
fn counts_the_operand_before_a_chain() {
    let chain = ".g()".repeat(600);
    let source = format!("f(x) -> (x{chain}){chain}\n");
    assert_eq!(parse(&source).unwrap_err()[0].late, Some(LateCheck::Depth));
    // One beside another does not.
    let source = format!("f(x) -> g(x{chain}, x{chain})\n");
    assert!(parse(&source).is_ok());
}

#[test]
fn finds_comments_between_tokens() {
    let source =
        "# leading\nf(x) -> x # after\n# inner \"not a string\"\ng = \"# not a comment\"\n";
    let tokens = lex::lex(source).expect("a small source");
    let comments: Vec<&str> = lex::comments(source, &tokens)
        .map(|span| span.text(source))
        .collect();
    assert_eq!(
        comments,
        ["# leading", "# after", "# inner \"not a string\""]
    );
}

#[test]
fn visit_walks_names_in_source_order() {
    struct Names<'s>(&'s str, Vec<&'s str>);
    impl Visit for Names<'_> {
        fn expr(&mut self, tree: &super::ast::Tree, expr: ExprId) {
            if let ExprKind::Name(name) = tree[expr].kind {
                self.1.push(name.text(self.0));
            }
            visit::walk_expr(self, tree, expr);
        }
        fn pattern(&mut self, tree: &super::ast::Tree, pattern: super::ast::PatternId) {
            if let Pattern::Bind(name) = tree[pattern] {
                self.1.push(name.text(self.0));
            }
            visit::walk_pattern(self, tree, pattern);
        }
    }
    let source = "f(a, Some(b)) -> (\n  c = g(a, |d| d + b)\n  c\n)\n";
    let module = parse(source).unwrap_or_else(|errors| panic!("{errors:?}"));
    let mut names = Names(source, Vec::new());
    visit::walk_module(&mut names, &module);
    assert_eq!(names.1, ["a", "b", "c", "g", "a", "d", "d", "b", "c"]);
}

#[test]
fn batches_keep_definitions_together_and_check_every_body() {
    let source = "f : Nat -> Nat\nf(0) -> 0\nf(n) -> n\ng(x) -> x\n".repeat(300);
    let mut batches = 0;
    let mut count = 0;
    super::parse_batches(&source, &lex::lex(&source).unwrap(), |module| {
        batches += 1;
        let mut items = module.items.iter();
        while let Some(item) = items.next() {
            if let Item::Signature(_) = item {
                assert!(matches!(items.next(), Some(Item::Clause(_))));
                assert!(matches!(items.next(), Some(Item::Clause(_))));
            }
        }
        count += module.items.len();
    })
    .unwrap();
    assert!(batches > 1);
    assert_eq!(count, 1200);
    for bad in ["bad(x) -> _", "bad(x) -> (f(x) x)", "bad(x) -> ("] {
        for text in [format!("{bad}\n{source}"), format!("{source}{bad}")] {
            let errors =
                super::parse_batches(&text, &lex::lex(&text).unwrap(), |_| {}).unwrap_err();
            let expected = parse(&text).unwrap_err();
            assert_eq!(errors[0].span, expected[0].span);
            assert_eq!(errors[0].message.text, expected[0].message.text);
        }
    }
}

#[test]
fn batches_skip_only_checked_definitions_and_recover_in_the_whole_file() {
    let source = "f(x) -> x\ng(x) -> x\nh(x) -> x\n";
    let tokens = lex::lex(source).unwrap();
    let mut names = Vec::new();
    super::parse_remaining(source, &tokens, [0..6, 12..18].into_iter(), |module| {
        for item in &module.items {
            let Item::Clause(clause) = item else { panic!() };
            names.push(clause.name.text(source));
        }
    })
    .unwrap();
    assert_eq!(names, ["g"]);
    for (bad, comment) in [("(x + )", ""), ("_", ""), ("x", "# \u{202e}")] {
        let text = format!("f(x) -> x {comment}\ng(x) -> {bad}\nh(x) -> x\n");
        let tokens = lex::lex(&text).unwrap();
        let end = tokens.len() - 1;
        let checked = [0..6, end - 6..end].into_iter();
        let errors = super::parse_remaining(&text, &tokens, checked, |_| {}).unwrap_err();
        let expected = parse(&text).unwrap_err();
        assert_eq!(errors[0].span, expected[0].span);
        assert_eq!(errors[0].message.text, expected[0].message.text);
    }
}
