//! The tree is what is written.

use super::ast::{ExprId, ExprKind, Item, MethodItem, Module, Pattern, Statement};
use super::lex;
use super::visit::{self, Visit};
use super::{parse, parse_lenient};

/// The one clause of `source` and its module.
fn clause_body(source: &str) -> (Module, ExprId) {
    let module = parse(source).unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
    let Some(Item::Clause(clause)) = module.items.first() else {
        panic!("{source}: one clause");
    };
    let body = clause.body;
    (module, body)
}

#[test]
fn a_block_keeps_its_lines_as_written_leaving_lines_among_them() {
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
    // The block is written from its `(` to its `)`.
    assert_eq!(tree[body].span.text(source), &source[8..source.len() - 1]);
}

#[test]
fn parentheses_and_sections_are_nodes_of_their_own() {
    let source = "f(xs) -> ((xs.map(.trim().len())))\n";
    let (module, body) = clause_body(source);
    let tree = &module.tree;
    assert!(matches!(tree[body].kind, ExprKind::Paren(_)));
    assert_eq!(tree[body].span.text(source), "((xs.map(.trim().len())))");
    let ExprKind::Method { arguments, .. } = tree[tree.bare(body)].kind else {
        panic!("a method call");
    };
    let section = tree.get(arguments, 0);
    assert!(matches!(tree[section].kind, ExprKind::Section(_)));
    assert_eq!(tree[section].span.text(source), ".trim().len()");
    let (module, _) = clause_body("f((x)) -> x\n");
    let Some(Item::Clause(clause)) = module.items.first() else {
        panic!("a clause");
    };
    let parameter = module.tree.get(clause.patterns, 0);
    assert!(matches!(module.tree[parameter], Pattern::Paren { .. }));
}

#[test]
fn a_type_s_examples_stay_in_its_method_block() {
    let source = "Box : [Box(Nat)].(\n  get : Box -> Nat\n  get(Box(n)) -> n\n  expect Box(1).get() == 1\n)\n";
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
            MethodItem::Expect(_)
        ]
    ));
}

#[test]
fn a_lenient_parse_answers_the_lines_that_read_and_an_error_item_for_each_that_does_not() {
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
    // A method line too: the type is kept, and the line is an error there.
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
fn comments_are_found_between_the_tokens() {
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
fn a_visit_walks_what_the_items_hold_in_the_order_written() {
    /// Every name in an expression, and every name a pattern binds.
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
