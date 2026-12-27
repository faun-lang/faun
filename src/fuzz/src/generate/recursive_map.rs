//! Generates programs that update every node of a recursive tree. In some of
//! them the old tree is used again afterwards, or each node has the same child
//! twice.

use super::loops::block;
use crate::program::{
    Binding, Clause, Declared, Expr, Helper, Kind, Pattern, Program, SIZE, Statement, Ty, Word,
};
use crate::rng::Rng;

pub(super) fn generate(rng: &mut Rng) -> Program {
    let sharing = match rng.below(3) {
        0 => Sharing::None,
        1 => Sharing::Root,
        _ => Sharing::Child,
    };
    let mut main = vec![bind(
        "old",
        build(depth(), word(u128::from(rng.next() % 65_536))),
    )];
    main.push(bind(
        "updated",
        update(
            Expr::var("old", tree()),
            word(1 + u128::from(rng.next() % 101)),
        ),
    ));
    main.push(Statement::Print(weight(Expr::var("updated", tree()))));
    if sharing == Sharing::Root {
        main.push(Statement::Print(weight(Expr::var("old", tree()))));
    }
    Program {
        types: vec![Declared {
            variants: vec![vec![list(), Ty::Word(Word::U32), Ty::Word(Word::U32)]],
        }],
        helpers: vec![builder(sharing), update_function(), weigh()],
        main,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sharing {
    None,
    Root,
    Child,
}

fn builder(sharing: Sharing) -> Helper {
    let next = Expr::apply(Ty::Nat, "{0} - 1", vec![Expr::var("depth", Ty::Nat)]);
    let key = Expr::var("key", Ty::Word(Word::U32));
    let left = build(next.clone(), twice(key.clone()));
    let right = if sharing == Sharing::Child {
        Expr::var("left", tree())
    } else {
        build(
            next,
            Expr::apply(Ty::Word(Word::U32), "{0} + 1", vec![twice(key.clone())]),
        )
    };
    let leaf = node(
        Expr::new(list(), Kind::List(vec![])),
        key.clone(),
        key.clone(),
    );
    let branch = node(
        Expr::new(list(), Kind::List(vec![Expr::var("left", tree()), right])),
        key.clone(),
        key,
    );
    let body = block(vec![(name("left"), left)], branch);
    Helper {
        name: "build".into(),
        parameters: vec![Ty::Nat, Ty::Word(Word::U32)],
        result: tree(),
        clauses: vec![
            Clause {
                patterns: vec![Pattern::Number(0), name("key")],
                guard: None,
                body: leaf,
            },
            Clause {
                patterns: vec![name("depth"), name("key")],
                guard: None,
                body,
            },
        ],
    }
}

fn update_function() -> Helper {
    let child = update(
        Expr::var("child", tree()),
        Expr::var("delta", Ty::Word(Word::U32)),
    );
    let mapper = Expr::new(tree(), Kind::Lambda(vec![name("child")], Box::new(child)));
    let children = Expr::apply(
        list(),
        "{0}.map({1})",
        vec![Expr::var("children", list()), mapper],
    );
    let key = Expr::apply(
        Ty::Word(Word::U32),
        "{0} + {1}",
        vec![
            Expr::var("key", Ty::Word(Word::U32)),
            Expr::var("delta", Ty::Word(Word::U32)),
        ],
    );
    Helper {
        name: "update".into(),
        parameters: vec![tree(), Ty::Word(Word::U32)],
        result: tree(),
        clauses: vec![Clause {
            patterns: vec![node_pattern(), name("delta")],
            guard: None,
            body: node(children, Expr::var("fixed", Ty::Word(Word::U32)), key),
        }],
    }
}

fn weigh() -> Helper {
    let children = Expr::apply(
        Ty::Word(Word::U32),
        "{0}.map(weight).sum()",
        vec![Expr::var("children", list())],
    );
    Helper {
        name: "weight".into(),
        parameters: vec![tree()],
        result: Ty::Word(Word::U32),
        clauses: vec![Clause {
            patterns: vec![node_pattern()],
            guard: None,
            body: Expr::apply(
                Ty::Word(Word::U32),
                "{0} + {1} + {2}",
                vec![
                    Expr::var("fixed", Ty::Word(Word::U32)),
                    Expr::var("key", Ty::Word(Word::U32)),
                    children,
                ],
            ),
        }],
    }
}

fn node_pattern() -> Pattern {
    Pattern::Construct(
        "A0".into(),
        vec![name("children"), name("fixed"), name("key")],
    )
}

fn node(children: Expr, fixed: Expr, key: Expr) -> Expr {
    Expr::new(
        tree(),
        Kind::Construct("A0".into(), vec![children, fixed, key]),
    )
}

fn build(depth: Expr, key: Expr) -> Expr {
    Expr::new(tree(), Kind::Call("build".into(), vec![depth, key]))
}

fn update(old: Expr, delta: Expr) -> Expr {
    Expr::new(tree(), Kind::Call("update".into(), vec![old, delta]))
}

fn weight(node: Expr) -> Expr {
    Expr::new(Ty::Word(Word::U32), Kind::Call("weight".into(), vec![node]))
}

const fn tree() -> Ty {
    Ty::Named(0)
}

fn list() -> Ty {
    Ty::list(tree())
}

fn depth() -> Expr {
    Expr::apply(Ty::Nat, "({0} % 5) + 1", vec![Expr::var(SIZE, Ty::Nat)])
}

fn twice(value: Expr) -> Expr {
    Expr::apply(Ty::Word(Word::U32), "{0} * 2", vec![value])
}

const fn word(value: u128) -> Expr {
    Expr::number(Ty::Word(Word::U32), value)
}

fn name(value: &str) -> Pattern {
    Pattern::Bind(value.into())
}

fn bind(value: &str, expr: Expr) -> Statement {
    Statement::Bind(binding(value, expr))
}

fn binding(value: &str, expr: Expr) -> Binding {
    Binding {
        pattern: name(value),
        value: expr,
    }
}
