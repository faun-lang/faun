//! Generates programs that append trees to an accumulator and then sum the
//! weights of all the trees.
//!
//! In some of them, one tree is still used after the list it was in. In others,
//! the trees are rebuilt from the old ones, or building the list stops with an
//! `Error`.

use crate::program::{
    Binding, Clause, Declared, Expr, Helper, Kind, Pattern, Program, SIZE, Statement, Ty,
};
use crate::rng::Rng;

pub(super) fn generate(rng: &mut Rng) -> Program {
    let tree = Ty::Named(0);
    let list = Ty::list(tree.clone());
    let shape = Shape { tree, list };
    let payload = if rng.chance(50) { Ty::Str } else { Ty::Nat };
    let case = match rng.below(5) {
        0 | 1 => Case::Fold,
        2 => Case::ReturnMember,
        3 => Case::StoreMember,
        _ => Case::Error,
    };
    let case = if rng.chance(24) {
        match rng.below(3) {
            0 => Case::Grow,
            1 => Case::Next,
            _ => Case::Shared,
        }
    } else {
        case
    };
    let mut helpers = vec![
        shape.node(&payload, case),
        shape.build(),
        shape.read(&payload),
    ];
    if matches!(case, Case::ReturnMember | Case::StoreMember) {
        helpers.push(shape.member());
    }
    if matches!(case, Case::Next | Case::Shared) {
        helpers.push(shape.renew(&payload, case));
    }
    Program {
        types: vec![Declared {
            variants: vec![vec![], vec![payload, shape.list.clone()]],
        }],
        helpers,
        main: shape.main(case),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    Fold,
    ReturnMember,
    StoreMember,
    Error,
    Grow,
    Next,
    Shared,
}

struct Shape {
    tree: Ty,
    list: Ty,
}

impl Shape {
    fn empty(&self) -> Expr {
        Expr::new(self.list.clone(), Kind::List(Vec::new()))
    }

    fn leaf(&self) -> Expr {
        constructor(self.tree.clone(), "A0", Vec::new())
    }

    fn node(&self, payload: &Ty, case: Case) -> Helper {
        let k = nat("depth");
        let inner = self.tree.clone();
        let child = call(
            "node",
            &inner,
            vec![Expr::apply(Ty::Nat, "{0} - 1", vec![k.clone()])],
        );
        let children = if case == Case::Grow {
            let width = Expr::apply(Ty::Nat, "if {0} == 4 then 11 else 1", vec![k.clone()]);
            Expr::apply(
                self.list.clone(),
                "List.range({0}).fold([], |items, _| items.append({1}))",
                vec![width, child],
            )
        } else {
            Expr::new(self.list.clone(), Kind::List(vec![child]))
        };
        let value = if *payload == Ty::Str {
            Expr::apply(Ty::Str, "{0}.inspect()", vec![k])
        } else {
            k
        };
        Helper {
            name: "node".into(),
            parameters: vec![Ty::Nat],
            result: inner.clone(),
            clauses: vec![
                Clause {
                    patterns: vec![Pattern::Number(0)],
                    guard: None,
                    body: self.leaf(),
                },
                Clause {
                    patterns: vec![name("depth")],
                    guard: None,
                    body: constructor(inner, "B0", vec![value, children]),
                },
            ],
        }
    }

    fn build(&self) -> Helper {
        let result = Ty::result(self.list.clone());
        let fuel = nat("remaining");
        let partial = Expr::var("items", self.list.clone());
        let depth = Expr::apply(Ty::Nat, "({0} % 4) + 1", vec![fuel.clone()]);
        let added = call("node", &self.tree, vec![depth]);
        let extended = Expr::apply(
            self.list.clone(),
            "{0}.append({1})",
            vec![partial.clone(), added],
        );
        let rest = Expr::apply(Ty::Nat, "{0} - 1", vec![fuel.clone()]);
        let stop = Expr::apply(Ty::Bool, "{0} == {1}", vec![fuel, nat("stop")]);
        let error = constructor(
            result.clone(),
            "Error",
            vec![constructor(Ty::Fault, "Bad", vec![])],
        );
        let again = call("forest", &result, vec![rest, extended, nat("stop")]);
        Helper {
            name: "forest".into(),
            parameters: vec![Ty::Nat, self.list.clone(), Ty::Nat],
            result: result.clone(),
            clauses: vec![
                Clause {
                    patterns: vec![Pattern::Number(0), name("items"), Pattern::Wildcard],
                    guard: None,
                    body: constructor(result.clone(), "Ok", vec![partial]),
                },
                Clause {
                    patterns: vec![name("remaining"), name("items"), name("stop")],
                    guard: None,
                    body: Expr::new(
                        result,
                        Kind::If(Box::new(stop), Box::new(error), Box::new(again)),
                    ),
                },
            ],
        }
    }

    fn read(&self, payload: &Ty) -> Helper {
        let value = Expr::var("payload", payload.clone());
        let weight = if *payload == Ty::Str {
            Expr::apply(Ty::Nat, "{0}.size()", vec![value])
        } else {
            value
        };
        let sum = Self::sum(Expr::var("children", self.list.clone()));
        Helper {
            name: "weight".into(),
            parameters: vec![self.tree.clone()],
            result: Ty::Nat,
            clauses: vec![
                Clause {
                    patterns: vec![Pattern::Construct("A0".into(), vec![])],
                    guard: None,
                    body: Expr::number(Ty::Nat, 0),
                },
                Clause {
                    patterns: vec![Pattern::Construct(
                        "B0".into(),
                        vec![name("payload"), name("children")],
                    )],
                    guard: None,
                    body: Expr::apply(Ty::Nat, "{0} + {1}", vec![weight, sum]),
                },
            ],
        }
    }

    fn sum(items: Expr) -> Expr {
        Expr::apply(Ty::Nat, "{0}.map(weight).sum()", vec![items])
    }

    fn member(&self) -> Helper {
        let items = Expr::var("items", self.list.clone());
        Helper {
            name: "member".into(),
            parameters: vec![self.list.clone()],
            result: self.tree.clone(),
            clauses: vec![Clause {
                patterns: vec![name("items")],
                guard: None,
                body: Expr::apply(
                    self.tree.clone(),
                    "{0}.first().ok_or({1})",
                    vec![items, self.leaf()],
                ),
            }],
        }
    }

    fn renew(&self, payload: &Ty, case: Case) -> Helper {
        let children = Expr::var("children", self.list.clone());
        let value = Expr::var("payload", payload.clone());
        let next = if case == Case::Shared {
            children
        } else {
            Expr::apply(self.list.clone(), "{0}.map(renew)", vec![children])
        };
        Helper {
            name: "renew".into(),
            parameters: vec![self.tree.clone()],
            result: self.tree.clone(),
            clauses: vec![
                Clause {
                    patterns: vec![Pattern::Construct("A0".into(), vec![])],
                    guard: None,
                    body: self.leaf(),
                },
                Clause {
                    patterns: vec![Pattern::Construct(
                        "B0".into(),
                        vec![name("payload"), name("children")],
                    )],
                    guard: None,
                    body: constructor(self.tree.clone(), "B0", vec![value, next]),
                },
            ],
        }
    }

    fn start(&self, from: Expr, stops: bool) -> Expr {
        let fuel = Expr::apply(Ty::Nat, "{0} + 2", vec![nat(SIZE)]);
        let stop = Expr::number(Ty::Nat, u128::from(stops));
        call(
            "forest",
            &Ty::result(self.list.clone()),
            vec![fuel, from, stop],
        )
    }

    fn main(&self, case: Case) -> Vec<Statement> {
        let items = Expr::apply(
            self.list.clone(),
            "{0}.ok_or({1})",
            vec![self.start(self.empty(), false), self.empty()],
        );
        let items_name = Expr::var("items", self.list.clone());
        let mut main = vec![bind("items", items)];
        match case {
            Case::Error => {
                let stopped = self.start(items_name.clone(), true);
                let abort = Expr::apply(
                    Ty::Nat,
                    "(if {0}.is_error() then {1} else 0)",
                    vec![stopped, Self::sum(items_name)],
                );
                main.push(Statement::Exit(abort));
            }
            Case::ReturnMember | Case::StoreMember => {
                main.extend(self.keep_after_read(case, items_name));
            }
            Case::Fold | Case::Grow => main.push(Statement::Print(Self::sum(items_name))),
            Case::Next | Case::Shared => {
                let generation = Expr::apply(
                    self.list.clone(),
                    "{0}.map(renew)",
                    vec![items_name.clone()],
                );
                main.push(bind("next", generation));
                if case == Case::Shared {
                    main.push(Statement::Print(Self::sum(items_name)));
                }
                main.push(Statement::Print(Self::sum(Expr::var(
                    "next",
                    self.list.clone(),
                ))));
            }
        }
        main
    }

    fn keep_after_read(&self, case: Case, items: Expr) -> Vec<Statement> {
        let member = call("member", &self.tree, vec![items.clone()]);
        let keep = if case == Case::StoreMember {
            Expr::new(self.list.clone(), Kind::List(vec![member]))
        } else {
            member
        };
        let kept = Expr::var("saved", keep.ty.clone());
        let print = if case == Case::StoreMember {
            Self::sum(kept)
        } else {
            call("weight", &Ty::Nat, vec![kept])
        };
        vec![
            bind("saved", keep),
            Statement::Print(Self::sum(items)),
            Statement::Print(print),
        ]
    }
}

fn nat(value: &str) -> Expr {
    Expr::var(value, Ty::Nat)
}

fn name(value: &str) -> Pattern {
    Pattern::Bind(value.into())
}

fn bind(value: &str, expr: Expr) -> Statement {
    Statement::Bind(Binding {
        pattern: name(value),
        value: expr,
    })
}

fn call(name: &str, ty: &Ty, operands: Vec<Expr>) -> Expr {
    Expr::new(ty.clone(), Kind::Call(name.into(), operands))
}

fn constructor(ty: Ty, name: &str, fields: Vec<Expr>) -> Expr {
    Expr::new(ty, Kind::Construct(name.into(), fields))
}
