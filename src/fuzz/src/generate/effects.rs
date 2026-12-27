//! Effects wherever an expression may have one, each printing its number and
//! what it was passed, so that one run early, twice or never is seen.

use crate::program::{
    Arm, Binding, Clause, Expr, Helper, Kind, Line, Pattern, Program, SIZE, Statement, Ty,
};
use crate::rng::Rng;

/// The effect every other is made of.
const SAY: &str = "say!";

pub(super) fn generate(rng: &mut Rng) -> Program {
    let mut generator = Generator {
        rng,
        names: 0,
        effects: 0,
        helpers: vec![say()],
    };
    for _ in 0..=generator.rng.below(3) {
        let helper = generator.helper();
        generator.helpers.push(helper);
    }
    let main = generator.expr(&Scope::of(&[SIZE]), 4);
    Program {
        types: Vec::new(),
        helpers: generator.helpers,
        main: vec![Statement::Print(main)],
    }
}

/// What an expression may name, and whether it may use `?`.
#[derive(Clone)]
struct Scope {
    numbers: Vec<String>,
    propagates: bool,
}

impl Scope {
    fn of(numbers: &[&str]) -> Self {
        Self {
            numbers: numbers.iter().map(|&name| name.to_owned()).collect(),
            propagates: false,
        }
    }

    fn with(&self, name: &str) -> Self {
        let mut scope = self.clone();
        scope.numbers.push(name.to_owned());
        scope
    }

    /// Within a lambda, which returns to its caller.
    fn in_lambda(&self, name: &str) -> Self {
        Self {
            propagates: false,
            ..self.with(name)
        }
    }
}

/// A helper being generated.
struct Effect {
    name: String,
    result: Ty,
    fails: bool,
}

impl Effect {
    fn scope(&self, numbers: &[&str]) -> Scope {
        Scope {
            propagates: self.fails,
            ..Scope::of(numbers)
        }
    }

    /// A call of itself with a smaller count.
    fn again(&self, count: &'static str, passed: &str) -> Expr {
        let count = Expr::apply(Ty::Nat, count, vec![number_named("a")]);
        let call = Kind::Call(self.name.clone(), vec![count, number_named(passed)]);
        Expr::new(self.result.clone(), call)
    }

    fn returned(&self, value: Expr) -> Expr {
        if self.fails {
            constructed(&self.result, "Ok", vec![value])
        } else {
            value
        }
    }
}

struct Generator<'a> {
    rng: &'a mut Rng,
    names: usize,
    effects: u128,
    helpers: Vec<Helper>,
}

impl Generator<'_> {
    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    /// An effect that counts down its first parameter, and may fail.
    fn helper(&mut self) -> Helper {
        let fails = self.rng.chance(50);
        let effect = Effect {
            name: format!("effect{}!", self.helpers.len()),
            result: if fails { Ty::result(Ty::Nat) } else { Ty::Nat },
            fails,
        };
        let base = self.expr(&effect.scope(&["b"]), 2);
        let body = self.step(&effect);
        let clause = |count, body| Clause {
            patterns: vec![count, named("b")],
            guard: None,
            body,
        };
        Helper {
            clauses: vec![
                clause(Pattern::Number(0), effect.returned(base)),
                clause(named("a"), body),
            ],
            name: effect.name,
            parameters: vec![Ty::Nat, Ty::Nat],
            result: effect.result,
        }
    }

    /// What `effect` does above zero: it calls itself last, before more
    /// effects, or twice with the first result discarded.
    fn step(&mut self, effect: &Effect) -> Expr {
        let mut bindings = vec![bound("x", self.expr(&effect.scope(&["a", "b"]), 2))];
        let mut last = match self.rng.below(3) {
            0 => effect.again("{0} - 1", "x"),
            1 => {
                let first = effect.again("{0} - 1", "x");
                let first = if effect.fails {
                    propagated(first)
                } else {
                    first
                };
                bindings.push(bound("r", first));
                let after = self.expr(&effect.scope(&["a", "b", "x", "r"]), 2);
                effect.returned(after)
            }
            _ => {
                bindings.push(discarded(effect.again("{0} - 1", "x")));
                effect.again("{0} - 2", "b")
            }
        };
        if effect.fails {
            let failure = constructed(&Ty::Fault, "Bad", vec![]);
            let failure = constructed(&effect.result, "Error", vec![failure]);
            let test = self.condition(number_named("x"));
            let arms = Kind::If(Box::new(test), Box::new(failure), Box::new(last));
            last = Expr::new(effect.result.clone(), arms);
        }
        Expr::new(
            effect.result.clone(),
            Kind::Block(
                bindings.into_iter().map(Line::Bind).collect(),
                Box::new(last),
            ),
        )
    }

    /// An effect that prints `value` and returns the number after it.
    fn said(&mut self, value: Expr) -> Expr {
        self.effects += 1;
        let number = Expr::number(Ty::Nat, self.effects);
        Expr::new(Ty::Nat, Kind::Call(SAY.to_owned(), vec![number, value]))
    }

    fn condition(&mut self, value: Expr) -> Expr {
        let template = *self
            .rng
            .pick(&["{0} > {1}", "{0} == {1}", "{0} % 3 == {1}"]);
        let limit = number(self.rng.below(3));
        Expr::apply(Ty::Bool, template, vec![value, limit])
    }

    fn leaf(&mut self, scope: &Scope) -> Expr {
        let value = if self.rng.chance(75) {
            let name = self.rng.pick(&scope.numbers).clone();
            number_named(&name)
        } else {
            number(self.rng.below(6))
        };
        if self.rng.chance(50) {
            self.said(value)
        } else {
            value
        }
    }

    fn expr(&mut self, scope: &Scope, depth: usize) -> Expr {
        if depth == 0 {
            return self.leaf(scope);
        }
        let inner = depth - 1;
        match self.rng.weighted(&[3, 3, 2, 2, 3, 2, 4, 5]) {
            0 => {
                let value = self.expr(scope, inner);
                self.said(value)
            }
            1 => {
                let parts = vec![self.expr(scope, inner), self.expr(scope, inner)];
                let template =
                    *self
                        .rng
                        .pick(&["(({0} * 10 + {1}) % 997)", "({0} - {1})", "{0}.max({1})"]);
                Expr::apply(Ty::Nat, template, parts)
            }
            2 => self.branches(scope, inner),
            3 => self.guarded(scope, inner),
            4 => self.grouped(scope, inner),
            5 => self.repeated(scope, inner),
            6 if self.helpers.len() > 1 => self.called(scope, inner),
            _ => self.block(scope, inner),
        }
    }

    fn branches(&mut self, scope: &Scope, depth: usize) -> Expr {
        let value = self.expr(scope, depth);
        let mut test = self.condition(value);
        if self.rng.chance(40) {
            let value = self.expr(scope, depth);
            let template = *self.rng.pick(&["({0}).and({1})", "({0}).or({1})"]);
            test = Expr::apply(Ty::Bool, template, vec![test, self.condition(value)]);
        }
        let [yes, no] = [self.expr(scope, depth), self.expr(scope, depth)].map(Box::new);
        Expr::new(Ty::Nat, Kind::If(Box::new(test), yes, no))
    }

    /// A field or an element of a record or a list, whose others are dropped.
    fn grouped(&mut self, scope: &Scope, depth: usize) -> Expr {
        if self.rng.chance(60) {
            let parts = vec![self.expr(scope, depth), self.expr(scope, depth)];
            let record = Expr::new(Ty::Record(vec![Ty::Nat, Ty::Nat]), Kind::Record(parts));
            let template = *self.rng.pick(&["{0}.a", "{0}.b"]);
            return Expr::apply(Ty::Nat, template, vec![record]);
        }
        let elements = (0..=self.rng.below(3))
            .map(|_| self.expr(scope, depth))
            .collect();
        let list = Expr::new(Ty::list(Ty::Nat), Kind::List(elements));
        let template = *self.rng.pick(&[
            "({0}.map(Succ).sum() % 997)",
            "{0}.reverse().first().ok_or(0)",
        ]);
        Expr::apply(Ty::Nat, template, vec![list])
    }

    fn block(&mut self, scope: &Scope, depth: usize) -> Expr {
        let mut scope = scope.clone();
        let mut bindings = Vec::new();
        for _ in 0..=self.rng.below(3) {
            let value = self.expr(&scope, depth);
            if self.rng.chance(25) {
                bindings.push(discarded(value));
            } else {
                let name = self.name();
                bindings.push(bound(&name, value));
                scope = scope.with(&name);
            }
        }
        let result = self.expr(&scope, depth);
        Expr::new(
            Ty::Nat,
            Kind::Block(
                bindings.into_iter().map(Line::Bind).collect(),
                Box::new(result),
            ),
        )
    }

    /// A match of an effect's result, by a numeral, a guard and the rest.
    fn guarded(&mut self, scope: &Scope, depth: usize) -> Expr {
        let value = self.expr(scope, depth);
        let name = self.name();
        let within = scope.with(&name);
        let guard = self.condition(number_named(&name));
        let arms = vec![
            Arm {
                pattern: Pattern::Number(0),
                guard: None,
                body: self.expr(scope, depth),
            },
            Arm {
                pattern: named(&name),
                guard: Some(guard),
                body: self.expr(&within, depth),
            },
            Arm {
                pattern: named(&name),
                guard: None,
                body: self.expr(&within, depth),
            },
        ];
        Expr::new(Ty::Nat, Kind::Match(Box::new(value), arms))
    }

    fn called(&mut self, scope: &Scope, depth: usize) -> Expr {
        let at = 1 + self.rng.below(self.helpers.len() - 1);
        let (name, result) = (
            self.helpers[at].name.clone(),
            self.helpers[at].result.clone(),
        );
        let count = self.expr(scope, depth);
        let count = Expr::apply(Ty::Nat, "({0} % 4)", vec![count]);
        let passed = self.expr(scope, depth);
        let call = Expr::new(result.clone(), Kind::Call(name, vec![count, passed]));
        if result == Ty::Nat {
            return call;
        }
        match self.rng.below(3) {
            0 if scope.propagates => propagated(call),
            0 | 1 => {
                let other = self.expr(scope, depth);
                Expr::apply(Ty::Nat, "{0}.ok_or({1})", vec![call, other])
            }
            _ => {
                let name = self.name();
                let found = Arm {
                    pattern: Pattern::Construct("Ok".to_owned(), vec![named(&name)]),
                    guard: None,
                    body: self.expr(&scope.with(&name), depth),
                };
                let failed = Arm {
                    pattern: Pattern::Construct("Error".to_owned(), vec![Pattern::Wildcard]),
                    guard: None,
                    body: self.expr(scope, depth),
                };
                Expr::new(Ty::Nat, Kind::Match(Box::new(call), vec![found, failed]))
            }
        }
    }

    /// An effectful callback run on each number below a small one.
    fn repeated(&mut self, scope: &Scope, depth: usize) -> Expr {
        let count = self.expr(scope, depth);
        let name = self.name();
        let body = self.expr(&scope.in_lambda(&name), depth);
        let (template, body) = if self.rng.chance(50) {
            ("(\n    List.range({0} % 4).each!({1})\n    5\n  )", body)
        } else {
            let test = self.condition(body);
            let failing = "(if {0} then Error(Bad) else Ok({}))";
            (
                "(if List.range({0} % 4).try_each!({1}) is Ok(_) then 1 else 0)",
                Expr::apply(Ty::Nat, failing, vec![test]),
            )
        };
        let step = Expr::new(Ty::Nat, Kind::Lambda(vec![named(&name)], Box::new(body)));
        Expr::apply(Ty::Nat, template, vec![count, step])
    }
}

/// Prints the number of the effect and what it was passed.
fn say() -> Helper {
    let printed = "(\n    host.print!(\"${effect}:${value} \")\n    (value + 1) % 997\n  )";
    Helper {
        name: SAY.to_owned(),
        parameters: vec![Ty::Nat, Ty::Nat],
        result: Ty::Nat,
        clauses: vec![Clause {
            patterns: vec![named("effect"), named("value")],
            guard: None,
            body: Expr::apply(Ty::Nat, printed, vec![]),
        }],
    }
}

const fn discarded(value: Expr) -> Binding {
    Binding {
        pattern: Pattern::Wildcard,
        value,
    }
}

fn constructed(ty: &Ty, name: &str, fields: Vec<Expr>) -> Expr {
    Expr::new(ty.clone(), Kind::Construct(name.to_owned(), fields))
}

fn propagated(result: Expr) -> Expr {
    Expr::apply(Ty::Nat, "{0}?", vec![result])
}

fn number(value: usize) -> Expr {
    let value = u128::try_from(value).expect("a small number");
    Expr::number(Ty::Nat, value)
}

fn number_named(name: &str) -> Expr {
    Expr::var(name, Ty::Nat)
}

fn named(name: &str) -> Pattern {
    Pattern::Bind(name.to_owned())
}

fn bound(name: &str, value: Expr) -> Binding {
    Binding {
        pattern: named(name),
        value,
    }
}
