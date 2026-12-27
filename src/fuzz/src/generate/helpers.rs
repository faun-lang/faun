//! Generates the helpers that a program defines before its `main!`.
//!
//! Some are plain functions. Others recurse on a list, a tree or a count that
//! gets smaller at each call, so they end. There are also pairs that walk a
//! list together, where each tail-calls the other with the rest of the list.

use super::patterns::Taken;
use super::{Generator, Parameter, Profile, Scope, Signature};
use crate::program::{Binding, Clause, Expr, Helper, Kind, Line, Pattern, Ty, constructor_name};

/// The parameters of a recursive helper, without the value it recurses on and
/// the value it carries.
struct Rest {
    names: Vec<String>,
    tys: Vec<Ty>,
}

impl Rest {
    fn patterns(&self) -> impl Iterator<Item = Pattern> + '_ {
        self.names.iter().cloned().map(Pattern::Bind)
    }

    fn operands(&self) -> impl Iterator<Item = Expr> + '_ {
        self.names
            .iter()
            .zip(&self.tys)
            .map(|(name, ty)| Expr::var(name, ty.clone()))
    }

    fn scope(&self) -> Scope {
        let scope = Scope::default().inside_loop();
        self.names
            .iter()
            .zip(&self.tys)
            .fold(scope, |scope, (name, ty)| scope.with_typed(name, ty))
    }
}

impl Generator {
    pub(super) fn helpers(&mut self) -> Vec<Helper> {
        let count = match self.profile {
            Profile::Printed => 2 + self.rng.below(7),
            Profile::Status => 1 + self.rng.below(3),
        };
        (0..count)
            .flat_map(|index| {
                let name = format!("h{index}");
                self.deepest = 0;
                let mut turning = Vec::new();
                let (helper, parameters) = match self.rng.below(14) {
                    0 | 1 => self.plain(name),
                    2 | 3 => self.choosing(name),
                    4 if self.rng.chance(50) => {
                        let (first, second, parameters) = self.walks_by_turns(name);
                        turning.push(second);
                        (first, parameters)
                    }
                    4 => self.walk_carrying(name),
                    5 => self.walk_returning(name),
                    6 | 7 => self.descent(name),
                    8 => self.count_carrying(name),
                    10 | 11 => {
                        let (first, others, parameters) = self.states(&name);
                        turning = others;
                        (first, parameters)
                    }
                    12 => self.generic(name),
                    13 => self.walk_by_bytes(name),
                    _ => self.count_returning(name),
                };
                self.signatures.push(Signature {
                    name: helper.name.clone(),
                    parameters,
                    result: helper.result.clone(),
                    loops: self.deepest,
                    is_open: helper.parameters.iter().any(Ty::is_open),
                });
                std::iter::once(helper).chain(turning)
            })
            .collect()
    }

    fn rest(&mut self) -> Rest {
        let tys: Vec<Ty> = (0..self.rng.below(3))
            .map(|_| self.types().any(1))
            .collect();
        let names = tys.iter().map(|_| self.name("e")).collect();
        Rest { names, tys }
    }

    fn plain(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let parameters: Vec<Ty> = (0..=self.rng.below(3))
            .map(|_| self.types().any(2))
            .collect();
        let result = self.outcome();
        let names: Vec<String> = parameters.iter().map(|_| self.name("p")).collect();
        let scope = names
            .iter()
            .zip(&parameters)
            .fold(Scope::returning(&result), |scope, (name, ty)| {
                scope.with_typed(name, ty)
            });
        let depth = 3 + self.rng.below(2);
        let body = self.body(&result, &scope, depth);
        let clause = Clause {
            patterns: names.into_iter().map(Pattern::Bind).collect(),
            guard: None,
            body,
        };
        let values = parameters.iter().cloned().map(Parameter::Value).collect();
        (helper(name, parameters, result, vec![clause]), values)
    }

    pub(super) fn body(&mut self, result: &Ty, scope: &Scope, depth: usize) -> Expr {
        if *result == Ty::Nat && self.rng.chance(60) {
            let body = self.worked(result, &scope.operand(), depth);
            self.bounded(body)
        } else {
            self.worked(result, scope, depth)
        }
    }

    /// A clause for each of a few shapes of its parameters.
    fn choosing(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let parameters: Vec<Ty> = (0..=self.rng.below(3))
            .map(|_| self.types().any(2))
            .collect();
        let result = self.outcome();
        let taken = Taken {
            tys: parameters.clone(),
            typed: true,
        };
        let clauses = self
            .rows(&taken, &Scope::default())
            .into_iter()
            .map(|row| {
                let scope = self.binding(&row.patterns, &taken, &Scope::returning(&result));
                let guard = row
                    .is_guarded
                    .then(|| self.expr(&Ty::Bool, &scope.guard(), 2));
                let body = self.body(&result, &scope, 3);
                Clause {
                    patterns: row.patterns,
                    guard,
                    body,
                }
            })
            .collect();
        finished(name, parameters, result, clauses)
    }

    /// Walks a list with a carried value, which it returns at the end.
    fn walk_carrying(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let (element, result, rest) = (self.types().element(), self.types().any(2), self.rest());
        let (first, tail, carried) = (self.name("e"), self.name("t"), self.name("a"));
        let list = Ty::list(element.clone());
        let scope = rest.scope().with(&first, &element);
        let front = Pattern::front(Pattern::Bind(first), Pattern::Bind(tail.clone()));
        let body = self.leaving(&result, &scope, |generator, scope| {
            let next = generator.step(&result, &carried, scope, 3);
            let again = std::iter::once(Expr::var(&tail, list.clone()))
                .chain([next])
                .chain(rest.operands())
                .collect();
            Expr::new(result.clone(), Kind::Call(name.clone(), again))
        });
        let clauses = vec![
            self.returning_carried(Pattern::EMPTY, &result, &rest),
            Clause {
                patterns: clause_patterns(front, Some(&carried), &rest),
                guard: None,
                body,
            },
        ];
        let parameters = [list, result.clone()].into_iter().chain(rest.tys).collect();
        finished(name, parameters, result, clauses)
    }

    /// Generates two helpers that walk a list together with tail calls. The
    /// first always passes the rest of the list to the second. The second
    /// passes it to the first or to itself.
    ///
    /// The second is called from more than one place. This keeps the compiler
    /// from inlining it into the first and making the pair one loop.
    fn walks_by_turns(&mut self, name: String) -> (Helper, Helper, Vec<Parameter>) {
        let element = self.types().element();
        let result = if self.rng.chance(35) {
            Ty::Str
        } else {
            self.types().any(2)
        };
        let rest = self.rest();
        let other = format!("{name}b");
        let first = self.turn([&other, &other], &element, &result, &rest);
        let second = self.turn([&name, &other], &element, &result, &rest);
        let parameters = [Ty::list(element), result.clone()]
            .into_iter()
            .chain(rest.tys)
            .collect();
        let (first, callers) = finished(name, parameters, result, first);
        let second = helper(
            other,
            first.parameters.clone(),
            first.result.clone(),
            second,
        );
        (first, second, callers)
    }

    /// Returns the clauses of one helper of [`Self::walks_by_turns`]. For each
    /// element, it calls `next[0]` if a test succeeds and `next[1]` otherwise.
    fn turn(&mut self, next: [&str; 2], element: &Ty, result: &Ty, rest: &Rest) -> Vec<Clause> {
        let (first, tail, carried) = (self.name("e"), self.name("t"), self.name("a"));
        let list = Ty::list(element.clone());
        let scope = rest.scope().with(&first, element);
        let test = self.expr(&Ty::Bool, &scope.with(&carried, result), 2);
        let mut call = |callee: &str| {
            let step = self.step(result, &carried, &scope, 3);
            let operands = [Expr::var(&tail, list.clone()), step]
                .into_iter()
                .chain(rest.operands())
                .collect();
            Expr::new(result.clone(), Kind::Call(callee.to_owned(), operands))
        };
        let (yes, no) = (call(next[0]), call(next[1]));
        let front = Pattern::front(Pattern::Bind(first), Pattern::Bind(tail));
        vec![
            self.returning_carried(Pattern::EMPTY, result, rest),
            Clause {
                patterns: clause_patterns(front, Some(&carried), rest),
                guard: None,
                body: Expr::new(
                    result.clone(),
                    Kind::If(Box::new(test), Box::new(yes), Box::new(no)),
                ),
            },
        ]
    }

    fn returning_carried(&mut self, end: Pattern, result: &Ty, rest: &Rest) -> Clause {
        let carried = self.name("a");
        Clause {
            patterns: clause_patterns(end, Some(&carried), rest),
            guard: None,
            body: Expr::var(&carried, result.clone()),
        }
    }

    /// Walks a list. Each call computes its result from the result of the call
    /// for the rest of the list.
    fn walk_returning(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let (element, result, rest) = (self.types().element(), self.outcome(), self.rest());
        let (first, tail) = (self.name("e"), self.name("t"));
        let list = Ty::list(element.clone());
        let scope = rest.scope().with(&first, &element);
        let below = std::iter::once(Expr::var(&tail, list.clone()))
            .chain(rest.operands())
            .collect();
        let body = self.leaving(&result, &scope, |generator, scope| {
            generator.returned_from(&name, &result, vec![below], scope)
        });
        let front = Pattern::front(Pattern::Bind(first), Pattern::Bind(tail));
        let clauses = vec![
            Clause {
                patterns: clause_patterns(Pattern::EMPTY, None, &rest),
                guard: None,
                body: self.end(&result, &rest),
            },
            Clause {
                patterns: clause_patterns(front, None, &rest),
                guard: None,
                body,
            },
        ];
        let parameters = std::iter::once(list).chain(rest.tys).collect();
        finished(name, parameters, result, clauses)
    }

    /// What a helper returns: often a `Result`, which it can leave early with.
    pub(super) fn outcome(&mut self) -> Ty {
        if self.rng.chance(20) {
            Ty::result(self.types().any(1))
        } else {
            self.types().any(2)
        }
    }

    /// The result of a recursion where it ends.
    fn end(&mut self, result: &Ty, rest: &Rest) -> Expr {
        let end = self.expr(result, &rest.scope(), 2);
        if *result == Ty::Nat {
            self.bounded(end)
        } else {
            end
        }
    }

    /// A block that calls the helper `name` once for each of `calls`, binds the
    /// results and then combines them.
    fn returned_from(
        &mut self,
        name: &str,
        result: &Ty,
        calls: Vec<Vec<Expr>>,
        scope: &Scope,
    ) -> Expr {
        let results: Vec<String> = calls.iter().map(|_| self.name("r")).collect();
        // Where a call may fail, now and then only what it holds is combined.
        let held = match result {
            Ty::Result(value) if self.rng.chance(60) => Some(&**value),
            _ => None,
        };
        let lines = results
            .iter()
            .zip(calls)
            .map(|(bound, operands)| {
                let call = Expr::new(result.clone(), Kind::Call(name.to_owned(), operands));
                Line::Bind(Binding {
                    pattern: Pattern::Bind(bound.clone()),
                    value: match held {
                        Some(held) => Expr::apply(held.clone(), "{0}?", vec![call]),
                        None => call,
                    },
                })
            })
            .collect();
        let mut combined = self.combined(held.unwrap_or(result), &results, scope, 3);
        if held.is_some() {
            combined = Expr::new(
                result.clone(),
                Kind::Construct("Ok".to_owned(), vec![combined]),
            );
        }
        Expr::new(result.clone(), Kind::Block(lines, Box::new(combined)))
    }

    /// Walks a tree of a declared type. Each variant has a clause, which calls
    /// the helper on each field that has the tree's type. If the program
    /// declares no type, this returns a plain helper.
    fn descent(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        if self.types.is_empty() {
            return self.plain(name);
        }
        let declared = self.rng.below(self.types.len());
        let (result, rest) = (self.types().any(2), self.rest());
        let variants = self.types[declared].variants.clone();
        let clauses = (0..variants.len())
            .map(|variant| {
                let fields = &variants[variant];
                let names: Vec<String> = fields.iter().map(|_| self.name("f")).collect();
                let pattern = Pattern::Construct(
                    constructor_name(declared, variant),
                    names.iter().cloned().map(Pattern::Bind).collect(),
                );
                let body = self.descended(&name, declared, &result, (&names, fields), &rest);
                Clause {
                    patterns: clause_patterns(pattern, None, &rest),
                    guard: None,
                    body,
                }
            })
            .collect();
        let parameters = std::iter::once(Ty::Named(declared))
            .chain(rest.tys)
            .collect();
        finished(name, parameters, result, clauses)
    }

    fn descended(
        &mut self,
        name: &str,
        declared: usize,
        result: &Ty,
        (names, fields): (&[String], &[Ty]),
        rest: &Rest,
    ) -> Expr {
        let tree = Ty::Named(declared);
        let scope = names
            .iter()
            .zip(fields)
            .fold(rest.scope(), |scope, (name, field)| scope.with(name, field));
        let calls: Vec<Vec<Expr>> = names
            .iter()
            .zip(fields)
            .filter(|(_, field)| **field == tree)
            .map(|(field, _)| {
                std::iter::once(Expr::var(field, tree.clone()))
                    .chain(rest.operands())
                    .collect()
            })
            .collect();
        if calls.is_empty() {
            let end = self.expr(result, &scope, 2);
            return if *result == Ty::Nat {
                self.bounded(end)
            } else {
                end
            };
        }
        self.returned_from(name, result, calls, &scope)
    }

    /// Counts down with a carried value, which it returns at zero.
    fn count_carrying(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        // A caller's loop can pass the list it carries on to this helper.
        let result = if self.rng.chance(50) {
            Ty::list(self.types().element())
        } else {
            self.types().any(2)
        };
        let rest = self.rest();
        let (left, carried) = (self.name("k"), self.name("a"));
        let scope = rest.scope().with_small(&left);
        let next = self.step(&result, &carried, &scope, 3);
        let again = [Expr::var(&left, Ty::Nat), next]
            .into_iter()
            .chain(rest.operands())
            .collect();
        let clauses = vec![
            self.returning_carried(Pattern::Number(0), &result, &rest),
            Clause {
                patterns: clause_patterns(successor(left), Some(&carried), &rest),
                guard: None,
                body: Expr::new(result.clone(), Kind::Call(name.clone(), again)),
            },
        ];
        let parameters = [Ty::Nat, result.clone()]
            .into_iter()
            .chain(rest.tys)
            .collect();
        let (helper, mut callers) = finished(name, parameters, result, clauses);
        callers[0] = Parameter::Fuel;
        callers[1] = Parameter::Carried(helper.result.clone());
        (helper, callers)
    }

    /// Counts down. Each call computes its result from the result of the call
    /// below it.
    fn count_returning(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let (result, rest) = (self.outcome(), self.rest());
        let left = self.name("k");
        let scope = rest.scope().with_small(&left);
        let below = std::iter::once(Expr::var(&left, Ty::Nat))
            .chain(rest.operands())
            .collect();
        let body = self.leaving(&result, &scope, |generator, scope| {
            generator.returned_from(&name, &result, vec![below], scope)
        });
        let clauses = vec![
            Clause {
                patterns: clause_patterns(Pattern::Number(0), None, &rest),
                guard: None,
                body: self.end(&result, &rest),
            },
            Clause {
                patterns: clause_patterns(successor(left), None, &rest),
                guard: None,
                body,
            },
        ];
        let parameters = std::iter::once(Ty::Nat).chain(rest.tys).collect();
        let (helper, mut callers) = finished(name, parameters, result, clauses);
        callers[0] = Parameter::Fuel;
        (helper, callers)
    }
}

fn successor(left: String) -> Pattern {
    Pattern::Construct("Succ".to_owned(), vec![Pattern::Bind(left)])
}

fn clause_patterns(first: Pattern, carried: Option<&str>, rest: &Rest) -> Vec<Pattern> {
    std::iter::once(first)
        .chain(carried.map(|name| Pattern::Bind(name.to_owned())))
        .chain(rest.patterns())
        .collect()
}

const fn helper(name: String, parameters: Vec<Ty>, result: Ty, clauses: Vec<Clause>) -> Helper {
    Helper {
        name,
        parameters,
        result,
        clauses,
    }
}

fn finished(
    name: String,
    parameters: Vec<Ty>,
    result: Ty,
    clauses: Vec<Clause>,
) -> (Helper, Vec<Parameter>) {
    let callers = parameters.iter().cloned().map(Parameter::Value).collect();
    (helper(name, parameters, result, clauses), callers)
}
