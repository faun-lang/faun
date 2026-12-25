//! Lift each `if`, match, block and `?` out of the expressions that contain
//! them, in evaluation order.

use super::lifted::{Arm, Binding, Body, Expr, ExprKind, Step, StepKind};
use super::{Connective, LocalId, ModuleSite, Pattern, Symbol, Symbols, Type, d};

/// Lift `?` and block bindings in evaluation order.
///
/// Fresh locals avoid capture. Branch bindings remain inside the branch,
/// including the right side of a short-circuit operator.
pub(super) fn hoisted(body: d::Body, fresh: &mut u32, symbols: &Symbols) -> Body {
    let mut lifting = Lifting {
        bindings: Vec::with_capacity(body.bindings.len()),
        fresh,
        symbols,
    };
    lifting.block(body.bindings);
    let result = lifting.lifted(body.result);
    Body {
        bindings: lifting.bindings,
        result,
    }
}

struct Lifting<'a> {
    bindings: Vec<Binding>,
    /// How many locals were made for lifted values. Their numbers count down
    /// from the end of the index space.
    fresh: &'a mut u32,
    symbols: &'a Symbols,
}

impl Lifting<'_> {
    fn block(&mut self, bindings: Vec<d::Binding>) {
        for d::Binding { pattern, value } in bindings {
            let value = Step::value(self.lifted(value));
            self.bindings.push(Binding { pattern, value });
        }
    }

    /// Lifts from `expression` into a body of its own.
    fn branch(&mut self, expression: d::Expr) -> Body {
        let outside = std::mem::take(&mut self.bindings);
        let result = self.lifted(expression);
        Body {
            bindings: std::mem::replace(&mut self.bindings, outside),
            result,
        }
    }

    /// Binds `value` to a fresh local, and returns a read of it.
    fn bound(&mut self, value: Step) -> Expr {
        let local = LocalId(u32::MAX - *self.fresh);
        *self.fresh += 1;
        let read = Expr::local(value.site, value.ty, local);
        self.bindings.push(Binding {
            pattern: Pattern::Bind(local),
            value,
        });
        read
    }

    /// Bind `part` to a fresh local, where it is not one already or a constant.
    fn settled(&mut self, part: Expr) -> Expr {
        match part.kind {
            ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => part,
            _ => self.bound(Step::value(part)),
        }
    }

    /// Lift each of `parts`, which run in the order given. Where one lifts a
    /// binding, each part before it that calls an effect is bound first, so the
    /// effect stays before what the later part does, such as returning early by
    /// `?`. Pure parts may move.
    fn in_order(&mut self, parts: impl IntoIterator<Item = d::Expr>) -> Vec<Expr> {
        let mut done: Vec<Expr> = Vec::new();
        for part in parts {
            let Body {
                mut bindings,
                result,
            } = self.branch(part);
            if !bindings.is_empty() {
                done = self.effects_settled(done);
                self.bindings.append(&mut bindings);
            }
            done.push(result);
        }
        done
    }

    fn effects_settled(&mut self, parts: Vec<Expr>) -> Vec<Expr> {
        let parts = parts.into_iter().map(|part| {
            if calls_effect(&part, self.symbols) {
                self.settled(part)
            } else {
                part
            }
        });
        parts.collect()
    }

    fn fields_in_order(&mut self, fields: Vec<(Symbol, d::Expr)>) -> Vec<(Symbol, Expr)> {
        let (names, values): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
        names.into_iter().zip(self.in_order(values)).collect()
    }

    fn lifted(&mut self, expression: d::Expr) -> Expr {
        let site = expression.site();
        let ty = expression.ty;
        let kind = match expression.kind {
            d::ExprKind::Function(_, never)
            | d::ExprKind::ConstructorFunction(_, never)
            | d::ExprKind::Invoke(.., never)
            | d::ExprKind::Lambda(.., never) => never.absurd(),
            d::ExprKind::Block(block) => {
                self.block(block.bindings);
                return self.lifted(block.result);
            }
            d::ExprKind::Local(local) => ExprKind::Local(local),
            d::ExprKind::Natural(magnitude) => ExprKind::Natural(magnitude),
            d::ExprKind::Bytes(bytes) => ExprKind::Bytes(bytes),
            d::ExprKind::Construct(constructor, fields) => {
                ExprKind::Construct(constructor, self.in_order(fields))
            }
            d::ExprKind::List(elements, rest) => {
                let count = elements.len();
                let mut parts = self.in_order(elements.into_iter().chain(rest.map(|rest| *rest)));
                let rest = (parts.len() > count).then(|| Box::new(parts.pop().expect("counted")));
                ExprKind::List(parts, rest)
            }
            d::ExprKind::Record(fields) => ExprKind::Record(self.fields_in_order(fields)),
            d::ExprKind::Tuple(members) => ExprKind::Tuple(self.in_order(members)),
            d::ExprKind::Update(base, fields) => self.update(*base, fields),
            d::ExprKind::Project(receiver, field) => {
                ExprKind::Project(Box::new(self.lifted(*receiver)), field)
            }
            d::ExprKind::DirectCall(key, arguments) => {
                ExprKind::DirectCall(key, self.in_order(arguments))
            }
            d::ExprKind::Widen(value) => ExprKind::Widen(Box::new(self.lifted(*value))),
            d::ExprKind::Return(value) => ExprKind::Return(Box::new(self.lifted(*value))),
            d::ExprKind::Connective(connective, left, right) => {
                return self.connective(site, ty, connective, *left, *right);
            }
            d::ExprKind::Is(..) => unreachable!("each test is an `if`'s condition by now"),
            // Lift the scrutinee ahead of the test; the compiled decision
            // checks its pattern.
            d::ExprKind::If(condition, yes, no) => {
                let kind = match condition.kind {
                    d::ExprKind::Is(subject, alternatives) => StepKind::Test {
                        subject: self.lifted(*subject),
                        alternatives,
                        yes: self.branch(*yes),
                        no: self.branch(*no),
                    },
                    _ => StepKind::If {
                        condition: self.lifted(*condition),
                        yes: self.branch(*yes),
                        no: self.branch(*no),
                    },
                };
                return self.bound(Step { site, ty, kind });
            }
            d::ExprKind::Match(subject, arms) => {
                let subject = self.lifted(*subject);
                let arms = arms.into_iter().map(|arm| Arm {
                    rows: arm.rows,
                    body: self.branch(arm.body),
                });
                let arms = arms.collect();
                let kind = StepKind::Match { subject, arms };
                return self.bound(Step { site, ty, kind });
            }
            d::ExprKind::Try(value) => {
                let kind = StepKind::Try(self.lifted(*value));
                return self.bound(Step { site, ty, kind });
            }
        };
        Expr { site, ty, kind }
    }

    /// The replacements are written before the record they replace in, and Barb
    /// evaluates the record first: where it calls an effect, each replacement
    /// that calls one is bound before it.
    fn update(&mut self, base: d::Expr, fields: Vec<(Symbol, d::Expr)>) -> ExprKind {
        let (names, values): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
        let mut parts = self.in_order(values.into_iter().chain([base]));
        let base = parts.pop().expect("the base is last");
        if calls_effect(&base, self.symbols) {
            parts = self.effects_settled(parts);
        }
        ExprKind::Update(Box::new(base), names.into_iter().zip(parts).collect())
    }

    /// Put lifted bindings from the right operand under a branch to preserve
    /// short circuiting.
    fn connective(
        &mut self,
        site: ModuleSite,
        ty: Type,
        connective: Connective,
        left: d::Expr,
        right: d::Expr,
    ) -> Expr {
        let left = self.lifted(left);
        let undecided = self.branch(right);
        if undecided.bindings.is_empty() {
            return Expr {
                site,
                ty,
                kind: ExprKind::Connective(connective, Box::new(left), Box::new(undecided.result)),
            };
        }
        let condition = self.bound(Step::value(left));
        let decided = Body {
            bindings: Vec::new(),
            result: condition.clone(),
        };
        let (yes, no) = match connective {
            Connective::And => (undecided, decided),
            Connective::Or => (decided, undecided),
        };
        let kind = StepKind::If { condition, yes, no };
        self.bound(Step { site, ty, kind })
    }
}

/// Whether evaluating `expression` calls an effect, a definition whose name
/// ends in `!`, or a lambda or instance of one.
fn calls_effect(expression: &Expr, symbols: &Symbols) -> bool {
    let mut found = false;
    expression.for_each_within(&mut |inner| {
        if let ExprKind::DirectCall(key, _) = &inner.kind {
            found |= symbols.text(key.name).ends_with('!');
        }
    });
    found
}
