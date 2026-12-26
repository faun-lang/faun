//! Generates the next value that a loop carries. No step lets the value grow
//! without bound, so every program ends.
//!
//! A number is reduced below a bound. A list or a tree gains at most a few
//! elements at each step. An expression can use the carried list or tree only
//! if its own type can't grow, so a step never puts the value into itself
//! twice.

use super::{DEEPEST_LOOP, Generator, Parameter, Scope, Signature};
use crate::program::{Arm, Binding, Expr, Kind, Line, Pattern, Ty, constructor_name};

impl Generator {
    /// Returns the next value of `carried`, a variable of type `ty`. `scope`
    /// must not contain the variable.
    pub(super) fn step(&mut self, ty: &Ty, carried: &str, scope: &Scope, depth: usize) -> Expr {
        let seeing = scope.with(carried, ty);
        let unchanged = Expr::var(carried, ty.clone());
        if self.rng.chance(35)
            && let Some(passed) = self.passed_on(&unchanged, scope, depth)
        {
            return passed;
        }
        match ty {
            // A sum of steps passes any width, and grows no faster than the
            // loop runs.
            Ty::Nat if self.rng.chance(12) => {
                let added = Expr::number(Ty::Nat, self.number(ty));
                Expr::apply(Ty::Nat, "({0} + {1})", vec![unchanged, added])
            }
            Ty::Nat => {
                let next = self.expr(ty, &seeing, depth);
                self.bounded(next)
            }
            Ty::Int => {
                let next = self.expr(ty, &seeing, depth);
                let bound = Expr::number(Ty::Int, 65_521);
                Expr::apply(Ty::Int, "({0} % {1})", vec![next, bound])
            }
            Ty::Word(_) | Ty::Float(_) | Ty::Bool | Ty::Fault | Ty::Open => {
                self.expr(ty, &seeing, depth)
            }
            Ty::Str => self.step_text(&unchanged, scope, depth),
            Ty::Tuple(_) | Ty::Record(_) => self.step_parts(unchanged, scope, depth),
            Ty::Result(value) => self.step_value(value, unchanged, scope, depth),
            Ty::List(element) => self.step_list(element, &unchanged, scope, depth),
            Ty::Named(declared) => self.step_tree(*declared, &unchanged, scope, depth),
            Ty::Map(_, key, value) => self.step_map(key, value, &unchanged, scope, depth),
            Ty::Set(_, key) => self.step_set(key, &unchanged, scope, depth),
        }
    }

    /// Passes `carried` to a helper that carries a value of its type for a few
    /// steps. The program then has a loop inside a loop, and both change the
    /// same value. Returns `None` if there is no such helper.
    fn passed_on(&mut self, carried: &Expr, scope: &Scope, depth: usize) -> Option<Expr> {
        let takes = |signature: &Signature| {
            signature.result == carried.ty
                && scope.loops + signature.loops <= DEEPEST_LOOP
                && matches!(signature.parameters.first(), Some(Parameter::Fuel))
                && signature
                    .parameters
                    .contains(&Parameter::Carried(carried.ty.clone()))
        };
        let taking: Vec<usize> = (0..self.signatures.len())
            .filter(|&index| takes(&self.signatures[index]))
            .collect();
        if taking.is_empty() {
            return None;
        }
        let signature = &self.signatures[*self.rng.pick(&taking)];
        let (name, parameters) = (signature.name.clone(), signature.parameters.clone());
        self.deepest = self.deepest.max(scope.loops + signature.loops);
        let operands = parameters
            .iter()
            .map(|parameter| match parameter {
                Parameter::Fuel => Expr::number(Ty::Nat, 1 + u128::from(self.rng.next() % 6)),
                Parameter::Carried(_) => carried.clone(),
                Parameter::Value(ty) => self
                    .element(ty, carried, scope, depth.saturating_sub(1))
                    .bare(),
            })
            .collect();
        Some(Expr::new(carried.ty.clone(), Kind::Call(name, operands)))
    }

    /// Changes each part of a carried tuple or record.
    fn step_parts(&mut self, carried: Expr, scope: &Scope, depth: usize) -> Expr {
        let ty = carried.ty.clone();
        let (Ty::Tuple(parts) | Ty::Record(parts)) = &ty else {
            unreachable!("only a tuple or a record has parts")
        };
        let names: Vec<String> = parts.iter().map(|_| self.name("a")).collect();
        let next = names
            .iter()
            .zip(parts)
            .map(|(name, part)| self.step(part, name, scope, depth.saturating_sub(1)))
            .collect();
        let names = names.into_iter().map(Pattern::Bind).collect();
        let (pattern, next) = match ty {
            Ty::Tuple(_) => (Pattern::Tuple(names), Kind::Tuple(next)),
            _ => (Pattern::Record(names), Kind::Record(next)),
        };
        let taken = Binding {
            pattern,
            value: carried,
        };
        let next = Expr::new(ty.clone(), next);
        Expr::new(ty, Kind::Block(vec![Line::Bind(taken)], Box::new(next)))
    }

    fn step_value(&mut self, value: &Ty, carried: Expr, scope: &Scope, depth: usize) -> Expr {
        let ty = carried.ty.clone();
        let (inner, other) = (self.name("a"), self.name("o"));
        let next = self.step(value, &inner, scope, depth.saturating_sub(1));
        let ok = |fields| Pattern::Construct("Ok".to_owned(), fields);
        let arms = vec![
            Arm {
                pattern: ok(vec![Pattern::Bind(inner)]),
                guard: None,
                body: Expr::new(ty.clone(), Kind::Construct("Ok".to_owned(), vec![next])),
            },
            Arm {
                pattern: Pattern::Bind(other.clone()),
                guard: None,
                body: Expr::var(&other, ty.clone()),
            },
        ];
        Expr::new(ty, Kind::Match(Box::new(carried), arms))
    }

    /// A new element for the carried list or tree. It can depend on the carried
    /// value only if the element's own type can't grow.
    fn element(&mut self, ty: &Ty, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let Kind::Var(name) = &carried.kind else {
            return self.expr(ty, scope, depth);
        };
        if ty.is_flat() {
            self.expr(ty, &scope.with(name, &carried.ty), depth)
        } else {
            self.expr(ty, scope, depth)
        }
    }

    fn step_list(&mut self, element: &Ty, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let ty = carried.ty.clone();
        let inner = depth.saturating_sub(1);
        let (template, operands) = match self.rng.below(if depth == 0 { 5 } else { 10 }) {
            0 => return carried.clone(),
            1 | 2 => (
                "{0}.append({1})",
                vec![self.element(element, carried, scope, inner)],
            ),
            3 => (
                "[{1}, *{0}]",
                vec![self.element(element, carried, scope, inner)],
            ),
            4 => ("{0}.reverse()", Vec::new()),
            5 if self.may_overwrite(&ty) => {
                let at = self.index(scope, inner);
                (
                    "{0}.set({1}, {2})",
                    vec![at, self.element(element, carried, scope, inner)],
                )
            }
            5 | 6 => ("{0}.drop({1})", vec![self.index(scope, inner)]),
            7 => ("{0}.keep({1})", vec![self.index(scope, inner)]),
            8 => {
                let added: Vec<Expr> = (0..self.rng.below(3))
                    .map(|_| self.element(element, carried, scope, inner))
                    .collect();
                let added = if added.is_empty() {
                    Expr::least(&ty, &self.types)
                } else {
                    Expr::new(ty.clone(), Kind::List(added))
                };
                ("{0}.concat({1})", vec![added])
            }
            _ => return self.step_either(carried, scope, inner),
        };
        let operands = std::iter::once(carried.clone()).chain(operands).collect();
        Expr::apply(ty, template, operands)
    }

    /// A map carried round, an entry put in it, changed or removed.
    fn step_map(
        &mut self,
        key: &Ty,
        value: &Ty,
        carried: &Expr,
        scope: &Scope,
        depth: usize,
    ) -> Expr {
        let inner = depth.saturating_sub(1);
        let ty = carried.ty.clone();
        let at = self.element(key, carried, scope, inner);
        let (template, operands) = match self.rng.below(if depth == 0 { 6 } else { 7 }) {
            0 => return carried.clone(),
            1 | 2 => {
                let put = self.element(value, carried, scope, inner);
                ("{0}.insert({1}, {2})", vec![at, put])
            }
            3 => {
                let missing = self.element(value, carried, scope, inner);
                let changed = self.step_held(value, scope, inner);
                ("{0}.update_or({1}, {2}, {3})", vec![at, missing, changed])
            }
            4 => {
                let changed = self.step_held(value, scope, inner);
                ("{0}.update({1}, {2})", vec![at, changed])
            }
            5 => ("{0}.remove({1})", vec![at]),
            _ => return self.step_either(carried, scope, inner),
        };
        let operands = std::iter::once(carried.clone()).chain(operands).collect();
        Expr::apply(ty, template, operands)
    }

    /// A lambda that steps the value one entry holds.
    fn step_held(&mut self, value: &Ty, scope: &Scope, depth: usize) -> Expr {
        let name = self.name("y");
        let next = self.step(value, &name, scope, depth);
        let parameters = vec![Pattern::Bind(name)];
        Expr::new(value.clone(), Kind::Lambda(parameters, Box::new(next)))
    }

    fn step_set(&mut self, key: &Ty, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let inner = depth.saturating_sub(1);
        let template = match self.rng.below(if depth == 0 { 5 } else { 6 }) {
            0 => return carried.clone(),
            1..=3 => "{0}.insert({1})",
            4 => "{0}.remove({1})",
            _ => return self.step_either(carried, scope, inner),
        };
        let key = self.element(key, carried, scope, inner);
        Expr::apply(carried.ty.clone(), template, vec![carried.clone(), key])
    }

    /// The next value of a carried string. It's kept, replaced, cut, or joined
    /// with a string that doesn't depend on it.
    fn step_text(&mut self, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let other = self.expr(&Ty::Str, scope, depth.saturating_sub(1));
        let (template, operands) = match self.rng.below(6) {
            0 => return carried.clone(),
            1 => return other,
            2 => ("{0}.concat({1})", vec![carried.clone(), other]),
            3 => ("{0}.concat({1})", vec![other, carried.clone()]),
            4 => ("{0}.drop_prefix({1})", vec![carried.clone(), other]),
            _ => ("{0}.trim()", vec![carried.clone()]),
        };
        Expr::apply(Ty::Str, template, operands)
    }

    /// Chooses between two steps with a test on the carried value.
    fn step_either(&mut self, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let Kind::Var(name) = &carried.kind else {
            return carried.clone();
        };
        let test = self.expr(&Ty::Bool, &scope.with(name, &carried.ty), depth);
        let yes = self.step(&carried.ty, name, scope, depth);
        let no = self.step(&carried.ty, name, scope, depth);
        let kind = Kind::If(Box::new(test), Box::new(yes), Box::new(no));
        Expr::new(carried.ty.clone(), kind)
    }

    fn step_tree(&mut self, declared: usize, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let inner = depth.saturating_sub(1);
        match self.rng.below(if depth == 0 { 3 } else { 6 }) {
            0 => carried.clone(),
            1 | 2 => self.wrapped(declared, carried, scope, inner),
            3 | 4 => self.rebuilt(declared, carried, scope, inner),
            _ => self.step_either(carried, scope, inner),
        }
    }

    /// Puts `carried` into a new node, if the type has a variant that can
    /// contain it.
    fn wrapped(&mut self, declared: usize, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let ty = Ty::Named(declared);
        let variants = self.types[declared].variants.clone();
        let holding: Vec<usize> = (0..variants.len())
            .filter(|&variant| variants[variant].contains(&ty))
            .collect();
        if holding.is_empty() {
            return carried.clone();
        }
        let variant = *self.rng.pick(&holding);
        let mut placed = false;
        let fields = variants[variant]
            .iter()
            .map(|field| {
                if *field == ty && !placed {
                    placed = true;
                    carried.clone()
                } else if *field == ty {
                    self.constructed(field, scope, 0)
                } else {
                    self.element(field, carried, scope, depth)
                }
            })
            .collect();
        let name = constructor_name(declared, variant);
        Expr::new(ty, Kind::Construct(name, fields))
    }

    /// Rebuilds one variant of `carried`. Fields whose type can't grow may get
    /// new values, and the other fields are kept.
    fn rebuilt(&mut self, declared: usize, carried: &Expr, scope: &Scope, depth: usize) -> Expr {
        let ty = Ty::Named(declared);
        let variants = self.types[declared].variants.clone();
        let variant = self.rng.below(variants.len());
        let names: Vec<String> = variants[variant].iter().map(|_| self.name("f")).collect();
        let seeing = names
            .iter()
            .zip(&variants[variant])
            .filter(|(_, field)| field.is_flat())
            .fold(scope.clone(), |scope, (name, field)| {
                scope.with(name, field)
            });
        let fields = names
            .iter()
            .zip(&variants[variant])
            .map(|(name, field)| {
                if field.is_flat() && self.rng.chance(60) {
                    self.expr(field, &seeing, depth)
                } else {
                    Expr::var(name, field.clone())
                }
            })
            .collect();
        let name = constructor_name(declared, variant);
        let mut arms = vec![Arm {
            pattern: Pattern::Construct(
                name.clone(),
                names.into_iter().map(Pattern::Bind).collect(),
            ),
            guard: None,
            body: Expr::new(ty.clone(), Kind::Construct(name, fields)),
        }];
        if variants.len() > 1 {
            let other = self.name("o");
            arms.push(Arm {
                pattern: Pattern::Bind(other.clone()),
                guard: None,
                body: Expr::var(&other, ty.clone()),
            });
        }
        Expr::new(ty, Kind::Match(Box::new(carried.clone()), arms))
    }

    /// Combines the results of recursive calls, which are the variables
    /// `results`. Each has type `ty`, and none may be in `scope`.
    pub(super) fn combined(
        &mut self,
        ty: &Ty,
        results: &[String],
        scope: &Scope,
        depth: usize,
    ) -> Expr {
        let Some((first, others)) = results.split_first() else {
            return self.expr(ty, scope, depth);
        };
        if !matches!(ty, Ty::List(_)) || others.is_empty() {
            let seeing = others
                .iter()
                .filter(|_| ty.is_flat())
                .fold(scope.clone(), |scope, other| scope.with(other, ty));
            return self.step(ty, first, &seeing, depth);
        }
        let joined = others
            .iter()
            .fold(Expr::var(first, ty.clone()), |joined, other| {
                let other = Expr::var(other, ty.clone());
                Expr::apply(ty.clone(), "{0}.concat({1})", vec![joined, other])
            });
        let whole = self.name("j");
        let next = self.step(ty, &whole, scope, depth);
        let bound = Binding {
            pattern: Pattern::Bind(whole),
            value: joined,
        };
        Expr::new(
            ty.clone(),
            Kind::Block(vec![Line::Bind(bound)], Box::new(next)),
        )
    }
}
