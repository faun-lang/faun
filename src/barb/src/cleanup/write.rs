//! Build the new terms from a plan.

use rustc_hash::FxHashMap as HashMap;

use super::super::terms::TermArena;
use super::super::{Arm, Atom, Body, Expr, ExprId, Local, Program, Range};
use super::plan::{PlannedBody, PlannedExpr};

pub(super) struct Writer<'a> {
    source: &'a Program,
    terms: TermArena,
    /// The copy of each expression in a recognized function, so that shared
    /// expressions stay shared.
    copied: HashMap<ExprId, ExprId>,
}

/// The new local for each old one, indexed by the old one. An entry is `None` if
/// its binding was dropped or is not written yet.
struct Renamed(Vec<Option<Atom>>);

impl Renamed {
    fn of(&self, atom: Atom) -> Atom {
        self.0[atom.0.index()].expect("a binding is written before it is read")
    }

    fn bind(&mut self, local: Local, to: Atom) {
        if self.0.len() <= local.index() {
            self.0.resize(local.index() + 1, None);
        }
        self.0[local.index()] = Some(to);
    }

    /// Hide the locals from `level` on while `write` runs.
    ///
    /// A match on a list at local 3 has the fields 3 and 4. If it moves into an
    /// arm whose own field is local 4, writing it must not change what 4 means
    /// in the rest of that arm.
    fn within<T>(&mut self, level: Local, write: impl FnOnce(&mut Self) -> T) -> T {
        let later = self.0.split_off(level.index().min(self.0.len()));
        let written = write(self);
        self.0.resize(level.index(), None);
        self.0.extend(later);
        written
    }
}

/// A body that is partly written.
struct Scope {
    bindings: Vec<ExprId>,
    /// The local that the next binding will get.
    level: Local,
}

impl<'a> Writer<'a> {
    pub(super) fn new(source: &'a Program) -> Self {
        Self {
            source,
            terms: TermArena::of(source.places().clone()),
            copied: HashMap::default(),
        }
    }

    pub(super) fn finish(self) -> TermArena {
        self.terms
    }

    pub(super) fn definition(&mut self, plan: PlannedBody, arity: usize) -> Body {
        let parameters = (0..arity).map(|at| Some(Atom(Local::at(at)))).collect();
        self.body(plan, &mut Renamed(parameters), Local::at(arity))
    }

    fn body(&mut self, plan: PlannedBody, renamed: &mut Renamed, level: Local) -> Body {
        let mut scope = Scope {
            bindings: vec![],
            level,
        };
        for binding in plan.bindings {
            let local = binding.source_level;
            let value = self.binding(binding, renamed, &mut scope);
            renamed.bind(local, value);
        }
        let place = self.source.terms.place(plan.tail.id);
        let tail = self.expr(plan.tail, renamed, scope.level);
        // `y = f(x); y` becomes `f(x)`.
        let tail = match (tail, scope.bindings.last()) {
            (Expr::Atom(Atom(result)), Some(&last)) if result.offset(1) == scope.level => {
                scope.bindings.pop();
                last
            }
            _ => self.terms.push_at(tail, place),
        };
        self.terms.store_body(&scope.bindings, tail)
    }

    /// Write a binding and return its new name. For `y = x`, that is the name of
    /// `x`, and nothing is written.
    fn binding(&mut self, plan: PlannedExpr, renamed: &mut Renamed, scope: &mut Scope) -> Atom {
        if let Expr::Atom(atom) = self.source.expr(plan.id) {
            return renamed.of(atom);
        }
        let place = self.source.terms.place(plan.id);
        let expr = self.expr(plan, renamed, scope.level);
        scope.bindings.push(self.terms.push_at(expr, place));
        let local = scope.level;
        scope.level = local.offset(1);
        Atom(local)
    }

    /// Build an expression that will have `level` locals in scope before it.
    fn expr(&mut self, plan: PlannedExpr, renamed: &mut Renamed, level: Local) -> Expr {
        match self.source.expr(plan.id) {
            Expr::Atom(atom) => Expr::Atom(renamed.of(atom)),
            Expr::Static(value) => Expr::Static(value),
            Expr::Con(ctor, args) => Expr::Con(ctor, self.args(args, |arg| renamed.of(arg))),
            Expr::Call(called, args) => Expr::Call(called, self.args(args, |arg| renamed.of(arg))),
            Expr::Match(on, arms) => {
                let source = self.source.arms(arms);
                let arms: Vec<_> = source
                    .iter()
                    .zip(plan.arms)
                    .map(|(arm, body)| {
                        let fields = self.source.fields(arm.ctor).len();
                        let body = renamed.within(plan.source_level, |renamed| {
                            for at in 0..fields {
                                renamed.bind(plan.source_level.offset(at), Atom(level.offset(at)));
                            }
                            self.body(body, renamed, level.offset(fields))
                        });
                        Arm { body, ..*arm }
                    })
                    .collect();
                Expr::Match(renamed.of(on), self.terms.store_arms(&arms))
            }
        }
    }

    fn args(&mut self, args: Range, rename: impl Fn(Atom) -> Atom) -> Range {
        let args = self.source.atoms(args).iter();
        self.terms.store_atoms(args.map(|&arg| rename(arg)))
    }

    pub(super) fn copy(&mut self, body: Body) -> Body {
        let bindings = self.source.bindings(body.bindings).iter();
        let bindings: Vec<_> = bindings.map(|&id| self.copy_expr(id)).collect();
        let tail = self.copy_expr(body.tail);
        self.terms.store_body(&bindings, tail)
    }

    fn copy_expr(&mut self, id: ExprId) -> ExprId {
        if let Some(&copied) = self.copied.get(&id) {
            return copied;
        }
        let expr = match self.source.expr(id) {
            same @ (Expr::Atom(_) | Expr::Static(_)) => same,
            Expr::Con(ctor, args) => Expr::Con(ctor, self.args(args, |arg| arg)),
            Expr::Call(called, args) => Expr::Call(called, self.args(args, |arg| arg)),
            Expr::Match(on, arms) => {
                let arms = self.source.arms(arms).iter();
                let arms: Vec<_> = arms
                    .map(|arm| Arm {
                        body: self.copy(arm.body),
                        ..*arm
                    })
                    .collect();
                Expr::Match(on, self.terms.store_arms(&arms))
            }
        };
        let copied = self.terms.push_at(expr, self.source.terms.place(id));
        self.copied.insert(id, copied);
        copied
    }
}
