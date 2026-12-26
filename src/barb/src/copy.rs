//! Copies expressions into a body under construction.
//!
//! Passes that combine definitions use this, for example to fuse two loops. A
//! map gives the new atom for each local of the original. The copy is appended
//! to the program and shares nothing with the original, which a pass may
//! replace afterwards.

use super::places::PlaceId;
use super::terms::TermArena;
use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program};

/// Bindings under construction. The first binding gets local `base`.
#[derive(Debug)]
pub(super) struct Scope {
    base: usize,
    bindings: Vec<ExprId>,
}

impl Scope {
    pub(super) const fn at(base: usize) -> Self {
        Self {
            base,
            bindings: Vec::new(),
        }
    }

    pub(super) const fn base(&self) -> usize {
        self.base
    }

    pub(super) const fn level(&self) -> usize {
        self.base + self.bindings.len()
    }

    pub(super) fn binding(&self, atom: Atom) -> Option<ExprId> {
        self.bindings
            .get(atom.0.index().checked_sub(self.base)?)
            .copied()
    }

    pub(super) fn last_binding(&self, atom: Atom) -> Option<ExprId> {
        let &last = self.bindings.last()?;
        (atom.0.index() == self.level() - 1).then_some(last)
    }

    pub(super) fn bind(&mut self, id: ExprId) -> Atom {
        let local = Atom::at(self.level());
        self.bindings.push(id);
        local
    }

    pub(super) fn pop(&mut self) -> Option<ExprId> {
        self.bindings.pop()
    }

    pub(super) fn push(&mut self, program: &mut Program, expr: Expr) -> Atom {
        self.bind(program.terms.push(expr))
    }

    pub(super) fn call(
        &mut self,
        program: &mut Program,
        callee: FnId,
        args: impl IntoIterator<Item = Atom>,
    ) -> Atom {
        let args = program.terms.store_atoms(args);
        self.push(program, Expr::Call(callee, args))
    }

    pub(super) fn con(
        &mut self,
        program: &mut Program,
        ctor: CtorId,
        fields: impl IntoIterator<Item = Atom>,
    ) -> Atom {
        let fields = program.terms.store_atoms(fields);
        self.push(program, Expr::Con(ctor, fields))
    }

    pub(super) fn match_(&mut self, program: &mut Program, on: Atom, arms: &[Arm]) -> Atom {
        let arms = program.terms.store_arms(arms);
        self.push(program, Expr::Match(on, arms))
    }

    pub(super) fn close(self, program: &mut Program, result: Atom) -> Body {
        self.finish(&mut program.terms, Expr::Atom(result), None)
    }

    /// Turn `y = f(x); y` into `f(x)`, keeping the binding's source location.
    pub(super) fn finish(
        mut self,
        terms: &mut TermArena,
        tail: Expr,
        place: Option<PlaceId>,
    ) -> Body {
        let tail = if let Expr::Atom(atom) = tail
            && let Some(id) = self.last_binding(atom)
        {
            self.pop();
            id
        } else {
            terms.push_at(tail, place)
        };
        terms.store_body(&self.bindings, tail)
    }
}

/// A stand-in for a local that no copied expression reads.
pub(super) const UNREAD: Atom = Atom(Local(u32::MAX));

/// Calls `write` for an arm whose fields start at `level`, with the fields
/// added to `locals`. Afterwards it removes them and anything that `write`
/// added.
pub(super) fn within_arm<T>(
    locals: &mut Vec<Atom>,
    level: usize,
    fields: usize,
    write: impl FnOnce(&mut Vec<Atom>) -> T,
) -> T {
    let outer = locals.len();
    locals.extend((0..fields).map(|at| Atom::at(level + at)));
    let written = write(locals);
    locals.truncate(outer);
    written
}

/// Changes expressions as they are copied.
///
/// It gets the new scope, the id of the original expression, and the expression
/// with its locals already mapped. It returns the expression to write, and may
/// first add bindings to the scope.
pub(super) type Edit<'e> = dyn FnMut(&mut Program, &mut Scope, ExprId, Expr) -> Expr + 'e;

/// Copies `body` into a new body whose first binding is at `level`.
pub(super) fn body(
    program: &mut Program,
    body: Body,
    mut locals: Vec<Atom>,
    level: usize,
    edit: Option<&mut Edit<'_>>,
) -> Body {
    let mut scope = Scope::at(level);
    let result = onto(program, body, &mut locals, &mut scope, edit);
    scope.close(program, result)
}

/// Copies the bindings of `body` into `scope` and returns the atom for its
/// result.
pub(super) fn into(
    program: &mut Program,
    body: Body,
    mut locals: Vec<Atom>,
    scope: &mut Scope,
    edit: Option<&mut Edit<'_>>,
) -> Atom {
    onto(program, body, &mut locals, scope, edit)
}

/// Does the same as [`into`], and adds the atom for each binding to `locals`.
fn onto(
    program: &mut Program,
    body: Body,
    locals: &mut Vec<Atom>,
    scope: &mut Scope,
    mut edit: Option<&mut Edit<'_>>,
) -> Atom {
    for binding in program.bindings(body.bindings).to_vec() {
        let value = nested(program, binding, locals, scope, edit.as_deref_mut());
        locals.push(value);
    }
    nested(program, body.tail, locals, scope, edit)
}

/// Copies one expression into `scope` and returns the atom that reads it.
pub(super) fn expr(
    program: &mut Program,
    id: ExprId,
    locals: &[Atom],
    scope: &mut Scope,
    edit: Option<&mut Edit<'_>>,
) -> Atom {
    if matches!(program.expr(id), Expr::Match(..)) {
        nested(program, id, &mut locals.to_vec(), scope, edit)
    } else {
        flat(program, id, locals, scope, edit)
    }
}

/// Does the same as [`expr`], but the arms of a match extend `locals` in place.
fn nested(
    program: &mut Program,
    id: ExprId,
    locals: &mut Vec<Atom>,
    scope: &mut Scope,
    mut edit: Option<&mut Edit<'_>>,
) -> Atom {
    let Expr::Match(on, arms) = program.expr(id) else {
        return flat(program, id, locals, scope, edit);
    };
    let outer = program.terms.write_at(program.terms.place(id));
    let mut rebuilt = program.arms(arms).to_vec();
    for arm in &mut rebuilt {
        let fields = program.fields(arm.ctor).len();
        let mut inner = Scope::at(scope.level() + fields);
        let result = within_arm(locals, scope.level(), fields, |locals| {
            let edit = edit.as_deref_mut();
            onto(program, arm.body, locals, &mut inner, edit)
        });
        arm.body = inner.close(program, result);
    }
    let arms = program.terms.store_arms(&rebuilt);
    let copied = Expr::Match(locals[on.0.index()], arms);
    let copied = edit.map_or(copied, |edit| edit(program, scope, id, copied));
    let local = scope.push(program, copied);
    program.terms.resume(outer);
    local
}

fn flat(
    program: &mut Program,
    id: ExprId,
    locals: &[Atom],
    scope: &mut Scope,
    edit: Option<&mut Edit<'_>>,
) -> Atom {
    let atom = |a: Atom| locals[a.0.index()];
    let copied = match program.expr(id) {
        Expr::Atom(atom) => return locals[atom.0.index()],
        static_ @ Expr::Static(_) => static_,
        Expr::Con(ctor, fields) => Expr::Con(ctor, program.terms.map_atoms(fields, atom)),
        Expr::Call(callee, args) => Expr::Call(callee, program.terms.map_atoms(args, atom)),
        Expr::Match(..) => unreachable!("a match has arms"),
    };
    let outer = program.terms.write_at(program.terms.place(id));
    let copied = edit.map_or(copied, |edit| edit(program, scope, id, copied));
    let local = scope.push(program, copied);
    program.terms.resume(outer);
    local
}
