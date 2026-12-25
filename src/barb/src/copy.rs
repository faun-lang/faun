//! Copies expressions into a body under construction.
//!
//! Passes that combine definitions use this, for example to fuse two loops. A
//! map gives the new atom for each local of the original. The copy is appended
//! to the program and shares nothing with the original, which a pass may
//! replace afterwards.

use super::{Arm, Atom, Body, Expr, ExprId, Local, Program};

/// The bindings of a body under construction, and the level of the next one.
pub(super) struct Scope {
    pub bindings: Vec<ExprId>,
    pub level: usize,
}

impl Scope {
    pub(super) const fn at(level: usize) -> Self {
        Self {
            bindings: Vec::new(),
            level,
        }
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
    locals.extend((0..fields).map(|at| Atom(Local::at(level + at))));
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
    close(program, scope, result)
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
    let mut rebuilt = Vec::new();
    for arm in program.arms(arms).to_vec() {
        let fields = program.fields(arm.ctor).len();
        let mut inner = Scope::at(scope.level + fields);
        let result = within_arm(locals, scope.level, fields, |locals| {
            let edit = edit.as_deref_mut();
            onto(program, arm.body, locals, &mut inner, edit)
        });
        rebuilt.push(Arm {
            ctor: arm.ctor,
            body: close(program, inner, result),
        });
    }
    let arms = program.terms.store_arms(&rebuilt);
    let copied = Expr::Match(locals[on.0.index()], arms);
    let copied = edit.map_or(copied, |edit| edit(program, scope, id, copied));
    let local = push(program, scope, copied);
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
    let map = |atoms: &[Atom]| -> Vec<Atom> { atoms.iter().map(|a| locals[a.0.index()]).collect() };
    let copied = match program.expr(id) {
        Expr::Atom(atom) => return locals[atom.0.index()],
        static_ @ Expr::Static(_) => static_,
        Expr::Con(ctor, fields) => {
            let fields = map(program.atoms(fields));
            Expr::Con(ctor, program.terms.store_atoms(fields.into_iter()))
        }
        Expr::Call(callee, args) => {
            let args = map(program.atoms(args));
            Expr::Call(callee, program.terms.store_atoms(args.into_iter()))
        }
        Expr::Match(..) => unreachable!("a match has arms"),
    };
    let outer = program.terms.write_at(program.terms.place(id));
    let copied = edit.map_or(copied, |edit| edit(program, scope, id, copied));
    let local = push(program, scope, copied);
    program.terms.resume(outer);
    local
}

/// Adds an expression as the next binding and returns its local.
pub(super) fn push(program: &mut Program, scope: &mut Scope, expr: Expr) -> Atom {
    let id = program.terms.push(expr);
    scope.bindings.push(id);
    let local = Atom(Local::at(scope.level));
    scope.level += 1;
    local
}

/// Ends a scope with `result` as its tail. If `result` reads the last binding,
/// that expression becomes the tail.
pub(super) fn close(program: &mut Program, mut scope: Scope, result: Atom) -> Body {
    let tail = if result.0.index() + 1 == scope.level && !scope.bindings.is_empty() {
        scope.bindings.pop().expect("the last binding")
    } else {
        program.terms.push(Expr::Atom(result))
    };
    program.terms.store_body(&scope.bindings, tail)
}
