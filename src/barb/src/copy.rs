//! Copying terms into a body under construction, every local read through
//! a map from the levels the terms were written at to the atoms they stand
//! for where they are copied.
//!
//! A pass building a definition out of pieces of others -- fusing two walks,
//! or putting a definition's base cases where its recursion was -- copies
//! each piece where it goes. Terms are appended; nothing is shared with the
//! bodies copied from, which stay as they were until a pass replaces them.

use super::{Arm, Atom, Body, Expr, ExprId, Local, Program};

/// The bindings of a body under construction, and the level the next takes.
pub(super) struct Scope {
    pub bindings: Vec<ExprId>,
    pub level: usize,
}

impl Scope {
    /// A scope whose first binding takes `level`.
    pub(super) const fn at(level: usize) -> Self {
        Self {
            bindings: Vec::new(),
            level,
        }
    }
}

/// Stands for a local that nothing copied reads.
pub(super) const UNREAD: Atom = Atom(Local(u32::MAX));

/// Write an arm whose first field takes `level`, its `fields` standing for
/// themselves, then take them and what the arm bound out of `locals`.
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

/// What a copy writes in place of an expression it copies: passed the
/// scope it is copied into, the expression's id in the body copied from,
/// and the expression with its locals already read through the map, it
/// answers what to write, having written any bindings that needs first.
pub(super) type Edit<'e> = dyn FnMut(&mut Program, &mut Scope, ExprId, Expr) -> Expr + 'e;

/// Copy `body` as a body of its own, whose first binding takes `level`.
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

/// Copy `body`'s bindings into `scope`, answering what its tail comes to.
pub(super) fn into(
    program: &mut Program,
    body: Body,
    mut locals: Vec<Atom>,
    scope: &mut Scope,
    edit: Option<&mut Edit<'_>>,
) -> Atom {
    onto(program, body, &mut locals, scope, edit)
}

/// [`into`], putting what stands for each binding at the end of `locals`.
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

/// Copy one expression into `scope`, answering the local it takes, or the
/// atom it reads where it is only that.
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

/// [`expr`], whose arms take turns to extend `locals`.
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

/// Copy an expression with no arms.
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

/// Write an expression down as the next binding, answering its local.
pub(super) fn push(program: &mut Program, scope: &mut Scope, expr: Expr) -> Atom {
    let id = program.terms.push(expr);
    scope.bindings.push(id);
    let local = Atom(Local::at(scope.level));
    scope.level += 1;
    local
}

/// A scope's bindings, answering `result`: the last binding is the tail
/// where it is what the scope answers.
pub(super) fn close(program: &mut Program, mut scope: Scope, result: Atom) -> Body {
    let tail = if result.0.index() + 1 == scope.level && !scope.bindings.is_empty() {
        scope.bindings.pop().expect("the last binding")
    } else {
        program.terms.push(Expr::Atom(result))
    };
    program.terms.store_body(&scope.bindings, tail)
}
