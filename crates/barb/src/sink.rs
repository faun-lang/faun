//! Bindings a match's answer waits behind, put in each arm of what takes it
//! apart.
//!
//! A match answering one constructor or another, taken apart by the match
//! after it, is one match: see [`super::normalize`]. But a few bindings may
//! stand between the two, read only by the second, and then it is not the
//! match after it. Two lookups compared are so: the first answers `Ok` or
//! `Err`, the second is worked out, and only then is the first taken apart.
//!
//! ```text
//! x = match s                     x = match s
//!   A => .. C(a)                    A => .. C(a)
//!   B => .. D(b)                    B => .. D(b)
//! y = ..                 =>       match x
//! match x                           C(p) => y = ..; ..
//!   C(p) => ..                      D(q) => y = ..; ..
//!   D(q) => ..
//! ```
//!
//! Each way through still works each binding out once, and where they
//! work nothing out but numbers and constructors nothing else can tell.
//! The two matches are then one, and nothing is built only to be asked
//! what it is. A run is put in each arm only where it is a few bindings,
//! so what is copied is small.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program};

/// The most expressions a run put in each arm may hold.
const MOST: usize = 16;

/// Put each run of bindings a match's answer waits behind in each arm of
/// what destructures it, in every definition.
pub(crate) fn sink(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut bodies = Vec::new();
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let params = program.params(id).len();
        if !anywhere(program, &recognised, body, params) {
            continue;
        }
        let locals = (0..params).map(|at| Atom(Local::at(at))).collect();
        let rebuilt = write(
            program,
            &recognised,
            body,
            locals,
            BindingLevels {
                source: params,
                target: params,
            },
        );
        bodies.push(FunctionBody::new(id, rebuilt));
    }
    program.replace_bodies(bodies);
}

/// Whether `body`, whose first binding takes `base`, or any body within it
/// has a run to put in arms.
fn anywhere(program: &Program, recognised: &Recognised, body: Body, base: usize) -> bool {
    if sinkable(program, recognised, body, base).is_some() {
        return true;
    }
    let bindings = program.bindings(body.bindings);
    let nested = |expr: ExprId, level: usize| {
        let Expr::Match(_, arms) = program.expr(expr) else {
            return false;
        };
        program.arms(arms).iter().any(|arm| {
            let fields = program.fields(arm.ctor).len();
            anywhere(program, recognised, arm.body, level + fields)
        })
    };
    bindings
        .iter()
        .enumerate()
        .any(|(at, &binding)| nested(binding, base + at))
        || nested(body.tail, base + bindings.len())
}

/// Where `body`, whose first binding takes `base`, ends by destructuring a
/// match it bound, each of whose arms builds a constructor, behind a few
/// bindings that work out only numbers and constructors and do not read
/// it: the match's place among the bindings.
fn sinkable(program: &Program, recognised: &Recognised, body: Body, base: usize) -> Option<usize> {
    let bindings = program.bindings(body.bindings);
    let Expr::Match(on, _) = program.expr(body.tail) else {
        return None;
    };
    let at = on.0.index().checked_sub(base)?;
    if at + 1 >= bindings.len() {
        return None;
    }
    let Expr::Match(_, first) = program.expr(bindings[at]) else {
        return None;
    };
    let builds = program
        .arms(first)
        .iter()
        .all(|arm| matches!(program.expr(arm.body.tail), Expr::Con(..)));
    if !builds {
        return None;
    }
    let run = &bindings[at + 1..];
    let mut size = 0;
    for &binding in run {
        if !pure(program, recognised, binding, &mut size) || size > MOST {
            return None;
        }
    }
    let read = super::walk::reads(
        program,
        super::walk::nested(program, run.iter().copied()),
        on.0.index(),
    ) > 0;
    (!read).then_some(at)
}

/// Whether `expr` evaluates nothing but numbers and constructors, adding
/// how many expressions it holds to `size`.
fn pure(program: &Program, recognised: &Recognised, expr: ExprId, size: &mut usize) -> bool {
    *size += 1;
    match program.expr(expr) {
        Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => true,
        Expr::Call(callee, _) => {
            recognised
                .operations
                .get(callee.index())
                .copied()
                .flatten()
                .is_some()
                || recognised
                    .sequences
                    .get(callee.index())
                    .copied()
                    .flatten()
                    .is_some()
        }
        Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
            program
                .bindings(arm.body.bindings)
                .iter()
                .chain(std::iter::once(&arm.body.tail))
                .all(|&inner| pure(program, recognised, inner, size))
        }),
    }
}

struct BindingLevels {
    source: usize,
    target: usize,
}

struct SourceLocals<'a> {
    atoms: &'a [Atom],
    base: usize,
}

/// Write `body`, whose first binding took `base` where it was written and
/// takes `level` now, each local read through `locals`.
fn write(
    program: &mut Program,
    recognised: &Recognised,
    body: Body,
    locals: Vec<Atom>,
    BindingLevels {
        source: base,
        target: level,
    }: BindingLevels,
) -> Body {
    let mut scope = Scope::at(level);
    let result = written(program, recognised, body, locals, base, &mut scope);
    copy::close(program, scope, result)
}

/// The same, into `scope`, answering what it comes to.
fn written(
    program: &mut Program,
    recognised: &Recognised,
    body: Body,
    mut locals: Vec<Atom>,
    base: usize,
    scope: &mut Scope,
) -> Atom {
    let bindings = program.bindings(body.bindings).to_vec();
    let sunk = sinkable(program, recognised, body, base);
    let kept = sunk.map_or(bindings.len(), |at| at + 1);
    for (at, &binding) in bindings[..kept].iter().enumerate() {
        let value = expr(program, recognised, binding, &locals, base + at, scope);
        locals.push(value);
    }
    let Some(at) = sunk else {
        return expr(
            program,
            recognised,
            body.tail,
            &locals,
            base + bindings.len(),
            scope,
        );
    };
    // The run, written again in each arm before what the arm does.
    let run = &bindings[at + 1..];
    let Expr::Match(on, arms) = program.expr(body.tail) else {
        unreachable!("a run is put in the arms of a match");
    };
    let arms_base = base + bindings.len();
    let rebuilt = with_run(
        program,
        recognised,
        arms,
        run,
        SourceLocals {
            atoms: &locals,
            base: arms_base,
        },
        scope,
    );
    let arms = program.terms.store_arms(&rebuilt);
    copy::push(program, scope, Expr::Match(locals[on.0.index()], arms))
}

/// The arms `arms` of a match whose fields took `base` where it was
/// written, each with `run` written again before what it does.
fn with_run(
    program: &mut Program,
    recognised: &Recognised,
    arms: super::Range,
    run: &[ExprId],
    SourceLocals {
        atoms: locals,
        base,
    }: SourceLocals<'_>,
    scope: &Scope,
) -> Vec<Arm> {
    let mut rebuilt = Vec::new();
    for arm in program.arms(arms).to_vec() {
        let fields = program.fields(arm.ctor).len();
        let mut arm_scope = Scope::at(scope.level + fields);
        let mut inner = locals.to_vec();
        for &binding in run {
            let value = copy::expr(program, binding, &inner, &mut arm_scope, None);
            inner.push(value);
        }
        inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
        let result = written(
            program,
            recognised,
            arm.body,
            inner,
            base + fields,
            &mut arm_scope,
        );
        rebuilt.push(Arm {
            ctor: arm.ctor,
            body: copy::close(program, arm_scope, result),
        });
    }
    rebuilt
}

/// Copy `id`, written at `level`, into `scope`: a match's arms written by
/// [`write`], anything else as it is.
fn expr(
    program: &mut Program,
    recognised: &Recognised,
    id: ExprId,
    locals: &[Atom],
    level: usize,
    scope: &mut Scope,
) -> Atom {
    let Expr::Match(on, arms) = program.expr(id) else {
        return copy::expr(program, id, locals, scope, None);
    };
    let mut rebuilt = Vec::new();
    for arm in program.arms(arms).to_vec() {
        let fields = program.fields(arm.ctor).len();
        let mut inner = locals.to_vec();
        inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
        let body = write(
            program,
            recognised,
            arm.body,
            inner,
            BindingLevels {
                source: level + fields,
                target: scope.level + fields,
            },
        );
        rebuilt.push(Arm {
            ctor: arm.ctor,
            body,
        });
    }
    let arms = program.terms.store_arms(&rebuilt);
    copy::push(program, scope, Expr::Match(locals[on.0.index()], arms))
}
