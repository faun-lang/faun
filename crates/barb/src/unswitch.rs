//! A choice a walk is passed and never changes, made once before it.
//!
//! ```text
//! along(way, at) = .. step(way, at) .. along(way, next) ..
//! step(way, at) = match way
//!   North => ..
//!   East => ..
//! ```
//!
//! asks which way it goes each time round, though it always goes one way.
//! Each way gets a walk of its own, with what is done that way written in
//! it, and the definition only says which:
//!
//! ```text
//! along(way, at) = match way
//!   North => along.1(way, at)
//!   East => along.2(way, at)
//! ```
//!
//! The choice is an enumeration of a few cases, made in what the walk calls,
//! where that is a match on it and nothing more: the one arm taken is then
//! written in place of the call. A walk making the choice itself would save
//! only the test.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::specialize::renamed;
use super::walk::{calls, top_match, within};
use super::{
    Arm, Atom, Body, CtorId, Expr, FnId, Local, Program, TypeShape, inline, normalize, type_shape,
};

/// The most cases a walk is written for.
const CASES: usize = 8;
/// The largest walk kept for a case, in what copying it allocates.
const LARGEST: usize = 384;

pub(crate) fn unswitch(program: &mut Program) {
    let recognised = program.recognised().clone();
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        if recognised.is_recognised(id) || id == program.entry() {
            continue;
        }
        if let Some(choice) = choice(program, &recognised, id) {
            split(program, &recognised, id, choice);
        }
    }
}

/// A walk's parameter taken to be one case.
#[derive(Clone, Copy)]
struct Choice {
    arity: usize,
    param: usize,
    ctor: CtorId,
}

/// The first parameter of `id` that chooses the same way every round.
fn choice(program: &Program, recognised: &Recognised, id: FnId) -> Option<usize> {
    let body = program
        .function(id)
        .body()
        .filter(|&body| calls(program, body, id))?;
    (0..program.params(id).len()).find(|&param| {
        let ty = program.params(id)[param];
        matches!(type_shape(program, ty), TypeShape::Enumeration)
            && program.ctors(ty).len() <= CASES
            && within(program, body).all(|expr| match program.expr(expr) {
                Expr::Call(callee, args) if callee == id => {
                    program.atoms(args)[param] == local(param)
                }
                _ => true,
            })
            && asks(program, recognised, id, body, param)
    })
}

/// Whether `body`, of `id`, calls something that only chooses by its
/// parameter `param`.
fn asks(program: &Program, recognised: &Recognised, id: FnId, body: Body, param: usize) -> bool {
    within(program, body).any(|expr| match program.expr(expr) {
        Expr::Call(callee, args) => {
            callee != id
                && chosen_by(program, recognised, callee)
                    .is_some_and(|at| program.atoms(args)[at] == local(param))
        }
        _ => false,
    })
}

/// The parameter a definition does nothing but match on, where it is an
/// enumeration.
fn chosen_by(program: &Program, recognised: &Recognised, id: FnId) -> Option<usize> {
    let body = program.function(id).body()?;
    let top = top_match(program, body)?;
    let &ty = program.params(id).get(top.subject)?;
    (!recognised.is_recognised(id)
        && !calls(program, body, id)
        && matches!(type_shape(program, ty), TypeShape::Enumeration))
    .then_some(top.subject)
}

/// Write `id` once for each case of its parameter `param`, where each comes
/// out small enough.
fn split(program: &mut Program, recognised: &Recognised, id: FnId, param: usize) {
    let body = program.function(id).body().expect("a walk has a body");
    let arity = program.params(id).len();
    let ty = program.params(id)[param];
    let cases = u32::try_from(program.ctors(ty).len()).expect("a few cases");
    let mut walks = Vec::new();
    for tag in 0..cases {
        let ctor = program.ctor_at(ty, tag);
        let walk = program.declare_variant(id, &tag.to_string(), |_| {});
        let choice = Choice { arity, param, ctor };
        let written = decided(program, recognised, body, choice);
        renamed(program, written, id, walk);
        program.replace_body(walk, written);
        normalize::resimplify(program, &[walk]);
        let written = program.function(walk).body().expect("a walk just written");
        if inline::cost(program, written) > LARGEST {
            return;
        }
        walks.push((ctor, walk));
    }
    let mut scope = Scope::at(arity);
    let arms: Vec<_> = walks
        .into_iter()
        .map(|(ctor, walk)| {
            let mut scope = Scope::at(arity);
            let args = program.terms.store_atoms((0..arity).map(local));
            let result = copy::push(program, &mut scope, Expr::Call(walk, args));
            let body = copy::close(program, scope, result);
            Arm { ctor, body }
        })
        .collect();
    let arms = program.terms.store_arms(&arms);
    let result = copy::push(program, &mut scope, Expr::Match(local(param), arms));
    let body = copy::close(program, scope, result);
    program.replace_body(id, body);
}

/// `body` where its parameter is the case `choice` takes it to be, with what each definition
/// it asks of that does for it written in place of the call.
fn decided(
    program: &mut Program,
    recognised: &Recognised,
    body: Body,
    Choice { arity, param, ctor }: Choice,
) -> Body {
    let mut scope = Scope::at(arity);
    let nothing = program.terms.store_atoms(std::iter::empty());
    let known = copy::push(program, &mut scope, Expr::Con(ctor, nothing));
    let mut locals: Vec<_> = (0..arity).map(local).collect();
    locals[param] = known;
    let mut written = |program: &mut Program, scope: &mut Scope, _, expr| {
        let Expr::Call(callee, args) = expr else {
            return expr;
        };
        let args = program.atoms(args).to_vec();
        match chosen_by(program, recognised, callee) {
            Some(at) if args[at] == known => {
                let arm = taken(program, callee, ctor);
                Expr::Atom(copy::into(program, arm, args, scope, None))
            }
            _ => expr,
        }
    };
    let result = copy::into(program, body, locals, &mut scope, Some(&mut written));
    copy::close(program, scope, result)
}

/// What `id`, which does nothing but match on a case, does for `ctor`.
fn taken(program: &Program, id: FnId, ctor: CtorId) -> Body {
    let body = program.function(id).body().expect("a match is a body");
    let top = top_match(program, body).expect("it does nothing but match");
    let arms = program.arms(top.arms);
    let arm = arms.iter().find(|arm| arm.ctor == ctor);
    arm.expect("a match has an arm for each case").body
}

fn local(at: usize) -> Atom {
    Atom(Local::at(at))
}
