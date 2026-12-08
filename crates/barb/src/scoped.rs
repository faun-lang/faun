//! Reading terms with what wrote each local in scope.
//!
//! A pass asking what a local read somewhere holds, a field of which match
//! or the result of which binding, reads a body through [`visit`], which
//! keeps the origin of every local in scope as it goes.

use super::facts::Recognised;
use super::{Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range};

/// Where a local in scope came from.
#[derive(Clone, Copy)]
pub(super) enum Origin {
    Parameter,
    Binding(ExprId),
    Field {
        matched: ExprId,
        ctor: CtorId,
        at: usize,
    },
}

/// The origins of the parameters of `id`: what [`visit`] starts from.
pub(super) fn parameters(program: &Program, id: FnId) -> Vec<Origin> {
    vec![Origin::Parameter; program.params(id).len()]
}

/// Calls `visit` with every expression of `body`, each match before its
/// arms, and the origin of every local in scope there.
pub(super) fn visit(
    program: &Program,
    body: Body,
    origins: &mut Vec<Origin>,
    visit_one: &mut impl FnMut(ExprId, &[Origin]),
) {
    let outer = origins.len();
    let bindings = program.bindings(body.bindings);
    for &expr in bindings.iter().chain([&body.tail]) {
        visit_one(expr, origins);
        if let Expr::Match(_, arms) = program.expr(expr) {
            let level = origins.len();
            for arm in program.arms(arms) {
                let fields = program.fields(arm.ctor).len();
                origins.extend((0..fields).map(|at| Origin::Field {
                    matched: expr,
                    ctor: arm.ctor,
                    at,
                }));
                visit(program, arm.body, origins, visit_one);
                origins.truncate(level);
            }
        }
        origins.push(Origin::Binding(expr));
    }
    origins.truncate(outer);
}

/// Whether `atom` is bound to a constructor with no fields: an empty
/// sequence, where it is one.
pub(super) fn is_empty(program: &Program, origins: &[Origin], atom: Atom) -> bool {
    let Origin::Binding(wrote) = origins[atom.0.index()] else {
        return false;
    };
    match program.expr(wrote) {
        Expr::Con(ctor, _) => program.fields(ctor).is_empty(),
        Expr::Static(value) => program
            .fields(program.constant(value).constructor())
            .is_empty(),
        Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => false,
    }
}

/// Whether an arm of `arms`, the arms of a match that takes level `level`,
/// reads a field of what was matched.
pub(super) fn reads_field(program: &Program, arms: Range, level: usize) -> bool {
    program.arms(arms).iter().any(|arm| {
        let fields = program.fields(arm.ctor).len();
        (level..level + fields).any(|field| {
            let within = super::walk::within(program, arm.body);
            super::walk::reads(program, within, field) > 0
        })
    })
}

/// An accumulator: a parameter a definition passes itself changed.
#[derive(Clone, Copy)]
pub(super) struct Started {
    pub function: FnId,
    pub parameter: usize,
}

impl Started {
    /// Whether every other definition calling the function passes an empty
    /// sequence for the parameter. A function a recognized operation calls
    /// is how that operation is written, and counts as started otherwise.
    pub(super) fn always_empty(self, program: &Program, recognised: &Recognised) -> bool {
        let callers = program.function_ids().filter(|&id| id != self.function);
        callers.into_iter().all(|caller| {
            let Some(body) = program.function(caller).body() else {
                return true;
            };
            let mut holds = !(recognised.is_recognised(caller)
                && super::walk::calls(program, body, self.function));
            visit(
                program,
                body,
                &mut parameters(program, caller),
                &mut |expr, origins| {
                    if let Expr::Call(callee, args) = program.expr(expr)
                        && callee == self.function
                    {
                        holds &= is_empty(program, origins, program.atoms(args)[self.parameter]);
                    }
                },
            );
            holds
        })
    }
}
