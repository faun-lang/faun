//! Reading terms with what wrote each local in scope.
//!
//! A pass asking what a local read somewhere holds, a field of which match
//! or the result of which binding, reads a body through [`visit`], which
//! keeps the origin of every local in scope as it goes.

use super::facts::Recognised;
use super::{Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Program, Range};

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
                enter(program, origins, expr, *arm);
                visit(program, arm.body, origins, visit_one);
                origins.truncate(level);
            }
        }
        origins.push(Origin::Binding(expr));
    }
    origins.truncate(outer);
}

/// Adds the origins of the fields `arm` of the match `matched` binds.
pub(super) fn enter(program: &Program, origins: &mut Vec<Origin>, matched: ExprId, arm: Arm) {
    let fields = program.fields(arm.ctor).len();
    origins.extend((0..fields).map(|at| Origin::Field {
        matched,
        ctor: arm.ctor,
        at,
    }));
}

/// The number `expr` writes out, where it is one that fits.
pub(super) fn literal(program: &Program, expr: ExprId) -> Option<u64> {
    let Expr::Static(value) = program.expr(expr) else {
        return None;
    };
    let ConstantView::Natural(number) = program.constant(value).view() else {
        return None;
    };
    number.try_u64().ok()
}

/// Whether two locals are one, or bound to one constant.
pub(super) fn same(program: &Program, origins: &[Origin], one: Atom, other: Atom) -> bool {
    let constant = |atom: Atom| match origins[atom.0.index()] {
        Origin::Binding(wrote) => match program.expr(wrote) {
            Expr::Static(value) => Some(value),
            _ => None,
        },
        _ => None,
    };
    one == other || constant(one).is_some_and(|one| constant(other) == Some(one))
}

/// Whether `atom` is bound to a constructor with no fields: an empty
/// sequence, where it is one.
pub(super) fn is_empty(program: &Program, origins: &[Origin], atom: Atom) -> bool {
    let Origin::Binding(wrote) = origins[atom.0.index()] else {
        return false;
    };
    program
        .constructor_of(wrote)
        .is_some_and(|ctor| program.fields(ctor).is_empty())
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

/// Direct callers while a pass selects walks, before it rewrites any body.
/// A function occurs at most once per callee, even when several arms call it.
pub(super) struct Callers(Vec<Vec<FnId>>);

impl Callers {
    pub(super) fn outside(&self, id: FnId) -> Option<FnId> {
        let mut ids = self.0[id.index()].iter().copied().filter(|&x| x != id);
        let first = ids.next()?;
        ids.next().is_none().then_some(first)
    }
    pub(super) fn of(program: &Program) -> Self {
        let mut callers = vec![Vec::new(); program.functions().len()];
        for id in program.function_ids() {
            let Some(body) = program.function(id).body() else {
                continue;
            };
            for expr in super::walk::within(program, body) {
                if let Expr::Call(callee, _) = program.expr(expr) {
                    let list = &mut callers[callee.index()];
                    if list.last() != Some(&id) {
                        list.push(id);
                    }
                }
            }
        }
        Self(callers)
    }

    pub(super) fn calls_itself(&self, id: FnId) -> bool {
        self.0[id.index()].contains(&id)
    }

    /// Only outside calls start the accumulator. A recognized caller may
    /// implement its operation without executing the body we see.
    pub(super) fn always_empty(
        &self,
        program: &Program,
        recognised: &Recognised,
        function: FnId,
        parameter: usize,
    ) -> bool {
        self.0[function.index()].iter().all(|&caller| {
            if caller == function {
                return true;
            }
            if recognised.is_recognised(caller) {
                return false;
            }
            let body = program.function(caller).body().expect("caller has a body");
            let mut holds = true;
            visit(
                program,
                body,
                &mut parameters(program, caller),
                &mut |expr, origins| {
                    if let Expr::Call(callee, args) = program.expr(expr)
                        && callee == function
                    {
                        holds &= is_empty(program, origins, program.atoms(args)[parameter]);
                    }
                },
            );
            holds
        })
    }
}
