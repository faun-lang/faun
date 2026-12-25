//! Visits expressions together with the origin of every local in scope.
//!
//! A pass can use this to find out which binding a local is the result of, or
//! which match it is a field of.

use super::recognised::Recognised;
use super::{Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Program, Range};

/// The origin of a local.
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

impl Origin {
    /// The expression that the local is the result of, or `None` for a parameter or
    /// a field.
    pub(super) const fn binding(self) -> Option<ExprId> {
        match self {
            Self::Binding(expr) => Some(expr),
            Self::Parameter | Self::Field { .. } => None,
        }
    }
}

/// Returns the origins of the parameters of `id`, with which [`visit`] starts.
pub(super) fn parameters(program: &Program, id: FnId) -> Vec<Origin> {
    vec![Origin::Parameter; program.params(id).len()]
}

/// Calls `visit_one` with every expression of `body` and the origins of the
/// locals in scope there. A match comes before its arms.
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

/// Adds the origins of the fields of `arm`, an arm of the match `matched`.
pub(super) fn enter(program: &Program, origins: &mut Vec<Origin>, matched: ExprId, arm: Arm) {
    let fields = program.fields(arm.ctor).len();
    origins.extend((0..fields).map(|at| Origin::Field {
        matched,
        ctor: arm.ctor,
        at,
    }));
}

/// Returns the number that `expr` is a literal for, if it fits in 64 bits.
pub(super) fn literal(program: &Program, expr: ExprId) -> Option<u64> {
    let Expr::Static(value) = program.expr(expr) else {
        return None;
    };
    let ConstantView::Natural(number) = program.constant(value).view() else {
        return None;
    };
    number.try_u64().ok()
}

/// Returns whether two locals are the same, or are bound to the same constant.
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

/// Returns whether `atom` is bound to a constructor without fields. For a list,
/// this means that it is empty.
pub(super) fn is_empty(program: &Program, origins: &[Origin], atom: Atom) -> bool {
    let Origin::Binding(wrote) = origins[atom.0.index()] else {
        return false;
    };
    program
        .constructor_of(wrote)
        .is_some_and(|ctor| program.fields(ctor).is_empty())
}

/// Returns whether an arm in `arms` reads a field of the matched value. `level`
/// is the level of the match.
pub(super) fn reads_field(program: &Program, arms: Range, level: usize) -> bool {
    program.arms(arms).iter().any(|arm| {
        let fields = program.fields(arm.ctor).len();
        (level..level + fields).any(|field| {
            let within = super::walk::within(program, arm.body);
            super::walk::reads(program, within, field) > 0
        })
    })
}

/// For each function, the functions that call it. A caller is listed once even
/// if it has several calls. This describes the program before a pass rewrites
/// any body.
pub(super) struct Callers(Vec<Vec<FnId>>);

impl Callers {
    pub(super) fn outside(&self, id: FnId) -> impl Iterator<Item = FnId> {
        self.0[id.index()].iter().copied().filter(move |&x| x != id)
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

    /// Returns whether every call from another function passes an empty list
    /// for `parameter`. A recognized caller rules this out, because the target
    /// may compute it without running its body.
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
