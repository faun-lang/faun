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
    all(program, body, origins, &mut |expr, origins, _| {
        visit_one(expr, origins);
        true
    });
}

/// Check each expression in scope until one fails. The last argument says
/// whether the expression is the result of its body or arm.
pub(super) fn all(
    program: &Program,
    body: Body,
    origins: &mut Vec<Origin>,
    check: &mut impl FnMut(ExprId, &[Origin], bool) -> bool,
) -> bool {
    let outer = origins.len();
    let holds = program.expressions(body).all(|expr| {
        if !check(expr, origins, expr == body.tail) {
            return false;
        }
        if let Expr::Match(_, arms) = program.expr(expr) {
            let level = origins.len();
            for arm in program.arms(arms) {
                enter(program, origins, expr, *arm);
                if !all(program, arm.body, origins, check) {
                    return false;
                }
                origins.truncate(level);
            }
        }
        origins.push(Origin::Binding(expr));
        true
    });
    origins.truncate(outer);
    holds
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
    let value = program.expr(expr).constant()?;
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

impl super::calls::Graph {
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
        self.outside(function).all(|caller| {
            if recognised.is_recognised(caller) {
                return false;
            }
            let body = program.function(caller).body().expect("caller has a body");
            all(
                program,
                body,
                &mut parameters(program, caller),
                &mut |expr, origins, _| match program.expr(expr) {
                    Expr::Call(callee, args) if callee == function => {
                        is_empty(program, origins, program.atoms(args)[parameter])
                    }
                    _ => true,
                },
            )
        })
    }
}
