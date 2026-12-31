//! Gives a body to `start_task!(value, work!)`, which a target declares and which only
//! the compiler can tell from a call of `work!`.
//!
//! A program has no functions to store, so each call of `start_task!` in the specialized
//! program is a function of its own. Its body calls the work and passes what that
//! returned to a `start_task!` that takes only that. Barb splits the work at its pauses
//! and puts the returned value in place of the call.
//!
//! This runs before resources are checked, since the work owns the value it is passed.

use crate::Symbol;
use crate::callbacks::Passed;
use crate::context::Context;
use crate::first_order::{self as d, ExprKind};
use crate::hir::{LocalId, Routine};
use crate::specialize::{FunctionKey, Instance, Pattern, Signature};

/// The routine that starts a task, as a target declares it.
pub(crate) const START: &str = "start_task!";

pub(crate) fn lower(program: &mut d::Program, passed: &Passed, cx: &mut Context) {
    let start = cx.symbols.intern(START);
    let mut last = None;
    for function in &mut program.functions {
        if function.definition.provider() != Some(start) {
            continue;
        }
        let Some([work]) = passed.get(&function.key).map(Vec::as_slice) else {
            continue;
        };
        let last = last.get_or_insert_with(|| taking_a_step(start, function));
        function.definition = calling(work, function, last);
    }
    program.functions.extend(last);
}

/// The `start_task!` that takes only what the work of `function` returned.
fn taking_a_step(start: Symbol, function: &d::Function) -> d::Function {
    let step = function.key.signature.result;
    d::Function {
        key: FunctionKey {
            name: start,
            signature: Signature {
                parameters: vec![step],
                result: step,
            },
            instance: Instance::Written,
        },
        site: function.site,
        captured: 0,
        definition: d::Definition::External(Routine::plain(start)),
    }
}

/// A body for `function`, which passes what the work returns to `last`.
fn calling(work: &FunctionKey, function: &d::Function, last: &d::Function) -> d::Definition {
    let site = function.site;
    let expr = |kind, ty| d::Expr {
        module: site.module,
        span: site.span,
        ty,
        kind,
    };
    let Signature { parameters, result } = &function.key.signature;
    let locals = (0..).map(LocalId).take(parameters.len());
    let arguments = locals.clone().zip(parameters);
    let mut arguments: Vec<_> = arguments
        .map(|(local, &ty)| expr(ExprKind::Local(local), ty))
        .collect();
    // What the work captured comes after the value here, and before it there.
    arguments.rotate_left(1);
    let worked = expr(ExprKind::DirectCall(work.clone(), arguments), *result);
    let passed_on = ExprKind::DirectCall(last.key.clone(), vec![worked]);
    d::Definition::Body(vec![d::Clause {
        patterns: locals.map(Pattern::Bind).collect(),
        parameters_span: site.span,
        effects: Vec::new(),
        guard: None,
        body: d::Body {
            bindings: Vec::new(),
            result: expr(passed_on, *result),
        },
    }])
}
