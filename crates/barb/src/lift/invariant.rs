//! Keep the first iteration in place. Only a step that reaches its tail
//! call passes an invariant result to the remaining iterations. This keeps
//! the empty path and the order of effects even if a pure call diverges.

use super::{Analysis, Level};
use crate::copy::{self, Scope};
use crate::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, TypeId, calls, inline, parameter, walk,
};

pub(crate) fn lift(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = calls::pure(program, &recognised);
    let mut walks = calls::recursive(program);
    for id in program.function_ids() {
        walks[id.index()] &= !recognised.is_recognised(id);
    }
    let limit = inline::InlineLimits::for_program(program).max_callee;
    for id in program.function_ids() {
        if walks[id.index()]
            && let Some(body) = program.function(id).body()
            && let Some(plan) = Plan::find(program, id, body, &pure, &walks)
            && inline::cost(program, body) <= limit
        {
            plan.apply(program, id);
        }
    }
}

struct Plan {
    input: walk::TopMatch,
    step: usize,
    binding: usize,
    result: TypeId,
}

impl Plan {
    fn find(
        program: &Program,
        id: FnId,
        body: Body,
        pure: &[bool],
        walks: &[bool],
    ) -> Option<Self> {
        let input = walk::top_match(program, body)?;
        let arms = program.arms(input.arms);
        let step = arms.iter().position(|arm| {
            matches!(program.expr(arm.body.tail),
            Expr::Call(callee, _) if callee == id)
        })?;
        let arm = arms[step];
        let args = arguments(program, arm.body);
        let base = args.len() + program.fields(arm.ctor).len();
        if !(args.len()..base).contains(&args[input.subject].0.index()) {
            return None;
        }
        let mut analysis = Analysis::new(pure, base, |at| args.get(at) == Some(&local(at)));
        let mut plan = None;
        // Carry at most one result. Prefer the last traversal in a chain
        // so a reduction can release its intermediate collection.
        for (binding, &expr) in program.bindings(arm.body.bindings).iter().enumerate() {
            let level = analysis.closed(program, expr);
            analysis.levels.push(level);
            if let Level::Closed { given: true, .. } = level
                && let Expr::Call(f, _) = program.expr(expr)
                && f != id
                && walks[f.index()]
            {
                let result = program.function(f).result;
                plan = Some(Self {
                    input,
                    step,
                    binding,
                    result,
                });
            }
        }
        plan
    }

    fn apply(&self, program: &mut Program, id: FnId) {
        let n = program.params(id).len();
        let worker = program.declare_variant(id, "invariant", |params| {
            params.push(parameter("saved".to_owned(), self.result));
        });
        let mut entry = program.arms(self.input.arms).to_vec();
        let mut arms = entry.clone();
        for (i, arm) in arms.iter_mut().enumerate() {
            let fields = program.fields(arm.ctor).len();
            let locals = (0..n).chain(n + 1..n + 1 + fields).map(local).collect();
            if i == self.step {
                let saved = local(n + fields + self.binding);
                let args = arguments(program, arm.body).to_vec();
                entry[i].body.tail = call(program, worker, args, saved);
                arm.body = self.remaining(program, worker, arm.body, locals);
            } else {
                arm.body = copy::body(program, arm.body, locals, n + 1 + fields, None);
            }
        }
        self.define(program, worker, &arms);
        self.define(program, id, &entry);
    }

    fn remaining(
        &self,
        program: &mut Program,
        worker: FnId,
        body: Body,
        mut locals: Vec<Atom>,
    ) -> Body {
        let saved = local(program.params(worker).len() - 1);
        let mut scope = Scope::at(locals.len() + 1);
        for (at, expr) in program
            .bindings(body.bindings)
            .to_vec()
            .into_iter()
            .enumerate()
        {
            let value = if at == self.binding {
                saved
            } else {
                copy::expr(program, expr, &locals, &mut scope, None)
            };
            locals.push(value);
        }
        let args = arguments(program, body)
            .iter()
            .map(|arg| locals[arg.0.index()])
            .collect();
        let tail = call(program, worker, args, saved);
        program.terms.store_body(&scope.bindings, tail)
    }

    fn define(&self, program: &mut Program, id: FnId, arms: &[Arm]) {
        let arms = program.terms.store_arms(arms);
        let tail = program
            .terms
            .push(Expr::Match(local(self.input.subject), arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
}

fn arguments(program: &Program, body: Body) -> &[Atom] {
    let Expr::Call(_, args) = program.expr(body.tail) else {
        unreachable!()
    };
    program.atoms(args)
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

fn call(program: &mut Program, id: FnId, mut args: Vec<Atom>, saved: Atom) -> ExprId {
    args.push(saved);
    let args = program.terms.store_atoms(args.into_iter());
    program.terms.push(Expr::Call(id, args))
}
