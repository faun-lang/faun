//! Compute a pure call once if a loop repeats it with the same arguments.
//!
//! The first iteration still makes the call where it was, and passes the result
//! to the remaining iterations if it reaches the recursive call. A loop that
//! ends at once therefore does no extra work. The order of effects is also the
//! same, even if the pure call never returns.

use super::periodic::Window;
use super::{Analysis, Level};
use crate::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, TypeId, inline, walk};

pub(crate) fn lift(program: &mut Program) {
    let recognised = program.recognised().clone();
    let graph = program.graph();
    let pure = graph.pure(program, &recognised);
    let mut walks = graph.recursive();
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
            plan.window.apply(program, id, body, plan.result);
        }
    }
}

struct Plan {
    binding: usize,
    result: TypeId,
    window: Window,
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
        let [back] = *crate::flow::calls_of(program, body, id).as_slice() else {
            return None;
        };
        let (step, path) = tail_path(program, back, arms)?;
        let args = arguments(program, path.last()?.body);
        let base = args.len() + program.fields(arms[step].ctor).len();
        if !(args.len()..base).contains(&args[input.subject].0.index()) {
            return None;
        }
        let mut analysis = Analysis::new(pure, args.len(), |at| args[at] == local(at));
        let plan = Self::candidate(program, &mut analysis, &path, walks, back)?;
        plan.window.is_unique(program, body).then_some(plan)
    }

    fn candidate(
        program: &Program,
        analysis: &mut Analysis<'_>,
        path: &[Arm],
        walks: &[bool],
        back: ExprId,
    ) -> Option<Self> {
        let mut plan = None;
        // Only one result is saved. Later calls are preferred, because the last
        // of a chain can be a reduction whose intermediate list can then be
        // freed.
        for &arm in path {
            analysis
                .levels
                .extend(program.fields(arm.ctor).iter().map(|_| Level::Open));
            for &expr in program.bindings(arm.body.bindings) {
                let binding = analysis.levels.len();
                let level = if matches!(program.expr(expr), Expr::Match(..)) {
                    closed_match(program, analysis, expr)
                } else {
                    analysis.closed(program, expr)
                };
                analysis.levels.push(level);
                let Level::Closed { given, .. } = level else {
                    continue;
                };
                let result = match program.expr(expr) {
                    Expr::Call(f, _) if walks[f.index()] => program.function(f).result,
                    _ => continue,
                };
                // A list built from constants alone may be updated in place.
                // Saving it would force a copy in each iteration.
                if !given && crate::sequence::sequence(program, result).is_some() {
                    continue;
                }
                plan = Some(Self {
                    binding,
                    result,
                    window: Window {
                        call: expr,
                        back,
                        period: 1,
                    },
                });
            }
            if let Some(saved) = &mut plan {
                saved.project(program, analysis, arm);
            }
        }
        plan
    }

    fn project(&mut self, program: &Program, analysis: &Analysis<'_>, arm: Arm) {
        // If the result is only read to compute another value, as in
        // `last().ok_or(default)`, save that value instead.
        if let Expr::Match(on, arms) = program.expr(arm.body.tail)
            && let [only] = program.arms(arms)
            && on.0.index() > self.binding
            && let Level::Closed { expr, .. } = analysis.levels[on.0.index()]
            && matches!(program.expr(expr), Expr::Match(..))
            && walk::reads(program, walk::within(program, only.body), self.binding) == 0
        {
            self.window.call = expr;
            self.binding = on.0.index();
            self.result = program.ctor(only.ctor).owner;
        }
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

fn closed_match(program: &Program, analysis: &Analysis<'_>, expr: ExprId) -> Level {
    let mut given = false;
    let mut work = false;
    for id in walk::nested(program, [expr]) {
        if let Expr::Call(f, _) = program.expr(id)
            && !analysis.pure[f.index()]
        {
            return Level::Open;
        }
        for atom in walk::operands(program, id) {
            if atom.0.index() < analysis.levels.len()
                && !analysis.all_closed(&[atom], &mut work, &mut given)
            {
                return Level::Open;
            }
        }
    }
    Level::Closed { expr, work, given }
}

// Returns the arms that lead to the recursive call `back`, which must be in
// tail position. Also returns the position of the outermost arm. The other arms
// can still leave the loop in any iteration.
fn tail_path(program: &Program, back: ExprId, arms: &[Arm]) -> Option<(usize, Vec<Arm>)> {
    let mut path = Vec::new();
    let mut choices = arms;
    loop {
        let arm = choices
            .iter()
            .find(|arm| walk::within(program, arm.body).any(|e| e == back))?;
        path.push(*arm);
        if arm.body.tail == back {
            let step = arms.iter().position(|a| a.ctor == path[0].ctor)?;
            return Some((step, path));
        }
        let Expr::Match(_, nested) = program.expr(arm.body.tail) else {
            return None;
        };
        choices = program.arms(nested);
    }
}
