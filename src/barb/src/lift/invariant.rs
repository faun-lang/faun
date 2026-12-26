//! Select directly from a fixed list, or save the result of a repeated pure call.
//!
//! The first iteration still makes the call where it was, and passes the result
//! to the remaining iterations if it reaches the recursive call. A loop that
//! ends at once therefore does no extra work. The order of effects is also the
//! same, even if the pure call never returns.

use super::lookup::Lookup;
use super::periodic::Window;
use crate::partial::{self, Level};
use crate::pure::Pure;
use crate::recognised::Recognised;
use crate::{Arm, Atom, Body, Expr, ExprId, FnId, Program, TypeId, inline, walk};

pub(crate) fn lift(program: &mut Program) {
    let recognised = program.recognised();
    let graph = program.graph();
    let pure = Pure::of(program);
    let mut walks = graph.recursive();
    for id in program.function_ids() {
        walks[id.index()] &= !recognised.is_recognised(id);
    }
    let limit = inline::InlineLimits::for_program(program).max_callee;
    for id in program.function_ids() {
        if walks[id.index()]
            && let Some(body) = program.function(id).body()
            && inline::cost(program, body) <= limit
            && let Some(plan) = Plan::find(program, id, body, &pure, &walks, &recognised)
        {
            match plan {
                Plan::Save(saved) => saved.window.apply(program, id, body, saved.result),
                Plan::Lookup(lookup) => {
                    let next = lookup.apply(program, body);
                    program.replace_body(id, next);
                }
            }
        }
    }
}

enum Plan {
    Save(Saved),
    Lookup(Lookup),
}

struct Saved {
    binding: usize,
    result: TypeId,
    window: Window,
}

impl Plan {
    fn find(
        program: &Program,
        id: FnId,
        body: Body,
        pure: &Pure,
        walks: &[bool],
        known: &Recognised,
    ) -> Option<Self> {
        let input = walk::top_match(program, body)?;
        let arms = program.arms(input.arms);
        let [back] = *crate::flow::calls_of(program, body, id).as_slice() else {
            return None;
        };
        let path = tail_path(program, back, arms)?;
        let (_, args) = program.expr(back).call()?;
        let args = program.atoms(args);
        let base = args.len() + program.fields(path.first()?.ctor).len();
        if !(args.len()..base).contains(&args[input.subject].0.index()) {
            return None;
        }
        let mut levels = Level::parameters(args.len(), |i| args[i] == Atom::at(i));
        let plan = Self::candidate(program, pure, &mut levels, &path, walks, back, known)?;
        let site = match &plan {
            Self::Save(saved) => saved.window.call,
            Self::Lookup(lookup) => lookup.site,
        };
        walk::unique(program, body, site).then_some(plan)
    }

    fn candidate(
        program: &Program,
        pure: &Pure,
        levels: &mut Vec<Level>,
        path: &[Arm],
        walks: &[bool],
        back: ExprId,
        known: &Recognised,
    ) -> Option<Self> {
        let mut plan = None;
        let mut lookup = None;
        // Only one result is saved. Later calls are preferred, because the last
        // of a chain can be a reduction whose intermediate list can then be
        // freed.
        for &arm in path {
            levels.extend(program.fields(arm.ctor).iter().map(|_| Level::Open));
            let base = levels.len();
            for &expr in program.bindings(arm.body.bindings) {
                if lookup.is_none() && plan.is_none() {
                    lookup = Lookup::find(program, known, arm.body, base, levels, expr);
                }
                let binding = levels.len();
                let level = partial::closed(program, pure, expr, levels);
                levels.push(level);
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
                plan = Some(Saved {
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
                saved.project(program, levels, arm);
            }
        }
        // Keep the savings from a nested loop even when it computes a list item.
        plan.map(Self::Save).or_else(|| lookup.map(Self::Lookup))
    }
}

impl Saved {
    fn project(&mut self, program: &Program, levels: &[Level], arm: Arm) {
        // If the result is only read to compute another value, as in
        // `last().ok_or(default)`, save that value instead.
        if let Expr::Match(on, arms) = program.expr(arm.body.tail)
            && let [only] = program.arms(arms)
            && on.0.index() > self.binding
            && let Level::Closed { expr, .. } = levels[on.0.index()]
            && matches!(program.expr(expr), Expr::Match(..))
            && walk::reads(program, walk::within(program, only.body), self.binding) == 0
        {
            self.window.call = expr;
            self.binding = on.0.index();
            self.result = program.ctor(only.ctor).owner;
        }
    }
}

// Only the bindings along this path dominate the recursive call.
fn tail_path(program: &Program, back: ExprId, arms: &[Arm]) -> Option<Vec<Arm>> {
    let mut path = Vec::new();
    let mut choices = arms;
    loop {
        let arm = choices
            .iter()
            .find(|arm| walk::within(program, arm.body).any(|e| e == back))?;
        path.push(*arm);
        if arm.body.tail == back {
            return Some(path);
        }
        let (_, nested) = program.expr(arm.body.tail).matched()?;
        choices = program.arms(nested);
    }
}
