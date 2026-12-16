//! Keep the first iteration in place. Only a step that reaches its tail
//! call passes an invariant result to the remaining iterations. This keeps
//! the empty path and the order of effects even if a pure call diverges.

use super::periodic::Window;
use super::{Analysis, Level};
use crate::fuse::Saved;
use crate::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, TypeId, calls, inline, parameter, walk,
};
use rustc_hash::FxHashMap;

pub(crate) fn lift(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = calls::pure(program, &recognised);
    let mut walks = calls::recursive(program);
    for id in program.function_ids() {
        walks[id.index()] &= !recognised.is_recognised(id);
    }
    let mut readers = FxHashMap::default();
    let limit = inline::InlineLimits::for_program(program).max_callee;
    for id in program.function_ids() {
        if walks[id.index()]
            && let Some(body) = program.function(id).body()
            && let Some(plan) = Plan::find(program, id, body, &pure, &walks)
            && inline::cost(program, body) <= limit
        {
            let worker = plan.apply(program, id);
            if let Some(reader) = plan.reader(program, id, worker) {
                readers.insert(id, reader);
            }
        }
    }
    if !readers.is_empty() {
        crate::fuse::saved(program, &readers);
    }
}

struct Plan {
    input: walk::TopMatch,
    step: usize,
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
        let plan = Self::candidate(program, &mut analysis, &path, walks, input, step, back)?;
        (walk::within(program, body)
            .filter(|&e| e == plan.window.call)
            .count()
            == 1)
            .then_some(plan)
    }

    fn candidate(
        program: &Program,
        analysis: &mut Analysis<'_>,
        path: &[Arm],
        walks: &[bool],
        input: walk::TopMatch,
        step: usize,
        back: ExprId,
    ) -> Option<Self> {
        let mut plan = None;
        // Carry at most one result. Prefer the last traversal in a chain
        // so a reduction can release its intermediate collection.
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
                // A fresh constant list can be the destination of an
                // in-place update. Saving it would force a copy each time.
                if !given && crate::sequence::sequence(program, result).is_some() {
                    continue;
                }
                plan = Some(Self {
                    input,
                    step,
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
        // A projection (for instance last().ok_or(default)) can
        // consume the walk. Keep the projected value across rounds.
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

    fn apply(&self, program: &mut Program, id: FnId) -> FnId {
        let n = program.params(id).len();
        let worker = program.declare_variant(id, "invariant", |params| {
            params.push(parameter("saved".to_owned(), self.result));
        });
        let body = program.function(id).body().expect("loop body");
        let entry = self.window.copy(program, body, worker, 0, n);
        let remaining = self.window.copy(program, body, worker, 1, n);
        program.replace_body(worker, remaining);
        program.replace_body(id, entry);
        worker
    }

    fn reader(&self, p: &Program, entry: FnId, worker: FnId) -> Option<Saved> {
        let step = p.arms(self.input.arms)[self.step];
        let base = p.params(entry).len() + p.fields(step.ctor).len();
        let binding = walk::bound(p, step.body, base, self.binding)?;
        let Expr::Call(fold, args) = p.expr(binding) else {
            return None;
        };
        let (&list, rest) = p.atoms(args).split_first()?;
        let at = list.0.index();
        let ty = *p.params(entry).get(at)?;
        let empty = crate::sequence::sequence(p, ty)?.empty;
        let (_, path) = tail_path(p, self.window.back, p.arms(self.input.arms))?;
        let next = arguments(p, path.last()?.body);
        // The worker only hands this list back to itself. Its first call
        // can take an empty list once the caller supplies the answer.
        if next[at] != list || walk::reads(p, walk::within(p, p.function(worker).body()?), at) != 1
        {
            return None;
        }
        let seeds = rest
            .iter()
            .map(|x| {
                let Expr::Static(k) = p.expr(walk::bound(p, step.body, base, x.0.index())?) else {
                    return None;
                };
                Some(k)
            })
            .collect::<Option<_>>()?;
        Some(Saved {
            worker,
            list: at,
            empty,
            fold,
            seeds,
            subject: self.input.subject,
            step: step.ctor,
        })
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

// A single recursive edge can sit behind guards. The other arms
// still run in the worker and can leave the loop at any iteration.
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
