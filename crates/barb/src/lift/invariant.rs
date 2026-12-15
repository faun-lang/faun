//! Keep the first iteration in place. Only a step that reaches its tail
//! call passes an invariant result to the remaining iterations. This keeps
//! the empty path and the order of effects even if a pure call diverges.

use super::{Analysis, Level};
use crate::copy::{self, Scope};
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
        let (step, path, args) = tail_path(program, id, arms)?;
        let base = args.len() + program.fields(arms[step].ctor).len();
        if !(args.len()..base).contains(&args[input.subject].0.index()) {
            return None;
        }
        let mut analysis = Analysis::new(pure, args.len(), |at| args[at] == local(at));
        let mut plan = None;
        // Carry at most one result. Prefer the last traversal in a chain
        // so a reduction can release its intermediate collection.
        for arm in path {
            analysis
                .levels
                .extend(program.fields(arm.ctor).iter().map(|_| Level::Open));
            for &expr in program.bindings(arm.body.bindings) {
                let binding = analysis.levels.len();
                let level = if matches!(program.expr(expr), Expr::Match(..)) {
                    closed_match(program, &analysis, expr)
                } else {
                    analysis.closed(program, expr)
                };
                analysis.levels.push(level);
                if !matches!(level, Level::Closed { given: true, .. }) {
                    continue;
                }
                let result = match program.expr(expr) {
                    Expr::Call(f, _) if f != id && walks[f.index()] => program.function(f).result,
                    _ => continue,
                };
                plan = Some(Self {
                    input,
                    step,
                    binding,
                    result,
                });
            }
            if let Some(saved) = &mut plan {
                saved.project(program, &analysis, arm);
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
            && matches!(
                analysis.levels[on.0.index()],
                Level::Closed { given: true, expr, .. } if matches!(program.expr(expr), Expr::Match(..))
            )
            && walk::reads(program, walk::within(program, only.body), self.binding) == 0
        {
            self.binding = on.0.index();
            self.result = program.ctor(only.ctor).owner;
        }
    }

    fn apply(&self, program: &mut Program, id: FnId) -> FnId {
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
                entry[i].body = self.first(program, worker, arm.body);
                arm.body = self.remaining(program, worker, arm.body, locals);
            } else {
                arm.body = copy::body(program, arm.body, locals, n + 1 + fields, None);
            }
        }
        self.define(program, worker, &arms);
        self.define(program, id, &entry);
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
        let (_, _, next) = tail_path(p, entry, p.arms(self.input.arms))?;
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

    fn first(&self, program: &mut Program, worker: FnId, mut body: Body) -> Body {
        body.tail = if let Expr::Match(on, arms) = program.expr(body.tail) {
            let mut arm = program.arms(arms)[0];
            arm.body = self.first(program, worker, arm.body);
            let arms = program.terms.store_arms(&[arm]);
            program.terms.push(Expr::Match(on, arms))
        } else {
            let args = arguments(program, body).to_vec();
            call(program, worker, args, local(self.binding))
        };
        body
    }

    fn remaining(
        &self,
        program: &mut Program,
        worker: FnId,
        body: Body,
        mut locals: Vec<Atom>,
    ) -> Body {
        let saved = local(program.params(worker).len() - 1);
        let mut scope = Scope::at(locals.len() + usize::from(locals.len() <= self.binding));
        for expr in program.bindings(body.bindings).to_vec() {
            let value = if locals.len() == self.binding {
                saved
            } else {
                copy::expr(program, expr, &locals, &mut scope, None)
            };
            locals.push(value);
        }
        if let Expr::Match(on, arms) = program.expr(body.tail) {
            let mut arm = program.arms(arms)[0];
            let on = locals[on.0.index()];
            locals.extend((0..program.fields(arm.ctor).len()).map(|i| local(scope.level + i)));
            arm.body = self.remaining(program, worker, arm.body, locals);
            let arms = program.terms.store_arms(&[arm]);
            let tail = program.terms.push(Expr::Match(on, arms));
            return program.terms.store_body(&scope.bindings, tail);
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

fn tail_path<'a>(
    program: &'a Program,
    id: FnId,
    arms: &[Arm],
) -> Option<(usize, Vec<Arm>, &'a [Atom])> {
    // Destructuring a product does not choose between paths. Follow
    // these matches to the call that supplies the next iteration.
    arms.iter().enumerate().find_map(|(step, arm)| {
        let mut path = vec![*arm];
        let mut body = arm.body;
        while let Expr::Match(_, arms) = program.expr(body.tail) {
            let [only] = program.arms(arms) else {
                return None;
            };
            path.push(*only);
            body = only.body;
        }
        let Expr::Call(f, args) = program.expr(body.tail) else {
            return None;
        };
        (f == id).then(|| (step, path, program.atoms(args)))
    })
}
