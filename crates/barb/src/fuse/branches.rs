//! Feed each constructor to all the structural folds of a private tree.
//! The worker returns their results together. Fields sharing a child also
//! share its results.

mod countdown;

use super::together::projection;
use super::{Atom, Body, Expr, ExprId, FnId, HashMap, Local, Program, Recognised, copy, walk};
use crate::{ConstId, CtorId, InlineLimits, Range, TreeRole, inline, normalize, tree};

pub(crate) fn fuse(p: &mut Program) {
    rewrite(p, InlineLimits::for_program(p).max_callee);
}

pub(crate) fn compact(p: &mut Program) {
    rewrite(p, 0);
}

fn rewrite(p: &mut Program, expansion: usize) {
    let known = p.recognised().clone();
    let limits = InlineLimits::for_program(p);
    let builds: Vec<_> = p
        .function_ids()
        .map(|id| !known.is_recognised(id) && producer(p, &known, id, limits.per_function))
        .collect();
    if !builds.contains(&true) {
        return;
    }
    let mut sites = Vec::new();
    let mut originals = Vec::new();
    for caller in p.function_ids() {
        let Some(body) = candidate(p, &known, &builds, caller) else {
            continue;
        };
        let scan = Scan::find(p, &builds, caller, expansion);
        if scan.loops.is_empty() {
            sites.extend(scan.sites);
        } else {
            originals.push((caller, body));
            countdown::expand(p, caller, body, scan.loops);
        }
    }
    let expanded = originals.iter().map(|&(id, _)| id).collect::<Vec<_>>();
    normalize::resimplify(p, &expanded);
    for id in expanded {
        sites.extend(Scan::find(p, &builds, id, 0).sites);
    }
    let changed = apply(p, sites.into_iter().flatten(), &known, limits);
    for (id, body) in originals {
        if changed.binary_search(&id).is_err() {
            p.replace_body(id, body);
        }
    }
    normalize::resimplify(p, &changed);
}

fn candidate(p: &Program, known: &Recognised, builds: &[bool], id: FnId) -> Option<Body> {
    if known.is_recognised(id) || builds[id.index()] {
        return None;
    }
    let body = p.function(id).body()?;
    walk::within(p, body)
        .any(|e| matches!(p.expr(e), Expr::Call(f, _) if builds[f.index()]))
        .then_some(body)
}

fn apply(
    p: &mut Program,
    sites: impl Iterator<Item = Site>,
    known: &Recognised,
    limits: InlineLimits,
) -> Vec<FnId> {
    let mut workers = HashMap::default();
    let mut changed = Vec::new();
    let mut remaining = limits.total;
    for site in sites {
        if site.uses.is_empty() {
            continue;
        }
        let key = (
            site.build,
            site.uses.iter().map(|u| u.read.clone()).collect::<Vec<_>>(),
        );
        let Some((worker, ctor)) = *workers.entry(key).or_insert_with_key(|(build, reads)| {
            let cost = remaining.min(limits.per_function);
            let result = worker(p, *build, reads, known, cost)?;
            remaining =
                remaining.saturating_sub(inline::cost(p, p.function(result.0).body().unwrap()));
            changed.push(result.0);
            Some(result)
        }) else {
            continue;
        };
        p.write(site.start, Expr::Call(worker, site.args));
        for (i, u) in site.uses.iter().enumerate() {
            let term = ctor.map_or(Expr::Atom(site.value), |c| {
                projection(p, u.level, site.value, c, i)
            });
            p.write(u.end, term);
        }
        changed.push(site.caller);
    }
    changed.sort_unstable();
    changed.dedup();
    changed
}

fn worker(
    p: &mut Program,
    build: FnId,
    reads: &[Read],
    known: &Recognised,
    limit: usize,
) -> Option<(FnId, Option<CtorId>)> {
    let body = p.function(build).body()?;
    let mut budget = limit.checked_sub(inline::cost(p, body))?;
    let mut tails = Vec::new();
    nodes(p, build, body, p.params(build).len(), &[], &mut tails)?;
    let mut arms = Vec::new();
    // A builder may choose the same constructor at several exits.
    for read in reads {
        let cost = inline::cost(p, p.function(read.id).body()?);
        budget = budget.checked_sub(cost.checked_mul(tails.len())?)?;
        arms.push(reader(p, known, read.id)?);
    }
    Some(make(p, build, reads, &arms, &tails))
}

#[derive(Clone, Hash, Eq, PartialEq)]
struct Read {
    id: FnId,
    args: Vec<ConstId>,
}

struct Use {
    read: Read,
    end: ExprId,
    level: usize,
}

struct Site {
    caller: FnId,
    start: ExprId,
    build: FnId,
    args: Range,
    value: Atom,
    uses: Vec<Use>,
}

#[derive(Clone, Copy)]
enum Binding {
    Other,
    Constant(ConstId),
    Tree(usize),
}

struct Scan<'a> {
    builds: &'a [bool],
    caller: FnId,
    sites: Vec<Option<Site>>,
    loops: HashMap<ExprId, countdown::Countdown>,
    budget: usize,
}

impl<'a> Scan<'a> {
    fn find(p: &Program, builds: &'a [bool], caller: FnId, budget: usize) -> Self {
        let mut scan = Self {
            builds,
            caller,
            sites: Vec::new(),
            loops: HashMap::default(),
            budget,
        };
        let mut scope = vec![Binding::Other; p.params(caller).len()];
        scan.body(p, p.function(caller).body().unwrap(), &mut scope);
        scan
    }

    fn body(&mut self, p: &Program, body: Body, scope: &mut Vec<Binding>) {
        let base = scope.len();
        let bindings = p.bindings(body.bindings);
        for &start in bindings.iter().chain([&body.tail]) {
            self.record(p, start, scope);
            let level = scope.len();
            let binding = match p.expr(start) {
                Expr::Match(_, arms) => {
                    for arm in p.arms(arms) {
                        scope.resize(level + p.fields(arm.ctor).len(), Binding::Other);
                        self.body(p, arm.body, scope);
                        scope.truncate(level);
                    }
                    Binding::Other
                }
                Expr::Call(build, args) if self.builds[build.index()] && start != body.tail => {
                    let value = Atom(Local::at(level));
                    self.sites.push(Some(Site {
                        caller: self.caller,
                        start,
                        build,
                        args,
                        value,
                        uses: Vec::new(),
                    }));
                    Binding::Tree(self.sites.len() - 1)
                }
                Expr::Static(c) => Binding::Constant(c),
                _ => Binding::Other,
            };
            scope.push(binding);
        }
        scope.truncate(base);
    }

    fn record(&mut self, p: &Program, start: ExprId, scope: &[Binding]) {
        if self.budget > 0
            && let Some(loop_) = countdown::Countdown::read(p, start, scope)
            && let Some(left) = self.budget.checked_sub(loop_.cost(p))
        {
            self.loops.insert(start, loop_);
            self.budget = left;
            return;
        }
        for a in walk::operands(p, start) {
            if let Binding::Tree(i) = scope[a.0.index()]
                && let Some(site) = &mut self.sites[i]
            {
                if let Some(u) = read(p, start, scope, site.value) {
                    site.uses.push(u);
                } else {
                    self.sites[i] = None;
                }
            }
        }
    }
}

fn read(p: &Program, end: ExprId, scope: &[Binding], value: Atom) -> Option<Use> {
    let Expr::Call(id, args) = p.expr(end) else {
        return None;
    };
    let (first, rest) = p.atoms(args).split_first()?;
    if *first != value {
        return None;
    }
    let args = rest
        .iter()
        .map(|a| match scope[a.0.index()] {
            Binding::Constant(c) => Some(c),
            _ => None,
        })
        .collect::<Option<_>>()?;
    Some(Use {
        read: Read { id, args },
        end,
        level: scope.len(),
    })
}

fn producer(p: &Program, known: &Recognised, id: FnId, limit: usize) -> bool {
    let ty = p.function(id).result;
    if !p.branches(ty) {
        return false;
    }
    let Some(body) = p.function(id).body() else {
        return false;
    };
    inline::cost(p, body) <= limit && tree::role(p, known, id) == TreeRole::Builder
}

// Follow constructor results through the alternatives that choose them.
// Only the result constructor may see a recursive answer. Every child
// comes from this builder, even when two fields share a child.
fn nodes(
    p: &Program,
    id: FnId,
    body: Body,
    base: usize,
    inherited: &[Atom],
    tails: &mut Vec<ExprId>,
) -> Option<()> {
    let ty = p.function(id).result;
    let bindings = p.bindings(body.bindings);
    let mut children = inherited.to_vec();
    for (i, &binding) in bindings.iter().enumerate() {
        if matches!(p.expr(binding), Expr::Call(f, _) if f == id) {
            children.push(Atom(Local::at(base + i)));
        } else if walk::nested(p, [binding]).any(|e| {
            matches!(p.expr(e), Expr::Call(f, _) if f == id)
                || walk::operands(p, e).any(|a| children.contains(&a))
        }) {
            return None;
        }
    }
    match p.expr(body.tail) {
        Expr::Match(on, arms) if !children.contains(&on) => {
            for arm in p.arms(arms) {
                let level = base + bindings.len() + p.fields(arm.ctor).len();
                nodes(p, id, arm.body, level, &children, tails)?;
            }
        }
        Expr::Static(_) if children.is_empty() => tails.push(body.tail),
        Expr::Con(c, args)
            if p.fields(c)
                .iter()
                .zip(p.atoms(args))
                .all(|(&t, a)| (t == ty) == children.contains(a)) =>
        {
            tails.push(body.tail);
        }
        _ => return None,
    }
    Some(())
}

// A fold may run earlier, including before effects. It must terminate on
// every finite input. Allow direct descent and total arithmetic only.
fn reader(p: &Program, known: &Recognised, id: FnId) -> Option<Range> {
    let body = p.function(id).body()?;
    let input = walk::top_match(p, body)?;
    if input.subject != 0 || known.is_recognised(id) || tree::role(p, known, id) != TreeRole::Reader
    {
        return None;
    }
    for arm in p.arms(input.arms) {
        reads_children(p, known, id, *arm)?;
    }
    Some(input.arms)
}

fn reads_children(p: &Program, known: &Recognised, id: FnId, arm: crate::Arm) -> Option<()> {
    let ty = p.params(id)[0];
    let fields = p.fields(arm.ctor);
    let child = |a: Atom| {
        a.0.index()
            .checked_sub(p.params(id).len())
            .and_then(|i| fields.get(i))
            == Some(&ty)
    };
    let mut remaining = fields.iter().filter(|&&t| t == ty).count();
    for expr in walk::within(p, arm.body) {
        match p.expr(expr) {
            Expr::Call(f, args) if f == id && child(p.atoms(args)[0]) => {
                if !p.atoms(args)[1..]
                    .iter()
                    .enumerate()
                    .all(|(i, a)| a.0.index() == i + 1)
                {
                    return None;
                }
                let level = p.atoms(args)[0].0.index();
                if walk::reads(p, walk::within(p, arm.body), level) != 1 {
                    return None;
                }
                remaining -= 1;
                continue;
            }
            Expr::Call(f, _) if known.operations[f.index()].is_none() => return None,
            // A scalar choice can combine the answers. A recursive
            // call under that choice could skip a subtree.
            Expr::Match(_, arms)
                if arms.is_empty() || p.arms(arms).iter().any(|a| walk::calls(p, a.body, id)) =>
            {
                return None;
            }
            _ => {}
        }
        if walk::operands(p, expr).any(|a| a.0.index() == 0 || child(a)) {
            return None;
        }
    }
    (remaining == 0).then_some(())
}

fn make(
    p: &mut Program,
    build: FnId,
    reads: &[Read],
    arms: &[Range],
    tails: &[ExprId],
) -> (FnId, Option<CtorId>) {
    let params = p.params(build).to_vec();
    let results: Vec<_> = reads.iter().map(|r| p.function(r.id).result).collect();
    let (result, ctor) = if results.len() == 1 {
        (results[0], None)
    } else {
        let ty = p.declare_type("Together");
        p.define_type(ty, &[crate::constructor("Together", &results)]);
        (ty, Some(p.ctor_at(ty, 0)))
    };
    let name = format!(
        "{}+{}",
        p.name(p.function(build).name),
        p.name(p.function(reads[0].id).name)
    );
    let worker = p.declare(&name, &params, result);
    let body = p.function(build).body().unwrap();
    let locals = (0..params.len()).map(|i| Atom(Local::at(i))).collect();
    let result = copy::body(
        p,
        body,
        locals,
        params.len(),
        Some(&mut |p, scope, id, term| match term {
            Expr::Call(f, args) if f == build => Expr::Call(worker, args),
            _ if tails.contains(&id) => {
                let mut results = Vec::new();
                for (i, (read, &arms)) in reads.iter().zip(arms).enumerate() {
                    results.push(read.step(p, scope, term, arms, ctor.map(|c| (c, i))));
                }
                ctor.map_or(Expr::Atom(results[0]), |c| {
                    Expr::Con(c, p.terms.store_atoms(results.into_iter()))
                })
            }
            _ => term,
        }),
    );
    p.replace_body(worker, result);
    (worker, ctor)
}

impl Read {
    fn step(
        &self,
        p: &mut Program,
        scope: &mut copy::Scope,
        term: Expr,
        arms: Range,
        field: Option<(CtorId, usize)>,
    ) -> Atom {
        let mut locals = vec![super::UNREAD];
        locals.extend(
            self.args
                .iter()
                .map(|&c| copy::push(p, scope, Expr::Static(c))),
        );
        let Expr::Con(c, args) = term else {
            locals[0] = copy::push(p, scope, term);
            let args = p.terms.store_atoms(locals.into_iter());
            return copy::push(p, scope, Expr::Call(self.id, args));
        };
        let body = p.arms(arms).iter().find(|a| a.ctor == c).unwrap().body;
        locals.extend_from_slice(p.atoms(args));
        copy::into(
            p,
            body,
            locals,
            scope,
            Some(&mut |p, scope, _, expr| match expr {
                Expr::Call(f, args) if f == self.id => {
                    let child = p.atoms(args)[0];
                    field.map_or(Expr::Atom(child), |(ctor, i)| {
                        projection(p, scope.level, child, ctor, i)
                    })
                }
                _ => expr,
            }),
        )
    }
}
