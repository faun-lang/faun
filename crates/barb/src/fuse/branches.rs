//! Feed each constructor to all the structural folds of a private tree.
//! The worker returns their results together. Fields sharing a child also
//! share its results.

mod carry;
mod countdown;
mod forests;
mod private;
pub(crate) mod transforms;

use super::together::projection;
use super::{Atom, Body, Expr, ExprId, FnId, HashMap, Local, Program, Recognised, copy, walk};
use crate::{ConstId, CtorId, InlineLimits, Range, TreeRole, inline, normalize, tree};

pub(crate) fn fuse(p: &mut Program) {
    rewrite(p, InlineLimits::for_program(p).max_callee);
    forests::fuse(p);
    private::fuse(p);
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
        if let Some(input) = reader(p, known, read.id, UseOfChildren::Always) {
            arms.push(input);
        } else if reads.len() == 1 && !read.args.is_empty() {
            let input = reader(p, known, read.id, UseOfChildren::Carry)?;
            return carry::worker(p, build, read, input, &tails).map(|id| (id, None));
        } else {
            return None;
        }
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
    Group(usize),
}

struct Scan {
    sites: Vec<Option<Site>>,
    loops: HashMap<ExprId, countdown::Countdown>,
    budget: usize,
}

impl Scan {
    fn find(p: &Program, builds: &[bool], caller: FnId, budget: usize) -> Self {
        let mut scan = Self {
            sites: Vec::new(),
            loops: HashMap::default(),
            budget,
        };
        let mut scope = vec![Binding::Other; p.params(caller).len()];
        visit(
            p,
            p.function(caller).body().unwrap(),
            &mut scope,
            &mut |start, scope, body, _| {
                scan.record(p, start, scope);
                if let Expr::Call(build, args) = p.expr(start)
                    && builds[build.index()]
                    && start != body.tail
                {
                    let value = Atom(Local::at(scope.len()));
                    scan.sites.push(Some(Site {
                        caller,
                        start,
                        build,
                        args,
                        value,
                        uses: Vec::new(),
                    }));
                    return Binding::Tree(scan.sites.len() - 1);
                }
                Binding::Other
            },
        );
        scan
    }

    fn record(&mut self, p: &Program, start: ExprId, scope: &[Binding]) {
        if self.budget > 0
            && walk::operands(p, start).any(|a| matches!(scope[a.0.index()], Binding::Tree(_)))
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

fn visit(
    p: &Program,
    body: Body,
    scope: &mut Vec<Binding>,
    record: &mut impl FnMut(ExprId, &[Binding], Body, usize) -> Binding,
) {
    let base = scope.len();
    for &e in p.bindings(body.bindings).iter().chain([&body.tail]) {
        let level = scope.len();
        let binding = record(e, scope, body, base);
        match p.expr(e) {
            Expr::Match(_, arms) => {
                for arm in p.arms(arms) {
                    scope.resize(level + p.fields(arm.ctor).len(), Binding::Other);
                    visit(p, arm.body, scope, record);
                    scope.truncate(level);
                }
                scope.push(binding);
            }
            Expr::Static(c) => scope.push(Binding::Constant(c)),
            _ => scope.push(binding),
        }
    }
    scope.truncate(base);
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
    if inline::cost(p, body) > limit {
        return false;
    }
    if tree::role(p, known, id) == TreeRole::Builder {
        return true;
    }
    // A map also reads a tree. Its recursive calls can move to the fold
    // only if the rest of its work is pure.
    p.params(id).contains(&ty)
        && walk::calls(p, body, id)
        && walk::within(p, body).all(|e| match p.expr(e) {
            Expr::Call(f, _) => f == id || known.is_recognised(f),
            _ => true,
        })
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
        if let Expr::Call(f, args) = p.expr(binding)
            && f == id
        {
            if p.atoms(args).iter().any(|a| children.contains(a)) {
                return None;
            }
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

fn exhaustive(p: &Program, arms: Range) -> bool {
    p.arms(arms)
        .first()
        .is_some_and(|arm| p.ctors(p.ctor(arm.ctor).owner).len() == arms.len())
}

// A fold may run earlier, including before effects. It must terminate on
// every finite input. Allow direct descent and total arithmetic only.
fn reader(p: &Program, known: &Recognised, id: FnId, use_of: UseOfChildren) -> Option<Range> {
    let body = p.function(id).body()?;
    let input = walk::top_match(p, body)?;
    if input.subject != 0
        || !exhaustive(p, input.arms)
        || known.is_recognised(id)
        || tree::role(p, known, id) != TreeRole::Reader
    {
        return None;
    }
    for arm in p.arms(input.arms) {
        reads_children(p, known, id, *arm, use_of)?;
    }
    Some(input.arms)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseOfChildren {
    Always,
    Conditional,
    Carry,
}

fn unchanged(p: &Program, args: Range) -> bool {
    p.atoms(args)[1..]
        .iter()
        .enumerate()
        .all(|(i, a)| a.0.index() == i + 1)
}

fn reads_children(
    p: &Program,
    known: &Recognised,
    id: FnId,
    arm: crate::Arm,
    use_of: UseOfChildren,
) -> Option<()> {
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
                if use_of != UseOfChildren::Carry && !unchanged(p, args) {
                    return None;
                }
                let level = p.atoms(args)[0].0.index();
                (walk::reads(p, walk::within(p, arm.body), level) == 1).then_some(())?;
                remaining -= 1;
                continue;
            }
            Expr::Call(f, _) if known.operations[f.index()].is_none() => return None,
            // A scalar choice can combine the answers. A recursive
            // call under that choice could skip a subtree.
            Expr::Match(_, arms)
                if !exhaustive(p, arms)
                    || (use_of != UseOfChildren::Conditional
                        && arms.len() > 1
                        && p.arms(arms).iter().any(|a| walk::calls(p, a.body, id))) =>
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
                    let children = Children::Ready(ctor.map(|c| (c, i)));
                    results.push(read.step(p, scope, term, arms, &children));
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

enum Children<'a> {
    Ready(Option<(CtorId, usize)>),
    Deferred(&'a carry::Fold),
}

impl Read {
    fn step(
        &self,
        p: &mut Program,
        scope: &mut copy::Scope,
        term: Expr,
        arms: Range,
        children: &Children<'_>,
    ) -> Atom {
        let mut locals = vec![super::UNREAD];
        match children {
            Children::Ready(_) => locals.extend(
                self.args
                    .iter()
                    .map(|&c| copy::push(p, scope, Expr::Static(c))),
            ),
            Children::Deferred(fold) => locals.extend_from_slice(&fold.state),
        }
        let c = match term {
            Expr::Con(c, args) => {
                locals.extend_from_slice(p.atoms(args));
                c
            }
            Expr::Static(v) if p.fields(p.constant(v).constructor()).is_empty() => {
                p.constant(v).constructor()
            }
            _ => {
                locals[0] = copy::push(p, scope, term);
                let args = p.terms.store_atoms(locals.into_iter());
                return copy::push(p, scope, Expr::Call(self.id, args));
            }
        };
        let body = p.arms(arms).iter().find(|a| a.ctor == c).unwrap().body;
        copy::into(
            p,
            body,
            locals,
            scope,
            Some(&mut |p, scope, _, expr| match expr {
                Expr::Call(f, args) if f == self.id => children.read(p, scope.level, args),
                _ => expr,
            }),
        )
    }
}

impl Children<'_> {
    fn read(&self, p: &mut Program, level: usize, args: Range) -> Expr {
        let xs = p.atoms(args);
        let child = xs[0];
        match self {
            Self::Ready(None) => Expr::Atom(child),
            Self::Ready(Some((ctor, i))) => projection(p, level, child, *ctor, *i),
            Self::Deferred(fold) => {
                let mut inputs = p.atoms(fold.children[&child.0.index()]).to_vec();
                inputs.extend_from_slice(&xs[1..]);
                Expr::Call(fold.id, p.terms.store_atoms(inputs.into_iter()))
            }
        }
    }
}
