//! Fold a list while it is being read, so the list is never built.
//!
//! ```text
//! lines(from, acc) = match read!(from)     carry(from, state) = match read!(from)
//!   End => Ok(acc)                           End => Ok(empty(state))
//!   Line(x) => lines(from, acc ++ [x])  =>   Line(x) => carry(from, step(state, x))
//!   Failed(e) => Error(e)                    Failed(e) => Error(e)
//! match lines(from, []) {                  match carry(from, state) {
//!   Ok(xs) => fold(xs, state) .. }           Ok(folded) => folded .. }
//! ```
//!
//! [`super::fuse`] combines a pure producer that returns the list itself. The
//! producer here is a loop from the standard library whose only effects are
//! reads. The language allows pure work on the data of a read to run while
//! reading continues. The loop returns without its list only if a read fails or
//! the bytes aren't text. The steps already done are then dropped.
//!
//! The fold must run whenever the loop returns its list. If the program tests
//! something in between, that test may exist to prevent a step from running. No
//! effect may come between the loop and the fold either, except closing what
//! was read.

use super::together::{field, projection};
use super::{
    Arm, Atom, Body, ConsumerStep, Expr, ExprId, FnId, Fusion, HashMap, Local, Program, REST,
    Scope, SequenceOperation, UNREAD, but, copy, walk,
};
use crate::{CtorId, Range, TypeId};

/// Combines each such loop with its fold. This runs late, when both are
/// simplified.
pub(crate) fn carry(program: &mut Program) {
    let mut carrying = Carrying {
        fusion: Fusion::new(program, None),
        loops: HashMap::default(),
        carried: HashMap::default(),
    };
    let count = carrying.fusion.program.functions().len();
    let mut changed = false;
    for id in (0..count).map(FnId::at) {
        while let Some(body) = carrying.rewritten(id) {
            carrying.replace_body(id, body);
            changed = true;
        }
    }
    if changed {
        crate::sweep::sweep(program);
    }
}

/// A loop that reads, only appends to one parameter, and returns that parameter
/// in a field of its result.
#[derive(Clone)]
struct Loop {
    list: usize,
    append: ExprId,
    returned: Returned,
    /// The results that don't contain the list.
    failures: Vec<ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Returned {
    ctor: CtorId,
    field: usize,
}

/// A call of a loop, the match on its result, and the fold of its list.
struct Site {
    build: FnId,
    fold: FnId,
    matched: ExprId,
    folded: ExprId,
    /// The calls that return the list's length. If there are any, the fold also
    /// counts the elements.
    sizes: Vec<ExprId>,
    /// The arguments of the fold after the list, and the expression that bound
    /// each local in scope there.
    states: Vec<Atom>,
    written: Vec<Option<ExprId>>,
}

/// The locals in scope: the atom that replaces each in the new body, and the
/// expression that bound it.
#[derive(Clone)]
struct Locals {
    atoms: Vec<Atom>,
    written: Vec<Option<ExprId>>,
}

struct Carrying<'a> {
    fusion: Fusion<'a>,
    loops: HashMap<FnId, Option<Loop>>,
    /// The copies of loops in which a fold's state replaces the list, by loop
    /// and fold.
    carried: HashMap<(FnId, FnId), FnId>,
}

/// Whether `id` is the routine every target that provides it calls `name`.
fn provided(program: &Program, id: FnId, name: &str) -> bool {
    let provider = program.function(id).provider();
    provider.is_some_and(|provider| program.name(provider) == name)
}

fn local(level: usize) -> Atom {
    Atom(Local::at(level))
}

impl Carrying<'_> {
    fn rewritten(&mut self, id: FnId) -> Option<Body> {
        let program = &*self.fusion.program;
        let body = program.function(id).body()?;
        let mut callees: Vec<_> = walk::within(program, body)
            .filter_map(|expr| callee(program, expr))
            .filter(|&callee| callee != id)
            .collect();
        callees.retain(|&callee| self.build(callee).is_some());
        if callees.is_empty() {
            return None;
        }
        let arity = self.fusion.program.params(id).len();
        let locals = Locals {
            atoms: (0..arity).map(local).collect(),
            written: vec![None; arity],
        };
        self.body(body, locals, arity)
    }

    fn replace_body(&mut self, id: FnId, body: Body) {
        self.fusion.program.replace_body(id, body);
        self.fusion.consumers.remove(&id);
        self.fusion.producers.remove(&id);
        self.loops.remove(&id);
    }

    /// Returns `body` with its first site rewritten, or `None` if it has no
    /// site.
    fn body(&mut self, body: Body, mut locals: Locals, level: usize) -> Option<Body> {
        let mut scope = Scope::at(level);
        let mut exprs = self.fusion.program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        let mut changed = false;
        let mut result = UNREAD;
        for (at, &expr) in exprs.iter().enumerate() {
            if !changed && let Some(site) = self.site(&exprs[at..], &locals) {
                let result = self.join(&exprs[at..], locals, &site, &mut scope);
                return Some(copy::close(self.fusion.program, scope, result));
            }
            let within = if changed {
                None
            } else {
                self.arms(expr, &locals, &mut scope)
            };
            changed |= within.is_some();
            result = within.unwrap_or_else(|| {
                copy::expr(self.fusion.program, expr, &locals.atoms, &mut scope, None)
            });
            locals.push(result, Some(expr));
        }
        changed.then(|| copy::close(self.fusion.program, scope, result))
    }

    /// Rewrites the first site in the arms of a match.
    fn arms(&mut self, expr: ExprId, locals: &Locals, scope: &mut Scope) -> Option<Atom> {
        let Expr::Match(on, arms) = self.fusion.program.expr(expr) else {
            return None;
        };
        let mut arms = self.fusion.program.arms(arms).to_vec();
        let (found, body) = arms.iter().enumerate().find_map(|(at, arm)| {
            let (inner, level) = locals.within(self.fusion.program, arm, scope.level);
            Some((at, self.body(arm.body, inner, level)?))
        })?;
        for (at, arm) in arms.iter_mut().enumerate() {
            arm.body = if at == found {
                body
            } else {
                let (inner, level) = locals.within(self.fusion.program, arm, scope.level);
                copy::body(self.fusion.program, arm.body, inner.atoms, level, None)
            };
        }
        let arms = self.fusion.program.terms.store_arms(&arms);
        let matched = Expr::Match(locals.atoms[on.0.index()], arms);
        Some(copy::push(self.fusion.program, scope, matched))
    }

    /// Returns the site whose loop is called by the first of `exprs`. The
    /// others are the expressions that follow in the same body.
    fn site(&mut self, exprs: &[ExprId], locals: &Locals) -> Option<Site> {
        let (&call, after) = exprs.split_first()?;
        let Expr::Call(build, args) = self.fusion.program.expr(call) else {
            return None;
        };
        let Loop { list, returned, .. } = self.build(build)?;
        let program = &*self.fusion.program;
        let start = locals.written[program.atoms(args)[list].0.index()]?;
        let sequence = crate::sequence::sequence(program, program.params(build)[list])?;
        if program.constructor_of(start) != Some(sequence.empty) {
            return None;
        }
        let mut read = locals.reached_by(program, args);
        let level = locals.written.len();
        let mut written = locals.written.clone();
        written.push(Some(call));
        let (matched, _) = self.only_reader(after, level, &mut read, &mut written)?;
        let arm = arm_of(program, matched, returned.ctor)?;
        let list = written.len() + returned.field;
        written.resize(written.len() + program.fields(arm.ctor).len(), None);
        let (folded, sizes) =
            self.only_reader(&exprs_of(program, arm.body), list, &mut read, &mut written)?;
        let Expr::Call(fold, args) = program.expr(folded) else {
            return None;
        };
        let (&first, states) = program.atoms(args).split_first()?;
        if first != local(list) || !states.iter().all(|&at| known(program, at, level, &written)) {
            return None;
        }
        let states = states.to_vec();
        let fold = self.counting(fold, &sizes)?;
        Some(Site {
            build,
            fold,
            matched,
            folded,
            sizes,
            states,
            written,
        })
    }

    /// Returns `fold`, or a version that also counts the elements if `sizes`
    /// isn't empty.
    fn counting(&mut self, fold: FnId, sizes: &[ExprId]) -> Option<FnId> {
        self.fusion.fold(fold)?;
        let Some(&size) = sizes.first() else {
            return Some(fold);
        };
        let length = callee(self.fusion.program, size)?;
        self.fusion.counted(fold, length)
    }

    /// Returns the one expression that uses the list `level`, and the calls
    /// that take its length.
    ///
    /// The expression must run whenever `exprs` do. No effect may come before
    /// it, except closing a local in `read`. `written` and `read` are extended
    /// with the locals that are in scope at the expression.
    fn only_reader(
        &self,
        exprs: &[ExprId],
        level: usize,
        read: &mut Vec<usize>,
        written: &mut Vec<Option<ExprId>>,
    ) -> Option<(ExprId, Vec<ExprId>)> {
        let program = &*self.fusion.program;
        let measures = |&expr: &ExprId| {
            matches!(program.expr(expr), Expr::Call(callee, args)
                if self.fusion.length(callee) && *program.atoms(args) == [local(level)])
        };
        let within = || walk::nested(program, exprs.iter().copied());
        let sizes: Vec<_> = within().filter(measures).collect();
        let reads = walk::reads(program, within(), level);
        if reads != sizes.len() + 1 {
            return None;
        }
        for &expr in exprs {
            if walk::operands(program, expr).any(|atom| atom == local(level)) {
                return (!measures(&expr)).then_some((expr, sizes));
            }
            let nested = walk::reads(program, walk::nested(program, [expr]), level);
            if nested != 0 {
                if nested != reads {
                    return None;
                }
                let Expr::Match(on, arms) = program.expr(expr) else {
                    return None;
                };
                let &[arm] = program.arms(arms) else {
                    return None;
                };
                let outer = written.len();
                written.resize(outer + program.fields(arm.ctor).len(), None);
                if read.contains(&on.0.index()) {
                    read.extend(outer..written.len());
                }
                return self.only_reader(&exprs_of(program, arm.body), level, read, written);
            }
            if self.observable(expr) && !self.closes(expr, read) {
                return None;
            }
            written.push(Some(expr));
        }
        None
    }

    /// Returns `id` and every definition it can reach through calls.
    fn reached(&self, id: FnId) -> Vec<FnId> {
        let program = &*self.fusion.program;
        let mut reached = vec![id];
        let mut next = 0;
        while let Some(&id) = reached.get(next) {
            next += 1;
            let bodies = program.function(id).body();
            for expr in bodies.iter().flat_map(|&body| walk::within(program, body)) {
                if let Expr::Call(callee, _) = program.expr(expr)
                    && !reached.contains(&callee)
                {
                    reached.push(callee);
                }
            }
        }
        reached
    }

    /// Returns whether `expr` calls the target's `close!` on a local in `read`.
    fn closes(&self, expr: ExprId, read: &[usize]) -> bool {
        let program = &*self.fusion.program;
        let Expr::Call(callee, args) = program.expr(expr) else {
            return false;
        };
        provided(program, callee, "close!")
            && matches!(program.atoms(args), [handle] if read.contains(&handle.0.index()))
    }

    /// Returns whether the only effects that `id` can have are reads by the
    /// target and waits until there is something to read. Such a wait only
    /// takes time.
    fn only_reads(&self, id: FnId) -> bool {
        let program = &*self.fusion.program;
        self.reached(id).into_iter().all(|id| {
            self.fusion.pure.contains(id)
                || program.function(id).body().is_some()
                || crate::filled::filled_parameter(program, id).is_some()
                || provided(program, id, "poll!")
                || provided(program, id, "wait_readable!")
        })
    }

    fn observable(&self, expr: ExprId) -> bool {
        let program = &*self.fusion.program;
        walk::nested(program, [expr]).any(|expr| {
            matches!(program.expr(expr), Expr::Call(callee, _) if !self.fusion.pure.contains(callee))
        })
    }

    /// Writes `exprs` with the fold's result in place of the list. The first of
    /// `exprs` is the call of the loop at `site`.
    fn join(
        &mut self,
        exprs: &[ExprId],
        mut locals: Locals,
        site: &Site,
        scope: &mut Scope,
    ) -> Atom {
        let carried = self.carried(site.build, site.fold);
        let call = self.call(exprs[0], carried, &locals, site, scope);
        let program = &mut *self.fusion.program;
        let mut result = copy::push(program, scope, call);
        locals.push(result, None);
        let returned = program.function(carried).result;
        let both = program.ctor_at(program.function(site.fold).result, 0);
        let mut length = UNREAD;
        let mut edit = |program: &mut Program, scope: &mut Scope, id, expr| match expr {
            Expr::Match(on, arms) if id == site.matched => {
                let mut arms = program.arms(arms).to_vec();
                for arm in &mut arms {
                    arm.ctor = program.ctor_at(returned, program.tag(arm.ctor));
                }
                Expr::Match(on, program.terms.store_arms(&arms))
            }
            Expr::Call(_, args) if id == site.folded => {
                let folded = program.atoms(args)[0];
                if site.sizes.is_empty() {
                    return Expr::Atom(folded);
                }
                length = field(program, scope, folded, both, 0);
                projection(program, scope.level, folded, both, 1)
            }
            Expr::Call(..) if site.sizes.contains(&id) => Expr::Atom(length),
            expr => expr,
        };
        for &expr in &exprs[1..] {
            result = copy::expr(program, expr, &locals.atoms, scope, Some(&mut edit));
            locals.push(result, None);
        }
        result
    }

    /// Returns the call of `carried` that replaces `call`, starting from the
    /// fold's first state.
    fn call(
        &mut self,
        call: ExprId,
        carried: FnId,
        locals: &Locals,
        site: &Site,
        scope: &mut Scope,
    ) -> Expr {
        let list = self.build(site.build).expect("a loop").list;
        let program = &mut *self.fusion.program;
        let Expr::Call(_, args) = program.expr(call) else {
            unreachable!("a site starts with a call");
        };
        let mut args = program.atoms(args).to_vec();
        args.remove(list);
        for arg in &mut args {
            *arg = locals.atoms[arg.0.index()];
        }
        if !site.sizes.is_empty() {
            let count = program.params(carried)[args.len()];
            let zero = program.intern_number(count, 0).expect("a natural");
            args.push(copy::push(program, scope, Expr::Static(zero)));
        }
        for &state in &site.states {
            let state = copy_known(program, state, &site.written, &locals.atoms, scope);
            args.push(state);
        }
        Expr::Call(carried, program.terms.store_atoms(args.into_iter()))
    }

    fn carried(&mut self, build: FnId, fold: FnId) -> FnId {
        if let Some(&carried) = self.carried.get(&(build, fold)) {
            return carried;
        }
        let read = self.build(build).expect("a loop");
        let step = self.fusion.fold(fold).expect("a fold").step;
        let program = &mut *self.fusion.program;
        let folded = program.function(fold).result;
        let tag = program.tag(read.returned.ctor);
        let mut field = |at_tag, at, ty, _| {
            let list = u32::try_from(at_tag) == Ok(tag) && at == read.returned.field;
            if list { folded } else { ty }
        };
        let result = program.function(build).result;
        let result = program.copy_type(result, ".carried", &mut field);
        let mut params: Vec<_> = but(program.params(build), read.list).collect();
        let kept = params.len();
        params.extend_from_slice(&program.params(fold)[1..]);
        let [builds, folds] = [build, fold].map(|id| program.name(program.function(id).name));
        let id = program.declare(&format!("{builds}+{folds}"), &params, result);
        let mut locals: Vec<_> = (0..kept).map(local).collect();
        locals.insert(read.list, UNREAD);
        let writing = Writing {
            read,
            build,
            fold,
            step,
            id,
            result,
            states: (kept..params.len()).map(local).collect(),
        };
        let body = program.function(build).body().expect("a loop's body");
        let mut edit = |program: &mut Program, scope: &mut Scope, at, expr| {
            writing.expr(program, scope, at, expr)
        };
        let body = copy::body(program, body, locals, params.len(), Some(&mut edit));
        program.replace_body(id, body);
        self.carried.insert((build, fold), id);
        id
    }

    fn build(&mut self, id: FnId) -> Option<Loop> {
        if !self.loops.contains_key(&id) {
            let found = self.find_loop(id);
            self.loops.insert(id, found);
        }
        self.loops[&id].clone()
    }

    fn find_loop(&self, id: FnId) -> Option<Loop> {
        let program = &*self.fusion.program;
        let body = program.function(id).body()?;
        let reads = program.function(id).in_library && !self.fusion.pure.contains(id);
        if !reads || !walk::calls(program, body, id) || !self.only_reads(id) {
            return None;
        }
        let params = program.params(id);
        (0..params.len()).find_map(|list| {
            crate::sequence::sequence(program, params[list])?;
            let mut building = Building {
                fusion: &self.fusion,
                id,
                list,
                append: None,
                pushed: 0,
                returned: None,
                failures: Vec::new(),
            };
            if !building.body(body, params.len(), None) || building.pushed != 1 {
                return None;
            }
            let Building {
                append,
                returned,
                failures,
                ..
            } = building;
            let returned = returned?;
            let fails = |&failure: &ExprId| {
                let written = walk::within(program, body).filter(|&expr| expr == failure);
                program.constructor_of(failure) != Some(returned.ctor) && written.count() == 1
            };
            failures.iter().all(fails).then_some(Loop {
                list,
                append: append?,
                returned,
                failures,
            })
        })
    }
}

/// A copy of the loop `build`, declared as `id`, in which the state of `fold`
/// replaces the list.
struct Writing {
    read: Loop,
    build: FnId,
    fold: FnId,
    step: ConsumerStep,
    id: FnId,
    result: TypeId,
    states: Vec<Atom>,
}

impl Writing {
    fn expr(&self, program: &mut Program, scope: &mut Scope, at: ExprId, expr: Expr) -> Expr {
        let failure = self.read.failures.contains(&at);
        match expr {
            Expr::Call(_, args) if at == self.read.append => Expr::Atom(program.atoms(args)[1]),
            Expr::Call(callee, args) if callee == self.build => {
                let mut args = program.atoms(args).to_vec();
                let element = args.remove(self.read.list);
                if element == UNREAD {
                    args.extend(&self.states);
                    return Expr::Call(self.id, program.terms.store_atoms(args.into_iter()));
                }
                self.advance(program, scope, &args, element)
            }
            Expr::Con(ctor, fields) if failure => {
                Expr::Con(program.ctor_at(self.result, program.tag(ctor)), fields)
            }
            Expr::Static(value) if failure => {
                Expr::Static(program.retype_constant(value, self.result))
            }
            Expr::Con(ctor, fields) if program.atoms(fields).contains(&UNREAD) => {
                let mut fields = program.atoms(fields).to_vec();
                fields[self.read.returned.field] =
                    copy::into(program, self.step.empty, self.fold_locals(), scope, None);
                let ctor = program.ctor_at(self.result, program.tag(ctor));
                Expr::Con(ctor, program.terms.store_atoms(fields.into_iter()))
            }
            expr => expr,
        }
    }

    /// Writes the fold's step on `element`. Its recursive call becomes the
    /// loop's next iteration, with the arguments `next`.
    fn advance(
        &self,
        program: &mut Program,
        scope: &mut Scope,
        next: &[Atom],
        element: Atom,
    ) -> Expr {
        let mut edit = |program: &mut Program, _: &mut Scope, _, expr| match expr {
            Expr::Call(callee, args) if callee == self.fold && program.atoms(args)[0] == REST => {
                let mut args = program.atoms(args).to_vec();
                args.splice(..1, next.iter().copied());
                Expr::Call(self.id, program.terms.store_atoms(args.into_iter()))
            }
            expr => expr,
        };
        let mut fields = [element; 2];
        fields[self.step.recursive] = REST;
        let mut locals = self.fold_locals();
        locals.extend(fields);
        copy::into(program, self.step.item, locals, scope, Some(&mut edit));
        // The step's last expression must stay in tail position, so it is
        // returned instead of bound.
        scope.level -= 1;
        program.expr(scope.bindings.pop().expect("the step's result"))
    }

    /// Returns the atoms for the fold's parameters. The first is the list,
    /// which nothing may read.
    fn fold_locals(&self) -> Vec<Atom> {
        let mut locals = vec![UNREAD];
        locals.extend(&self.states);
        locals
    }
}

impl Locals {
    /// Returns the locals passed as `args`, and the fields of any that were
    /// constructed here.
    fn reached_by(&self, program: &Program, args: Range) -> Vec<usize> {
        let mut reached = Vec::new();
        for atom in program.atoms(args) {
            reached.push(atom.0.index());
            let written = self.written[atom.0.index()].map(|expr| program.expr(expr));
            if let Some(Expr::Con(_, fields)) = written {
                reached.extend(program.atoms(fields).iter().map(|atom| atom.0.index()));
            }
        }
        reached
    }

    fn push(&mut self, atom: Atom, written: Option<ExprId>) {
        self.atoms.push(atom);
        self.written.push(written);
    }

    /// Returns the locals in scope in `arm`, and the level of the arm's first
    /// binding. `level` is the level that the match binds.
    fn within(&self, program: &Program, arm: &Arm, level: usize) -> (Self, usize) {
        let mut inner = self.clone();
        let fields = program.fields(arm.ctor).len();
        for at in 0..fields {
            inner.push(local(level + at), None);
        }
        (inner, level + fields)
    }
}

fn callee(program: &Program, expr: ExprId) -> Option<FnId> {
    match program.expr(expr) {
        Expr::Call(callee, _) => Some(callee),
        _ => None,
    }
}

fn arm_of(program: &Program, expr: ExprId, ctor: CtorId) -> Option<Arm> {
    let Expr::Match(_, arms) = program.expr(expr) else {
        return None;
    };
    program
        .arms(arms)
        .iter()
        .copied()
        .find(|arm| arm.ctor == ctor)
}

fn exprs_of(program: &Program, body: Body) -> Vec<ExprId> {
    let mut exprs = program.bindings(body.bindings).to_vec();
    exprs.push(body.tail);
    exprs
}

/// Returns whether `atom` was in scope before `level`, or is built from
/// constants and such atoms alone.
fn known(program: &Program, atom: Atom, level: usize, written: &[Option<ExprId>]) -> bool {
    atom.0.index() < level
        || written[atom.0.index()].is_some_and(|expr| match program.expr(expr) {
            Expr::Static(_) => true,
            Expr::Con(_, fields) => program
                .atoms(fields)
                .iter()
                .all(|&field| known(program, field, level, written)),
            _ => false,
        })
}

/// Writes an atom that is [`known`] into a scope that has only `atoms`.
fn copy_known(
    program: &mut Program,
    atom: Atom,
    written: &[Option<ExprId>],
    atoms: &[Atom],
    scope: &mut Scope,
) -> Atom {
    if let Some(&atom) = atoms.get(atom.0.index()) {
        return atom;
    }
    let expr = match program.expr(written[atom.0.index()].expect("a known value")) {
        Expr::Con(ctor, fields) => {
            let fields: Vec<_> = program
                .atoms(fields)
                .to_vec()
                .into_iter()
                .map(|field| copy_known(program, field, written, atoms, scope))
                .collect();
            Expr::Con(ctor, program.terms.store_atoms(fields.into_iter()))
        }
        expr => expr,
    };
    copy::push(program, scope, expr)
}

/// Checks that a definition is a [`Loop`] that builds the parameter `list`.
struct Building<'a> {
    fusion: &'a Fusion<'a>,
    id: FnId,
    list: usize,
    append: Option<ExprId>,
    /// The number of recursive calls that pass the longer list.
    pushed: usize,
    returned: Option<Returned>,
    failures: Vec<ExprId>,
}

impl Building<'_> {
    /// Returns whether every path of `body` ends in a recursive call, returns
    /// the list in a single field, or returns a result without the list.
    ///
    /// `level` is the level of the first binding. `longer` is the local that
    /// contains the list with one more element.
    fn body(&mut self, body: Body, mut level: usize, mut longer: Option<usize>) -> bool {
        let program = &*self.fusion.program;
        let list = local(self.list);
        for &expr in program.bindings(body.bindings) {
            if self.append.is_none()
                && let Expr::Call(callee, args) = program.expr(expr)
                && self.fusion.recognised.sequence(callee) == Some(SequenceOperation::Append)
                && let &[first, element] = program.atoms(args)
                && first == list
                && element != list
            {
                self.append = Some(expr);
                longer = Some(level);
            } else if walk::nested(program, [expr]).any(|expr| self.uses(expr, longer)) {
                return false;
            }
            level += 1;
        }
        self.tail(body.tail, level, longer)
    }

    fn tail(&mut self, tail: ExprId, level: usize, longer: Option<usize>) -> bool {
        let program = &*self.fusion.program;
        let list = local(self.list);
        let is_list = |atom: Atom| atom == list || Some(atom.0.index()) == longer;
        match program.expr(tail) {
            Expr::Match(on, arms) => {
                !is_list(on)
                    && program.arms(arms).iter().all(|arm| {
                        self.body(arm.body, level + program.fields(arm.ctor).len(), longer)
                    })
            }
            Expr::Call(callee, args) if callee == self.id => {
                let args = program.atoms(args);
                self.pushed += usize::from(args[self.list] != list);
                is_list(args[self.list]) && !but(args, self.list).any(is_list)
            }
            Expr::Con(ctor, fields) => {
                let fields = program.atoms(fields);
                let Some(field) = fields.iter().position(|&atom| atom == list) else {
                    self.failures.push(tail);
                    return !fields.iter().copied().any(is_list);
                };
                let returned = Returned { ctor, field };
                !but(fields, field).any(is_list)
                    && *self.returned.get_or_insert(returned) == returned
            }
            Expr::Static(_) => {
                self.failures.push(tail);
                true
            }
            Expr::Atom(_) | Expr::Call(..) => false,
        }
    }

    fn uses(&self, expr: ExprId, longer: Option<usize>) -> bool {
        let program = &*self.fusion.program;
        matches!(program.expr(expr), Expr::Call(callee, _) if callee == self.id)
            || walk::operands(program, expr)
                .any(|atom| atom == local(self.list) || Some(atom.0.index()) == longer)
    }
}
