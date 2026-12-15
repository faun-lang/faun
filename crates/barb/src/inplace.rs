//! Reuse a list buffer for element-for-element transformations.
//!
//! With a unique buffer, replacement needs no allocation. With a shared buffer,
//! only the first replacement copies it. Run fusion first because it can avoid
//! the list entirely.

use crate::parameter;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation, TypeId,
    TypeShape,
};

pub(crate) fn in_place(program: &mut Program) {
    let recognised = program.recognised().clone();
    let walks = found(program, &recognised);
    let mut operations = HashMap::default();
    let mut placings = HashMap::default();
    let mut entries = HashMap::default();
    // Dependencies precede their callers so each caller can reuse the rewritten
    // form.
    for (id, walk) in &walks {
        let Some(&ops) = operations
            .entry(walk.list)
            .or_insert_with(|| Operations::for_list(program, &recognised, walk.list))
            .as_ref()
        else {
            continue;
        };
        let inner = match walk.inner {
            Some(InnerCall { expr, callee }) => {
                let Some(&inner) = placings.get(&callee) else {
                    continue;
                };
                Some(RewrittenCall {
                    expr,
                    placement: inner,
                })
            }
            None => None,
        };
        let placed = placed(program, *id, walk, ops, inner);
        let at = Placement {
            walked: walk.walked,
            acc: walk.acc,
            function: placed,
        };
        placings.insert(*id, at);
        entries.insert(
            *id,
            (walk.acc, walk.entry(program, *id, &recognised, ops, placed)),
        );
    }
    redirect(program, &entries);
}

fn found(program: &Program, recognised: &Recognised) -> Vec<(FnId, Walk)> {
    let mut walks: Vec<(FnId, Walk)> = Vec::new();
    let mut known: HashMap<FnId, Known> = HashMap::default();
    // Each iteration adds only newly eligible walks, so discovery terminates
    // after at most one iteration per definition.
    let mut taken: HashSet<FnId> = HashSet::default();
    loop {
        let more: Vec<_> = (0..program.functions().len())
            .map(FnId::at)
            .filter(|id| !recognised.is_recognised(*id) && !taken.contains(id))
            .filter_map(|id| Walk::of(program, recognised, id, &known).map(|walk| (id, walk)))
            .collect();
        if more.is_empty() {
            return walks;
        }
        for (id, walk) in more {
            taken.insert(id);
            if let Output::Full(Some(accumulator_result)) = walk.output {
                let at = Known {
                    walked: walk.walked,
                    acc: walk.acc,
                    accumulator_result,
                };
                known.insert(id, at);
            }
            walks.push((id, walk));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AccumulatorResult {
    Whole,
    Field(CtorId, usize),
}

#[derive(Clone, Copy)]
pub(super) struct Known {
    walked: usize,
    acc: usize,
    accumulator_result: AccumulatorResult,
}

/// Only a full walk can be used as the inner step of another walk.
enum Output {
    Full(Option<AccumulatorResult>),
    Prefix(usize),
}

struct Walk {
    list: TypeId,
    walked: usize,
    acc: usize,
    empty: CtorId,
    push: CtorId,
    nil: Arm,
    cons: Arm,
    appends: Vec<ExprId>,
    rounds: Vec<ExprId>,
    inner: Option<InnerCall>,
    output: Output,
}

impl Walk {
    fn of(
        program: &Program,
        recognised: &Recognised,
        id: FnId,
        known: &HashMap<FnId, Known>,
    ) -> Option<Self> {
        let body = program.function(id).body()?;
        let matched = super::walk::top_match(program, body)?;
        let walked = matched.subject;
        let params = program.params(id);
        let list = params[walked];
        let shape = super::sequence::sequence(program, list)?;
        let (empty, push) = (shape.empty, shape.push);
        let [nil, cons] = super::walk::split_arms(program, matched.arms, empty, push)?;
        let arity = params.len();
        if read(program, nil.body, walked) + read(program, cons.body, walked) != 0 {
            return None;
        }
        (0..arity)
            .filter(|&acc| acc != walked && params[acc] == list)
            .find_map(|acc| {
                let rest = arity + shape.recursive;
                let walk = WalkStep {
                    id,
                    walked,
                    acc,
                    rest,
                    empty,
                };
                let (edits, output) = scan_step(program, recognised, known, walk, [nil, cons])?;
                Some(Self {
                    list,
                    output,
                    walked,
                    acc,
                    empty,
                    push,
                    nil,
                    cons,
                    appends: edits.appends,
                    rounds: edits.rounds,
                    inner: edits.inner,
                })
            })
    }
}

fn scan_step(
    program: &Program,
    recognised: &Recognised,
    known: &HashMap<FnId, Known>,
    walk: WalkStep,
    [nil, cons]: [Arm; 2],
) -> Option<(StepEdits, Output)> {
    let base = program.params(walk.id).len() + 2;
    let result = find_accumulator_result(program, nil.body, walk.acc);
    let second = zipped(program, &walk, cons.body, base);
    let mut scope = vec![None; if second.is_some() { base + 2 } else { base }];
    let body = second.map_or(cons.body, |(_, body)| body);
    let mut steps = Steps::new(walk, recognised, known);
    steps.body(program, body, &mut scope);
    let edits = steps.builds(program, body)?;
    let output = if let Some((other, _)) = second {
        if edits.rounds.len() != 1
            || edits.inner.is_some()
            || !inert(program, nil.body)
            || result != Some(AccumulatorResult::Whole)
        {
            return None;
        }
        Output::Prefix(other)
    } else {
        Output::Full(result)
    };
    Some((edits, output))
}

fn inert(program: &Program, body: Body) -> bool {
    program.bindings(body.bindings).iter().all(|&e| {
        matches!(
            program.expr(e),
            Expr::Con(..) | Expr::Static(_) | Expr::Atom(_)
        )
    })
}

/// A second input can end the walk before the first one runs out.
/// Require the recursive call to consume both tails. A search that
/// returns a short prefix could otherwise copy a long shared input.
fn zipped(program: &Program, walk: &WalkStep, body: Body, base: usize) -> Option<(usize, Body)> {
    let input = super::walk::top_match(program, body)?;
    let ty = *program.params(walk.id).get(input.subject)?;
    if input.subject == walk.acc {
        return None;
    }
    let other = super::sequence::sequence(program, ty)?;
    let [done, step] = super::walk::split_arms(program, input.arms, other.empty, other.push)?;
    if !inert(program, done.body)
        || find_accumulator_result(program, done.body, walk.acc) != Some(AccumulatorResult::Whole)
        || read(program, done.body, walk.rest) != 0
    {
        return None;
    }
    let Expr::Call(f, args) = program.expr(step.body.tail) else {
        return None;
    };
    (f == walk.id && program.atoms(args)[input.subject].0.index() == base + other.recursive)
        .then_some((input.subject, step.body))
}

pub(super) fn find_accumulator_result(
    program: &Program,
    body: Body,
    acc: usize,
) -> Option<AccumulatorResult> {
    if read(program, body, acc) != 1 {
        return None;
    }
    match program.expr(body.tail) {
        Expr::Atom(atom) if atom.0.index() == acc => Some(AccumulatorResult::Whole),
        Expr::Con(ctor, fields) => program
            .atoms(fields)
            .iter()
            .position(|atom| atom.0.index() == acc)
            .map(|at| AccumulatorResult::Field(ctor, at)),
        _ => None,
    }
}

pub(super) fn read(program: &Program, body: Body, level: usize) -> usize {
    super::walk::reads(program, super::walk::within(program, body), level)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum TrackedValue {
    Append(usize),
    Empty,
    Inner(usize),
    Field(usize, CtorId, usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Going {
    Rest,
    Inner(usize),
}

/// A rewrite requires one append per element and no independent read of the
/// remaining input or the output accumulator.
pub(super) struct Steps<'r> {
    id: FnId,
    walked: usize,
    acc: usize,
    rest: usize,
    empty: CtorId,
    recognised: &'r Recognised,
    known: &'r HashMap<FnId, Known>,
    appends: Vec<ExprId>,
    inners: Vec<InnerCall>,
    reads: HashMap<TrackedValue, usize>,
    rounds: Vec<RecursiveCall>,
    unsupported_tail: bool,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpressionPosition {
    Binding,
    Tail,
}

impl<'r> Steps<'r> {
    pub(super) fn new(
        WalkStep {
            id,
            walked,
            acc,
            rest,
            empty,
        }: WalkStep,
        recognised: &'r Recognised,
        known: &'r HashMap<FnId, Known>,
    ) -> Self {
        Self {
            id,
            walked,
            acc,
            rest,
            empty,
            recognised,
            known,
            appends: Vec::new(),
            inners: Vec::new(),
            reads: HashMap::default(),
            rounds: Vec::new(),
            unsupported_tail: false,
        }
    }
}

impl Steps<'_> {
    /// The append count preserves the input length, and the unused rest lets
    /// the rewrite reuse the input buffer.
    pub(super) fn builds(self, program: &Program, body: Body) -> Option<StepEdits> {
        let reads = |tracked: TrackedValue| self.reads.get(&tracked).copied().unwrap_or(0);
        let consumed = (0..self.appends.len()).all(|at| {
            reads(TrackedValue::Append(at)) == 1
                && self.rounds.iter().any(|round| round.appended == Some(at))
        });
        let only_appended = read(program, body, self.acc) == self.appends.len();
        let rest_read = read(program, body, self.rest);
        let going: Option<Vec<Going>> = self.rounds.iter().map(|round| round.going).collect();
        let going = going?;
        let shaped = match going.as_slice() {
            [] => false,
            [Going::Inner(at)] => {
                let callee = self.inners[*at].callee;
                let read_once = match self.known[&callee].accumulator_result {
                    AccumulatorResult::Whole => reads(TrackedValue::Inner(*at)) == 1,
                    AccumulatorResult::Field(ctor, field) => {
                        reads(TrackedValue::Inner(*at)) == 1
                            && reads(TrackedValue::Field(*at, ctor, field)) == 1
                    }
                };
                read_once && rest_read == 1 && self.appends.len() == 1
            }
            all => all.iter().all(|&going| going == Going::Rest) && rest_read == all.len(),
        };
        let ok = !self.unsupported_tail
            && self.rounds.iter().all(|round| round.appended.is_some())
            && consumed
            && only_appended
            && shaped;
        let inner = match going.as_slice() {
            [Going::Inner(at)] => Some(self.inners[*at]),
            _ => None,
        };
        ok.then(|| StepEdits {
            appends: self.appends,
            rounds: self.rounds.into_iter().map(|call| call.expr).collect(),
            inner,
        })
    }

    pub(super) fn body(
        &mut self,
        program: &Program,
        body: Body,
        scope: &mut Vec<Option<TrackedValue>>,
    ) {
        let depth = scope.len();
        let bindings = program.bindings(body.bindings);
        for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
            let level = depth + at;
            for atom in super::walk::operands(program, expr) {
                if let Some(Some(tracked)) = scope.get(atom.0.index()) {
                    *self.reads.entry(*tracked).or_insert(0) += 1;
                }
            }
            let position = if at == bindings.len() {
                ExpressionPosition::Tail
            } else {
                ExpressionPosition::Binding
            };
            let bound = self.expr(program, expr, position, scope);
            scope.truncate(level);
            scope.push(bound);
        }
        scope.truncate(depth);
    }

    fn expr(
        &mut self,
        program: &Program,
        expr: ExprId,
        position: ExpressionPosition,
        scope: &mut Vec<Option<TrackedValue>>,
    ) -> Option<TrackedValue> {
        let tracked = |atom: Atom| scope.get(atom.0.index()).copied().flatten();
        match program.expr(expr) {
            Expr::Call(callee, args) if callee == self.id => {
                let args = program.atoms(args);
                let appended = match tracked(args[self.acc]) {
                    Some(TrackedValue::Append(at)) => Some(at),
                    _ => None,
                };
                let going = self.going(program, expr, scope);
                self.rounds.push(RecursiveCall {
                    expr,
                    appended,
                    going,
                });
                None
            }
            Expr::Call(callee, args)
                if self.recognised.sequences[callee.index()] == Some(SequenceOperation::Append)
                    && program.atoms(args)[0].0.index() == self.acc =>
            {
                // An unbound append cannot participate in the recursive step.
                self.unsupported_tail |= position == ExpressionPosition::Tail;
                self.appends.push(expr);
                Some(TrackedValue::Append(self.appends.len() - 1))
            }
            Expr::Call(callee, args) if self.inner_call(program, callee, args, scope) => {
                self.unsupported_tail |= position == ExpressionPosition::Tail;
                self.inners.push(InnerCall { expr, callee });
                Some(TrackedValue::Inner(self.inners.len() - 1))
            }
            Expr::Con(ctor, _) if ctor == self.empty => Some(TrackedValue::Empty),
            Expr::Static(value) if program.constant(value).constructor() == self.empty => {
                Some(TrackedValue::Empty)
            }
            Expr::Match(on, arms) => {
                self.arms(program, tracked(on), arms, scope);
                None
            }
            _ => None,
        }
    }

    fn inner_call(
        &self,
        program: &Program,
        callee: FnId,
        args: Range,
        scope: &[Option<TrackedValue>],
    ) -> bool {
        self.known.get(&callee).is_some_and(|inner| {
            let args = program.atoms(args);
            args[inner.walked].0.index() == self.rest
                && scope.get(args[inner.acc].0.index()).copied().flatten()
                    == Some(TrackedValue::Empty)
        })
    }

    fn arms(
        &mut self,
        program: &Program,
        on: Option<TrackedValue>,
        arms: Range,
        scope: &mut Vec<Option<TrackedValue>>,
    ) {
        let level = scope.len();
        let inner = match on {
            Some(TrackedValue::Inner(at)) => Some(at),
            _ => None,
        };
        let arms = program.arms(arms);
        let one = arms.len() == 1;
        for arm in arms {
            let fields = program.fields(arm.ctor).len();
            scope.truncate(level);
            scope.extend((0..fields).map(|field| {
                inner
                    .filter(|_| one)
                    .map(|at| TrackedValue::Field(at, arm.ctor, field))
            }));
            self.body(program, arm.body, scope);
        }
        scope.truncate(level);
    }

    fn going(
        &self,
        program: &Program,
        expr: ExprId,
        scope: &[Option<TrackedValue>],
    ) -> Option<Going> {
        let Expr::Call(_, args) = program.expr(expr) else {
            return None;
        };
        let walked = program.atoms(args)[self.walked];
        if walked.0.index() == self.rest {
            return Some(Going::Rest);
        }
        match scope.get(walked.0.index()).copied().flatten()? {
            TrackedValue::Inner(at) => (self.known[&self.inners[at].callee].accumulator_result
                == AccumulatorResult::Whole)
                .then_some(Going::Inner(at)),
            TrackedValue::Field(at, ctor, field) => (self.known[&self.inners[at].callee]
                .accumulator_result
                == AccumulatorResult::Field(ctor, field))
            .then_some(Going::Inner(at)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Operations {
    pub count: TypeId,
    pub zero: CtorId,
    pub succ: CtorId,
    pub length: FnId,
    pub monus: FnId,
    pub drop: FnId,
    pub replace: FnId,
}

impl Operations {
    pub(super) fn for_list(
        program: &mut Program,
        recognised: &Recognised,
        list: TypeId,
    ) -> Option<Self> {
        let crate::sequence::SequenceConstructors {
            push, recursive, ..
        } = super::sequence::sequence(program, list)?;
        let element = program.fields(push)[1 - recursive];
        let found = recognised.sequence_over(program, SequenceOperation::Length, &[list]);
        let count = match found {
            Some(length) => program.function(length).result,
            None => (0..program.types().len())
                .map(TypeId::at)
                .find(|&ty| matches!(super::type_shape(program, ty), TypeShape::Natural { .. }))?,
        };
        let TypeShape::Natural {
            empty: zero,
            push: succ,
            ..
        } = super::type_shape(program, count)
        else {
            return None;
        };
        let length = found.unwrap_or_else(|| super::sequence::write_length(program, list, count));
        let drop = recognised
            .sequence_over(program, SequenceOperation::Drop, &[list, count])
            .unwrap_or_else(|| super::sequence::write_drop(program, list, count));
        let replace = recognised
            .sequence_over(program, SequenceOperation::Replace, &[list, count, element])
            .unwrap_or_else(|| super::sequence::write_replace(program, list, count));
        let monus = recognised
            .operation_over(program, super::Operation::Monus, &[count, count], count)
            .unwrap_or_else(|| super::arithmetic::write_monus(program, count));
        Some(Self {
            count,
            zero,
            succ,
            length,
            monus,
            drop,
            replace,
        })
    }

    fn take_for(self, program: &mut Program, recognised: &Recognised, list: TypeId) -> FnId {
        recognised
            .sequence_over(program, SequenceOperation::Take, &[list, self.count])
            .unwrap_or_else(|| {
                let reverse = recognised
                    .sequence_over(program, SequenceOperation::ReverseOnto, &[list, list])
                    .unwrap_or_else(|| super::sequence::write_reverse_onto(program, list));
                super::sequence::write_take(program, list, self.count, reverse)
            })
    }
}

/// Full walks count down so a nested walk can share the remaining count.
/// A zip uses its index directly. Reading a nonempty suffix establishes
/// the bound for the replacement.
fn placed(
    program: &mut Program,
    id: FnId,
    walk: &Walk,
    ops: Operations,
    inner: Option<RewrittenCall>,
) -> FnId {
    let arity = program.params(id).len();
    let placed = program.declare_variant(id, "place", |params| {
        let name = match walk.output {
            Output::Full(_) => "left",
            Output::Prefix(_) => "index",
        };
        params[walk.acc] = parameter(name.to_owned(), ops.count);
    });
    let param = |at: usize| Atom(Local::at(at));
    let mut locals: Vec<_> = (0..arity).map(param).collect();
    locals[walk.acc] = param(walk.walked);
    let rewriting = Rewriting {
        walk,
        ops,
        placed,
        locals,
        inner,
    };
    if matches!(walk.output, Output::Prefix(_)) {
        let body = rewriting.step(program, arity);
        program.replace_body(placed, body);
        return placed;
    }
    let arms = [
        Arm {
            ctor: ops.zero,
            body: rewriting.base(program, arity),
        },
        Arm {
            ctor: ops.succ,
            body: rewriting.step(program, arity),
        },
    ];
    let arms = program.terms.store_arms(&arms);
    let mut scope = Scope::at(arity);
    let left = param(walk.acc);
    let result = copy::push(program, &mut scope, Expr::Match(left, arms));
    let body = copy::close(program, scope, result);
    program.replace_body(placed, body);
    placed
}

struct Rewriting<'w> {
    walk: &'w Walk,
    ops: Operations,
    placed: FnId,
    locals: Vec<Atom>,
    inner: Option<RewrittenCall>,
}

#[derive(Clone, Copy)]
struct Placement {
    walked: usize,
    acc: usize,
    function: FnId,
}

#[derive(Clone, Copy)]
struct RewrittenCall {
    expr: ExprId,
    placement: Placement,
}

#[derive(Clone, Copy)]
pub(super) struct InnerCall {
    expr: ExprId,
    callee: FnId,
}

struct RecursiveCall {
    expr: ExprId,
    appended: Option<usize>,
    going: Option<Going>,
}

pub(super) struct WalkStep {
    pub id: FnId,
    pub walked: usize,
    pub acc: usize,
    pub rest: usize,
    pub empty: CtorId,
}

pub(super) struct StepEdits {
    pub appends: Vec<ExprId>,
    pub rounds: Vec<ExprId>,
    pub inner: Option<InnerCall>,
}

#[derive(Clone, Copy)]
struct RewrittenOperands {
    whole: Atom,
    replaced: Atom,
    next: Atom,
}

impl Rewriting<'_> {
    fn base(&self, program: &mut Program, level: usize) -> Body {
        copy::body(
            program,
            self.walk.nil.body,
            self.locals.clone(),
            level,
            None,
        )
    }

    fn step(&self, program: &mut Program, arity: usize) -> Body {
        let param = |at: usize| Atom(Local::at(at));
        let whole = param(self.walk.walked);
        let count = param(self.walk.acc);
        let mut scope = Scope::at(arity);
        let (replaced, next) = match self.walk.output {
            Output::Prefix(_) => {
                let args = program.terms.store_atoms(std::iter::once(count));
                let next = copy::push(program, &mut scope, Expr::Con(self.ops.succ, args));
                (count, next)
            }
            Output::Full(_) => {
                scope.level += 1;
                let args = program.terms.store_atoms(std::iter::once(whole));
                let size = copy::push(program, &mut scope, Expr::Call(self.ops.length, args));
                let args = program.terms.store_atoms([size, count].into_iter());
                let at = copy::push(program, &mut scope, Expr::Call(self.ops.monus, args));
                (at, param(arity))
            }
        };
        self.replace(
            program,
            scope,
            RewrittenOperands {
                whole,
                replaced,
                next,
            },
        )
    }

    fn replace(
        &self,
        program: &mut Program,
        mut scope: Scope,
        operands: RewrittenOperands,
    ) -> Body {
        let RewrittenOperands {
            whole, replaced, ..
        } = operands;
        let args = program.terms.store_atoms([whole, replaced].into_iter());
        let from = copy::push(program, &mut scope, Expr::Call(self.ops.drop, args));
        let mut inner = self.locals.clone();
        let level = scope.level;
        inner.extend((0..2).map(|at| Atom(Local::at(level + at))));
        let mut edit = |program: &mut Program, scope: &mut Scope, source: ExprId, expr: Expr| {
            rewritten(program, scope, self, source, expr, operands)
        };
        let taken = copy::body(
            program,
            self.walk.cons.body,
            inner,
            level + 2,
            Some(&mut edit),
        );
        let arms = [
            Arm {
                ctor: self.walk.empty,
                body: self.base(program, level),
            },
            Arm {
                ctor: self.walk.push,
                body: taken,
            },
        ];
        let arms = program.terms.store_arms(&arms);
        let result = copy::push(program, &mut scope, Expr::Match(from, arms));
        copy::close(program, scope, result)
    }
}

/// Read the element before replacing it so the temporary view can be released
/// before the write.
fn rewritten(
    program: &mut Program,
    scope: &mut Scope,
    rewriting: &Rewriting<'_>,
    source: ExprId,
    expr: Expr,
    RewrittenOperands {
        whole,
        replaced,
        next,
    }: RewrittenOperands,
) -> Expr {
    let walk = rewriting.walk;
    let Expr::Call(_, args) = expr else {
        return expr;
    };
    let mut going = program.atoms(args).to_vec();
    if walk.appends.contains(&source) {
        return Expr::Atom(going[1]);
    }
    if let Some(call) = rewriting.inner.filter(|call| call.expr == source) {
        going[call.placement.walked] = whole;
        going[call.placement.acc] = next;
        return Expr::Call(
            call.placement.function,
            program.terms.store_atoms(going.into_iter()),
        );
    }
    if !walk.rounds.contains(&source) {
        return expr;
    }
    let onto = if rewriting.inner.is_some() {
        going[walk.walked]
    } else {
        whole
    };
    let args = program
        .terms
        .store_atoms([onto, replaced, going[walk.acc]].into_iter());
    let written = copy::push(program, scope, Expr::Call(rewriting.ops.replace, args));
    going[walk.walked] = written;
    going[walk.acc] = next;
    Expr::Call(
        rewriting.placed,
        program.terms.store_atoms(going.into_iter()),
    )
}

impl Walk {
    /// Clip before the first write so even a shared input copies only the
    /// common prefix. Both empty arms must simply return the accumulator.
    fn entry(
        &self,
        program: &mut Program,
        id: FnId,
        recognised: &Recognised,
        ops: Operations,
        placed: FnId,
    ) -> FnId {
        let entry = program.declare_variant(id, "enter", |_| {});
        let clip = match self.output {
            Output::Full(_) => None,
            Output::Prefix(other) => {
                let ty = program.params(id)[other];
                let length = recognised
                    .sequence_over(program, SequenceOperation::Length, &[ty])
                    .filter(|&f| program.function(f).result == ops.count)
                    .unwrap_or_else(|| super::sequence::write_length(program, ty, ops.count));
                Some(Clip {
                    other,
                    length,
                    take: ops.take_for(program, recognised, self.list),
                })
            }
        };
        program.define(entry, |b, args| {
            let mut going = args.to_vec();
            going[self.acc] = if let Some(clip) = clip {
                let n = b.call(clip.length, &[args[clip.other]]);
                going[self.walked] = b.call(clip.take, &[args[self.walked], n]);
                b.con(ops.zero, &[])
            } else {
                b.call(ops.length, &[args[self.walked]])
            };
            b.call(placed, &going)
        });
        entry
    }
}

struct Clip {
    other: usize,
    length: FnId,
    take: FnId,
}

fn redirect(program: &mut Program, entries: &HashMap<FnId, (usize, FnId)>) {
    if entries.is_empty() {
        return;
    }
    let mut calls = Vec::new();
    for at in 0..program.functions().len() {
        let Some(body) = program.function(FnId::at(at)).body() else {
            continue;
        };
        let params = program.params(FnId::at(at)).len();
        let mut written = vec![None; params];
        find_empty_calls(program, entries, body, &mut written, &mut calls);
    }
    for (expr, entry) in calls {
        let Expr::Call(_, args) = program.expr(expr) else {
            unreachable!("a call found");
        };
        program.write(expr, Expr::Call(entry, args));
    }
}

fn find_empty_calls(
    program: &Program,
    entries: &HashMap<FnId, (usize, FnId)>,
    body: Body,
    written: &mut Vec<Option<ExprId>>,
    calls: &mut Vec<(ExprId, FnId)>,
) {
    let depth = written.len();
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        match program.expr(expr) {
            Expr::Call(callee, args) => {
                if let Some(&(acc, entry)) = entries.get(&callee) {
                    let argument = program.atoms(args)[acc];
                    let empty = written[argument.0.index()].is_some_and(|wrote| {
                        let ty = program.params(callee)[acc];
                        let Some(crate::sequence::SequenceConstructors { empty: nil, .. }) =
                            super::sequence::sequence(program, ty)
                        else {
                            return false;
                        };
                        match program.expr(wrote) {
                            Expr::Con(ctor, _) => ctor == nil,
                            Expr::Static(value) => program.constant(value).constructor() == nil,
                            _ => false,
                        }
                    });
                    if empty {
                        calls.push((expr, entry));
                    }
                }
            }
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    let fields = program.fields(arm.ctor).len();
                    written.extend(std::iter::repeat_n(None, fields));
                    find_empty_calls(program, entries, arm.body, written, calls);
                    written.truncate(written.len() - fields);
                }
            }
            _ => {}
        }
        written.push(Some(expr));
    }
    written.truncate(depth);
}
