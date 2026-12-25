//! Combines a function that builds a list with the only function that reads it,
//! so the list isn't built.
//!
//! If the reader stops early, the rest of the producer doesn't run. So both
//! must be pure.

pub(super) mod branches;
pub(super) mod carried;
mod exposed;
mod segments;
mod together;

use super::program::FunctionBody;
use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::walk;
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeId, TypeShape,
};

/// Fuses every producer whose list has exactly one reader.
pub(crate) fn fuse(program: &mut Program) {
    apply(program, None);
}

/// Fuses only the producers in `runs`, which the slice pass found.
pub(crate) fn runs(program: &mut Program, runs: &[FnId]) {
    apply(program, Some(runs));
}

fn apply(program: &mut Program, runs: Option<&[FnId]>) {
    let mut fusion = Fusion::new(program, runs);
    if runs.is_none() {
        fusion.expose();
    }
    let mut bodies = Vec::new();
    let count = fusion.program.functions().len();
    for at in 0..count {
        let id = FnId::at(at);
        if !fusion.is_recognised(id)
            && let Some(rewritten) = fusion.rewrite_function(id)
        {
            bodies.push(FunctionBody::new(id, rewritten));
        }
    }
    fusion.program.replace_bodies(bodies);
    revisit(&mut fusion, count);
    fusion.reading.dedup();
    super::normalize::reinline(fusion.program, &fusion.reading);
}

fn revisit(fusion: &mut Fusion<'_>, count: usize) {
    // The step of a fused definition can contain another producer and consumer.
    let mut read = count;
    while read < fusion.program.functions().len().min(revisited(count)) {
        let id = FnId::at(read);
        read += 1;
        if !fusion.fused.values().any(|&copy| copy == id) {
            continue;
        }
        if let Some(rewritten) = fusion.rewrite_function(id) {
            fusion.program.replace_body(id, rewritten);
            fusion.producers.remove(&id);
            fusion.segments.remove(&id);
            fusion.consumers.remove(&id);
        }
    }
}

/// Returns the number of definitions at which revisiting stops, for a program
/// that had `count`. Fused definitions after that aren't fused again.
///
/// In this repository's programs, fusion adds fewer than one definition for
/// every five.
const fn revisited(count: usize) -> usize {
    count.saturating_mul(5).saturating_add(256)
}

#[derive(Clone, Copy)]
struct Producer {
    list: usize,
    acc: usize,
    exact: bool,
}

#[derive(Clone, Copy)]
struct Consumer {
    list: usize,
    step: ConsumerStep,
}

#[derive(Clone, Copy)]
struct ConsumerInput {
    id: FnId,
    list: usize,
}

struct RecursivePath {
    body: Body,
    base: usize,
    args: super::Range,
}

struct StopCount {
    accumulator: usize,
    paths: usize,
}

#[derive(Clone)]
struct RewriteLocals {
    atoms: Vec<Atom>,
    types: Vec<TypeId>,
}

struct TypedAtom {
    atom: Atom,
    ty: TypeId,
}

struct OriginalCall {
    callee: FnId,
    args: Vec<Atom>,
}

impl OriginalCall {
    fn mapped(callee: FnId, args: &[Atom], locals: &[Atom]) -> Self {
        Self {
            callee,
            args: args.iter().map(|a| locals[a.0.index()]).collect(),
        }
    }

    fn emit(self, program: &mut Program, scope: &mut Scope) -> Atom {
        let args = program.terms.store_atoms(self.args.into_iter());
        copy::push(program, scope, Expr::Call(self.callee, args))
    }
}

struct Pair {
    id: FnId,
    list: usize,
    /// The fused definition has neither this parameter of the producer nor the
    /// consumer's `taken`, because they hold the list.
    acc: usize,
    taken: usize,
    consumer: FnId,
    p_locals: Vec<Atom>,
    c_locals: Vec<Atom>,
    arity: usize,
    onward: Vec<Continuation>,
}

struct Continuation {
    consumer: FnId,
    argument: usize,
    empty: Body,
    fused: FnId,
}

#[derive(Clone, Copy)]
struct ConsumerStep {
    recursive: usize,
    item: Body,
    empty: Body,
}

#[derive(Clone)]
struct Deferred {
    callee: FnId,
    written: Vec<Atom>,
    args: Vec<Atom>,
}

impl Deferred {
    fn mapped(self) -> OriginalCall {
        OriginalCall {
            callee: self.callee,
            args: self.args,
        }
    }
}

struct Fusion<'a> {
    runs: Option<&'a [FnId]>,
    program: &'a mut Program,
    recognised: Recognised,
    pure: Vec<bool>,
    producers: HashMap<FnId, Option<Producer>>,
    consumers: HashMap<FnId, Option<Consumer>>,
    fused: HashMap<(FnId, FnId), FnId>,
    segments: HashMap<FnId, Option<segments::Segments>>,
    groups: HashMap<Vec<FnId>, FnId>,
    prepends: HashMap<TypeId, FnId>,
    as_lengths: HashMap<TypeId, FnId>,
    within: FnId,
    reading: Vec<FnId>,
}

/// An invalid local makes any accidental read fail validation.
const UNREAD: Atom = Atom(Local(u32::MAX));

/// Stands for the rest of the list. A consumer only passes it to another call
/// of a consumer, and fusion replaces that call.
const REST: Atom = Atom(Local(u32::MAX - 1));

impl<'a> Fusion<'a> {
    fn new(program: &'a mut Program, runs: Option<&'a [FnId]>) -> Self {
        let recognised = program.recognised().clone();
        Self {
            runs,
            pure: program.graph().pure(program, &recognised),
            recognised,
            producers: HashMap::default(),
            consumers: HashMap::default(),
            fused: HashMap::default(),
            groups: HashMap::default(),
            segments: HashMap::default(),
            prepends: HashMap::default(),
            as_lengths: HashMap::default(),
            within: FnId::at(0),
            reading: Vec::new(),
            program,
        }
    }
}

impl Fusion<'_> {
    fn rewrite_function(&mut self, id: FnId) -> Option<Body> {
        let body = self.program.function(id).body()?;
        if !self.calls_a_producer(body) {
            return None;
        }
        let types = self.program.params(id).to_vec();
        let locals = (0..types.len()).map(|at| Atom(Local::at(at))).collect();
        self.within = id;
        Some(self.rewrite_body(body, locals, types))
    }

    fn calls_a_producer(&mut self, body: Body) -> bool {
        if let Some(runs) = self.runs {
            return walk::within(self.program, body).any(
                |expr| matches!(self.program.expr(expr), Expr::Call(id,_) if runs.contains(&id)),
            );
        }
        // `producer` caches its result, so it can't be called while the walk
        // borrows the program.
        let callees: Vec<FnId> = walk::within(self.program, body)
            .filter_map(|id| match self.program.expr(id) {
                Expr::Call(callee, _) => Some(callee),
                _ => None,
            })
            .collect();
        callees.into_iter().any(|callee| {
            self.producer(callee).is_some()
                || self.reversal(callee)
                || self.segments(callee).is_some()
        })
    }

    /// Returns the shape of `id` if it is a producer. On each recursive path,
    /// it reads the accumulator once and adds at most one element.
    ///
    /// A producer that returns the accumulator as it is, without reversing it,
    /// can also return early.
    fn producer(&mut self, id: FnId) -> Option<Producer> {
        if let Some(&known) = self.producers.get(&id) {
            return known;
        }
        let found = self.find_producer(id);
        self.producers.insert(id, found);
        found
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each condition of the producer shape is one early return, read in order"
    )]
    fn find_producer(&self, id: FnId) -> Option<Producer> {
        if !self.takes_part(id) {
            return None;
        }
        let body = self.program.function(id).body()?;
        let walk::TopMatch {
            subject: list,
            arms,
        } = walk::top_match(self.program, body)?;
        let params = self.program.params(id);
        let crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        } = walked(self.program, params[list])?;
        let arity = params.len();
        let [nil_arm, push_arm] = walk::split_arms(self.program, arms, empty, push)?;
        let (mut acc, ended) = match self.program.expr(nil_arm.body.tail) {
            Expr::Atom(Atom(acc)) => (acc.index(), None),
            Expr::Call(reverse, args) => {
                let &[Atom(acc), Atom(onto)] = self.program.atoms(args) else {
                    return None;
                };
                (acc.index(), Some((reverse, onto)))
            }
            _ => return None,
        };
        // A producer that reverses its result can push one last element just
        // before the reversal. Only the reversal may read the list with that
        // element.
        if acc >= arity && self.runs.is_some_and(|runs| runs.contains(&id)) {
            let (reverse, _) = ended?;
            if !super::sequence::reverses(self.program, reverse)
                || self.reads_after(nil_arm.body, arity, acc) != 1
            {
                return None;
            }
            let built = super::sequence::sequence(self.program, self.program.function(id).result)?;
            let binding = walk::bound(self.program, nil_arm.body, arity, acc)?;
            let Expr::Con(ctor, fields) = self.program.expr(binding) else {
                return None;
            };
            if ctor != built.push {
                return None;
            }
            acc = self.program.atoms(fields)[built.recursive].0.index();
        }
        if acc >= arity || acc == list {
            return None;
        }
        let built = super::sequence::sequence(self.program, params[acc])?;
        if let Some((reverse, onto)) = ended {
            let ends = super::sequence::reverses(self.program, reverse)
                || self.recognised.sequences.get(reverse.index())
                    == Some(&Some(SequenceOperation::Prepend));
            let onto = walk::bound(self.program, nil_arm.body, arity, onto.index())?;
            if !ends || self.program.constructor_of(onto) != Some(built.empty) {
                return None;
            }
        }
        let push_body = push_arm.body;
        let fields = self.program.fields(push).len();
        let mut recursive_paths = Vec::new();
        let mut stops = StopCount {
            accumulator: acc,
            paths: 0,
        };
        let stopping = ended.is_none().then_some(&mut stops);
        self.recursive_paths(
            id,
            push_body,
            arity + fields,
            &mut recursive_paths,
            stopping,
        )?;
        let reversed =
            ended.is_some_and(|(reverse, _)| super::sequence::reverses(self.program, reverse));
        let mut exact = ended.is_none() && stops.paths == 0;
        let mut append_paths = 0;
        for &RecursivePath {
            body: inner,
            base,
            args,
        } in &recursive_paths
        {
            let args = self.program.atoms(args);
            exact &= args[list].0.index() == arity + recursive && args[acc].0.index() != acc;
            if args[acc].0.index() == acc {
                continue;
            }
            append_paths += 1;
            let pushed = walk::bound(self.program, inner, base, args[acc].0.index())?;
            // If every step pushes the same value, the order of the elements
            // doesn't matter.
            let element = self.pushed_element(pushed, acc, built)?;
            let same = element.0.index() < arity && args[element.0.index()] == element;
            let in_order = if reversed {
                !self.appends(pushed)
            } else {
                self.appends(pushed) || (same && recursive_paths.len() == 1)
            };
            if !in_order || self.reads_after(inner, base, args[acc].0.index()) != 1 {
                return None;
            }
        }
        let reads = self.reads(push_body, acc) + self.reads(nil_arm.body, acc);
        (append_paths > 0 && reads == recursive_paths.len() + stops.paths + 1).then_some(Producer {
            list,
            acc,
            exact,
        })
    }

    fn recursive_paths(
        &self,
        id: FnId,
        body: Body,
        base: usize,
        recursive_paths: &mut Vec<RecursivePath>,
        mut stopping: Option<&mut StopCount>,
    ) -> Option<()> {
        let inner = base + self.program.bindings(body.bindings).len();
        match self.program.expr(body.tail) {
            Expr::Call(again, args)
                if again == id
                    && self.program.atoms(args).len() == self.program.params(id).len() =>
            {
                recursive_paths.push(RecursivePath { body, base, args });
                Some(())
            }
            Expr::Atom(Atom(result)) => {
                let stops = stopping?;
                (result.index() == stops.accumulator).then(|| stops.paths += 1)
            }
            Expr::Match(_, arms) => {
                for arm in self.program.arms(arms).to_vec() {
                    let fields = self.program.fields(arm.ctor).len();
                    let again = stopping.as_deref_mut();
                    self.recursive_paths(id, arm.body, inner + fields, recursive_paths, again)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn pushed_element(
        &self,
        expr: ExprId,
        acc: usize,
        crate::sequence::SequenceConstructors {
            push, recursive, ..
        }: crate::sequence::SequenceConstructors,
    ) -> Option<Atom> {
        match self.program.expr(expr) {
            Expr::Con(ctor, fields) => {
                let fields = self.program.atoms(fields);
                (ctor == push && fields[recursive].0.index() == acc).then(|| fields[1 - recursive])
            }
            Expr::Call(callee, args) => {
                let &[onto, element] = self.program.atoms(args) else {
                    return None;
                };
                let appends = self.recognised.sequences.get(callee.index())
                    == Some(&Some(SequenceOperation::Append));
                (appends && onto.0.index() == acc).then_some(element)
            }
            Expr::Atom(_) | Expr::Static(_) | Expr::Match(..) => None,
        }
    }

    fn appends(&self, expr: ExprId) -> bool {
        matches!(
            self.program.expr(expr),
            Expr::Call(callee, _) if self.recognised.sequences.get(callee.index())
                == Some(&Some(SequenceOperation::Append))
        )
    }

    fn takes_part(&self, id: FnId) -> bool {
        self.pure[id.index()] && !self.is_recognised(id)
    }

    /// Definitions that this pass wrote are newer than the recognized facts, so
    /// they have no entry there.
    fn is_recognised(&self, id: FnId) -> bool {
        id.index() < self.recognised.operations.len() && self.recognised.is_recognised(id)
    }

    /// Returns the shape of `id` if it is a consumer. Its match must be the
    /// only reader of the list, and each path may pass the rest to a consumer
    /// at most once.
    fn consumer(&mut self, id: FnId) -> Option<Consumer> {
        if let Some(&known) = self.consumers.get(&id) {
            return known;
        }
        self.consumers.insert(id, None);
        let found = self.find_consumer(id);
        self.consumers.insert(id, found);
        found
    }

    fn find_consumer(&mut self, id: FnId) -> Option<Consumer> {
        if !self.takes_part(id) {
            return None;
        }
        let body = self.program.function(id).body()?;
        let arity = self.program.params(id).len();
        let walk::TopMatch {
            subject: list,
            arms,
        } = self.consumer_match(body, arity)?;
        let ty = self.program.params(id)[list];
        let step = self.consumes(arms, ty, arity, list, Some(id))?;
        Some(Consumer { list, step })
    }

    // Specialization can leave unused constants before the match, which this
    // ignores. They are only removed from the copy, because removing them from
    // the definition here would change when later cleanup schedules other work.
    fn consumer_match(&mut self, body: Body, arity: usize) -> Option<walk::TopMatch> {
        if body.bindings.is_empty() || self.runs.is_none() {
            return walk::top_match(self.program, body);
        }
        let Expr::Match(on, _) = self.program.expr(body.tail) else {
            return None;
        };
        let bindings = self.program.bindings(body.bindings);
        if on.0.index() >= arity
            || bindings
                .iter()
                .any(|&id| !matches!(self.program.expr(id), Expr::Static(_)))
        {
            return None;
        }
        let limit = arity + bindings.len();
        if walk::within(self.program, body)
            .flat_map(|id| walk::operands(self.program, id))
            .any(|a| (arity..limit).contains(&a.0.index()))
        {
            return None;
        }
        let mut locals: Vec<_> = (0..arity).map(|i| Atom(Local::at(i))).collect();
        locals.resize(limit, UNREAD);
        let mut scope = Scope::at(arity);
        let result = copy::expr(self.program, body.tail, &locals, &mut scope, None);
        let body = copy::close(self.program, scope, result);
        walk::top_match(self.program, body)
    }

    fn consumes(
        &mut self,
        arms: super::Range,
        ty: TypeId,
        at: usize,
        list: usize,
        own: Option<FnId>,
    ) -> Option<ConsumerStep> {
        let crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        } = super::sequence::sequence(self.program, ty)?;
        let [nil_arm, push_arm] = walk::split_arms(self.program, arms, empty, push)?;
        if self.reads(nil_arm.body, list) + self.reads(push_arm.body, list) != 0 {
            return None;
        }
        let rest = at + recursive;
        let consumer_calls = self.consumer_calls(
            push_arm.body,
            rest,
            own.map(|id| ConsumerInput { id, list }),
        );
        (consumer_calls.len() == self.reads(push_arm.body, rest)
            && self.most_reads(push_arm.body, rest) <= 1)
            .then_some(ConsumerStep {
                recursive,
                item: push_arm.body,
                empty: nil_arm.body,
            })
    }

    fn consumer_calls(&mut self, body: Body, rest: usize, own: Option<ConsumerInput>) -> Vec<FnId> {
        let calls: Vec<_> = walk::within(self.program, body)
            .filter_map(|id| match self.program.expr(id) {
                Expr::Call(callee, args) => Some((callee, self.program.atoms(args).to_vec())),
                _ => None,
            })
            .collect();
        let mut consumer_calls = Vec::new();
        for (callee, args) in calls {
            // Only accept this consumer or one that isn't a producer. Otherwise
            // fusing one pair could go on creating new pairs forever.
            let taken = match own {
                Some(ConsumerInput { id, list }) if id == callee => Some(list),
                _ if self.producer(callee).is_some() => None,
                _ => self.consumer(callee).map(|Consumer { list, .. }| list),
            };
            let once = args.iter().filter(|atom| atom.0.index() == rest).count() == 1;
            if once && taken.is_some_and(|list| args[list].0.index() == rest) {
                consumer_calls.push(callee);
            }
        }
        consumer_calls
    }

    fn most_reads(&self, body: Body, level: usize) -> usize {
        let exprs = self
            .program
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail]);
        exprs
            .map(|&id| {
                let arms = match self.program.expr(id) {
                    Expr::Match(_, arms) => self.program.arms(arms).iter(),
                    _ => [].iter(),
                };
                let own = walk::operands(self.program, id).filter(|atom| atom.0.index() == level);
                own.count()
                    + arms
                        .map(|arm| self.most_reads(arm.body, level))
                        .max()
                        .unwrap_or(0)
            })
            .sum()
    }

    /// Counts the reads of local `level` in `body`. Every arm binds levels
    /// above this one, so no other local in the body has the same level.
    fn reads(&self, body: Body, level: usize) -> usize {
        walk::reads(self.program, walk::within(self.program, body), level)
    }

    /// Counts the reads of the binding at `level` in the rest of `body`. An
    /// earlier arm can use the same level for another local, so the bindings
    /// before it are skipped.
    fn reads_after(&self, body: Body, base: usize, level: usize) -> usize {
        let later = &self.program.bindings(body.bindings)[level + 1 - base..];
        let exprs = walk::nested(self.program, later.iter().copied().chain([body.tail]));
        walk::reads(self.program, exprs, level)
    }

    /// Returns the definition that fuses the two, and creates it if needed. Its
    /// parameters are the producer's without the accumulator, then the
    /// consumer's without the list.
    fn fused(&mut self, producer: FnId, consumer: FnId) -> FnId {
        if let Some(&id) = self.fused.get(&(producer, consumer)) {
            return id;
        }
        let mut pair = self.declared(producer, consumer);
        self.fused.insert((producer, consumer), pair.id);
        if self.producer(producer).is_some() {
            self.fuse_pair(producer, consumer, &mut pair);
        } else {
            self.join_segments(producer, &pair);
        }
        pair.id
    }

    fn fuse_pair(&mut self, producer: FnId, consumer: FnId, pair: &mut Pair) {
        let p_body = self.program.function(producer).body().expect("a producer");
        let mut step = self.consumers[&consumer].expect("a consumer").step;
        // In the fused step, the producer's work comes before the consumer
        // tests whether its state is final. Move that test to the front here,
        // and only in this copy, so that other readers can still be paired with
        // the whole fold.
        if let Some(item) = super::absorbing::branch(
            self.program,
            &self.pure,
            consumer,
            pair.taken,
            step.empty,
            step.item,
            2,
        ) {
            step.item = item;
        }
        let walk::TopMatch { arms: p_arms, .. } =
            walk::top_match(self.program, p_body).expect("a producer's match");
        let crate::sequence::SequenceConstructors { empty, push, .. } =
            walked(self.program, self.program.params(producer)[pair.list])
                .expect("a list or a number");
        let [_, p_step] = walk::split_arms(self.program, p_arms, empty, push).expect("two arms");
        self.add_continuations(producer, pair, step.item, step.recursive);
        let mut arms = Vec::new();
        for arm in self.program.arms(p_arms).to_vec() {
            let body = if arm.ctor == empty {
                self.finish(pair, arm.body, step)
            } else {
                self.step(pair, p_step, step)
            };
            arms.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = self.program.terms.store_arms(&arms);
        let tail = self
            .program
            .terms
            .push(Expr::Match(pair.p_locals[pair.list], arms));
        let body = self.program.terms.store_body(&[], tail);
        self.program.replace_body(pair.id, body);
    }

    fn finish(&mut self, pair: &Pair, body: Body, consumer: ConsumerStep) -> Body {
        if let Expr::Call(_, args) = self.program.expr(body.tail)
            && self.program.atoms(args)[0].0.index() != pair.acc
        {
            return self.pushing(
                pair,
                body,
                pair.p_locals.clone(),
                Scope::at(pair.arity),
                consumer,
                true,
            );
        }
        copy::body(
            self.program,
            consumer.empty,
            pair.c_locals.clone(),
            pair.arity,
            None,
        )
    }

    fn add_continuations(&mut self, producer: FnId, pair: &mut Pair, body: Body, recursive: usize) {
        let rest = self.program.params(pair.consumer).len() + recursive;
        for onward in self.consumer_calls(
            body,
            rest,
            Some(ConsumerInput {
                id: pair.consumer,
                list: pair.taken,
            }),
        ) {
            let Consumer { list, step } = self.consumers[&onward].expect("a consumer");
            let fused = self.fused(producer, onward);
            pair.onward.push(Continuation {
                consumer: onward,
                argument: list,
                empty: step.empty,
                fused,
            });
        }
    }

    fn producer_shape(&mut self, id: FnId) -> Producer {
        self.producer(id)
            .unwrap_or_else(|| self.segments[&id].expect("a segmented producer").outer)
    }

    fn declared(&mut self, producer: FnId, consumer: FnId) -> Pair {
        let Producer { list, acc, .. } = self.producer_shape(producer);
        let Consumer { list: taken, step } = self.consumers[&consumer].expect("a consumer");
        let mut params: Vec<_> = but(self.program.params(producer), acc).collect();
        let before = params.len();
        params.extend(but(self.program.params(consumer), taken));
        let name = format!(
            "{}+{}",
            self.program.name(self.program.function(producer).name),
            self.program.name(self.program.function(consumer).name)
        );
        let result = self.program.function(consumer).result;
        let id = self.program.declare(&name, &params, result);
        self.pure.push(true);
        let placed = |count: usize, skip: usize, from: usize| -> Vec<Atom> {
            (0..count)
                .map(|at| match at.cmp(&skip) {
                    std::cmp::Ordering::Less => Atom(Local::at(from + at)),
                    std::cmp::Ordering::Equal => UNREAD,
                    std::cmp::Ordering::Greater => Atom(Local::at(from + at - 1)),
                })
                .collect()
        };
        Pair {
            id,
            list,
            acc,
            taken,
            consumer,
            p_locals: placed(self.program.params(producer).len(), acc, 0),
            c_locals: placed(self.program.params(consumer).len(), taken, before),
            arity: params.len(),
            onward: vec![Continuation {
                consumer,
                argument: taken,
                empty: step.empty,
                fused: id,
            }],
        }
    }

    fn step(&mut self, pair: &Pair, p_step: Arm, consumer: ConsumerStep) -> Body {
        let arity = pair.arity;
        let fields = self.program.fields(p_step.ctor).len();
        let mut locals = pair.p_locals.clone();
        locals.extend((0..fields).map(|at| Atom(Local::at(arity + at))));
        self.step_body(pair, p_step.body, locals, arity + fields, consumer)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each way a producer's step ends is one arm of the match on its tail"
    )]
    fn step_body(
        &mut self,
        pair: &Pair,
        body: Body,
        mut locals: Vec<Atom>,
        level: usize,
        consumer: ConsumerStep,
    ) -> Body {
        let mut scope = Scope::at(level);
        let tail = self.program.expr(body.tail);
        if let Expr::Call(_, again) = tail {
            let again = self.program.atoms(again);
            if again[pair.acc].0.index() != pair.acc {
                return self.pushing(pair, body, locals, scope, consumer, false);
            }
        }
        for binding in self.program.bindings(body.bindings).to_vec() {
            let value = copy::expr(self.program, binding, &locals, &mut scope, None);
            locals.push(value);
        }
        let result = match tail {
            Expr::Call(_, again) => {
                let again = self.program.atoms(again).to_vec();
                self.skipping(pair, &again, &locals, &mut scope)
            }
            Expr::Match(on, arms) => {
                let mut rebuilt = Vec::new();
                for arm in self.program.arms(arms).to_vec() {
                    let fields = self.program.fields(arm.ctor).len();
                    let mut inner = locals.clone();
                    inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
                    let body =
                        self.step_body(pair, arm.body, inner, scope.level + fields, consumer);
                    rebuilt.push(Arm {
                        ctor: arm.ctor,
                        body,
                    });
                }
                let arms = self.program.terms.store_arms(&rebuilt);
                copy::push(
                    self.program,
                    &mut scope,
                    Expr::Match(locals[on.0.index()], arms),
                )
            }
            Expr::Atom(_) => {
                let locals = pair.c_locals.clone();
                copy::into(self.program, consumer.empty, locals, &mut scope, None)
            }
            _ => unreachable!(
                "a producer step must end in matches leading to a recursive call or a result"
            ),
        };
        copy::close(self.program, scope, result)
    }

    fn skipping(
        &mut self,
        pair: &Pair,
        again: &[Atom],
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let mut going = Vec::with_capacity(pair.arity);
        going.extend(but(again, pair.acc).map(|atom| locals[atom.0.index()]));
        going.extend(but(&pair.c_locals, pair.taken));
        let args = self.program.terms.store_atoms(going.into_iter());
        copy::push(self.program, scope, Expr::Call(pair.id, args))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the producer step, the element, and the consumer step are copied into one scope in order"
    )]
    fn pushing(
        &mut self,
        pair: &Pair,
        body: Body,
        mut locals: Vec<Atom>,
        mut scope: Scope,
        ConsumerStep {
            recursive, item, ..
        }: ConsumerStep,
        last: bool,
    ) -> Body {
        let Expr::Call(_, again) = self.program.expr(body.tail) else {
            unreachable!("a producer's step calls itself")
        };
        let again = self.program.atoms(again).to_vec();
        let bindings = self.program.bindings(body.bindings).to_vec();
        let pushed = again[if last { 0 } else { pair.acc }].0.index() - locals.len();
        for (at, &binding) in bindings.iter().enumerate() {
            let value = if at == pushed {
                UNREAD
            } else {
                copy::expr(self.program, binding, &locals, &mut scope, None)
            };
            locals.push(value);
        }
        let element = match self.program.expr(bindings[pushed]) {
            Expr::Con(_, fields) => self.program.atoms(fields)[1 - recursive],
            Expr::Call(_, args) => self.program.atoms(args)[1],
            _ => unreachable!("a producer pushes or appends"),
        };
        let element = locals[element.0.index()];
        let recursive_args = (!last).then(|| {
            but(&again, pair.acc)
                .map(|atom| locals[atom.0.index()])
                .collect::<Vec<_>>()
        });
        let mut consumed = pair.c_locals.clone();
        consumed.extend((0..2).map(|at| if at == recursive { REST } else { element }));
        let onward = &pair.onward;
        let mut redirect = |program: &mut Program, scope: &mut Scope, _: ExprId, expr: Expr| {
            let Expr::Call(callee, args) = expr else {
                return expr;
            };
            let atoms = program.atoms(args).to_vec();
            let Some(continuation) = onward
                .iter()
                .find(|entry| entry.consumer == callee && atoms[entry.argument] == REST)
            else {
                return expr;
            };
            let Some(mut going) = recursive_args.clone() else {
                // This was the last element, so the next consumer gets an empty
                // list.
                return Expr::Atom(copy::into(program, continuation.empty, atoms, scope, None));
            };
            going.extend(but(&atoms, continuation.argument));
            Expr::Call(
                continuation.fused,
                program.terms.store_atoms(going.into_iter()),
            )
        };
        let result = copy::into(
            self.program,
            item,
            consumed,
            &mut scope,
            Some(&mut redirect),
        );
        copy::close(self.program, scope, result)
    }

    fn prepended(
        &mut self,
        callee: FnId,
        prior: &Deferred,
        written: &[Atom],
        args: &[Atom],
    ) -> Deferred {
        debug_assert!(
            self.reversal(prior.callee),
            "only a reversal is deferred for one"
        );
        let ty = self.program.params(callee)[0];
        Deferred {
            callee: self.prepending(ty, callee),
            written: vec![prior.written[0], written[1]],
            args: vec![prior.args[0], args[1]],
        }
    }

    /// If a producer counts through a number, that number was also bound by the
    /// longest list the target can store. The fused loop must still check it;
    /// see `AS_LENGTH`.
    fn checked_length(
        &mut self,
        producer: FnId,
        Producer { list, acc, .. }: Producer,
        mapped: &mut [Atom],
        scope: &mut Scope,
    ) {
        let walks = self.program.params(producer)[list];
        if !matches!(
            super::type_shape(self.program, walks),
            TypeShape::Natural { .. }
        ) {
            return;
        }
        let at = if list < acc { list } else { list - 1 };
        let check = self.as_length(walks);
        let args = self.program.terms.store_atoms(std::iter::once(mapped[at]));
        mapped[at] = copy::push(self.program, scope, Expr::Call(check, args));
    }

    fn as_length(&mut self, ty: TypeId) -> FnId {
        if let Some(&id) = self.as_lengths.get(&ty) {
            return id;
        }
        let id = self.program.declare(super::split::AS_LENGTH, &[ty], ty);
        self.pure.push(true);
        self.as_lengths.insert(ty, id);
        id
    }

    fn prepends(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Prepend))
    }

    fn reversal(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::ReverseOnto))
    }

    fn concatenates(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Prepend))
    }

    fn reversed_twice(&self, call: &Deferred, body: Body, base: usize, level: usize) -> bool {
        let Some(onto) = walk::bound(self.program, body, base, call.written[1].0.index()) else {
            return false;
        };
        let Some(crate::sequence::SequenceConstructors { empty, .. }) =
            super::sequence::sequence(self.program, self.program.params(call.callee)[1])
        else {
            return false;
        };
        if self.program.constructor_of(onto) != Some(empty)
            || self.reads_after(body, base, level) != 1
        {
            return false;
        }
        let mut rest = self.program.bindings(body.bindings)[level + 1 - base..].to_vec();
        rest.push(body.tail);
        rest.into_iter().any(|id| {
            let Expr::Call(callee, args) = self.program.expr(id) else {
                return false;
            };
            (self.reversal(callee) || self.prepends(callee))
                && self.program.atoms(args)[0].0.index() == level
        })
    }

    fn prepending(&mut self, ty: TypeId, reverse: FnId) -> FnId {
        if let Some(&id) = self.prepends.get(&ty) {
            return id;
        }
        let found =
            self.recognised
                .sequence_over(self.program, SequenceOperation::Prepend, &[ty, ty]);
        let id = found.unwrap_or_else(|| {
            let id = super::sequence::write_prepend(self.program, ty, reverse);
            self.pure.push(true);
            id
        });
        self.prepends.insert(ty, id);
        id
    }

    fn rewrite_body(&mut self, body: Body, locals: Vec<Atom>, types: Vec<TypeId>) -> Body {
        let mut scope = Scope::at(locals.len());
        let locals = RewriteLocals {
            atoms: locals,
            types,
        };
        let result = self.rewrite_into(body, locals, &mut scope);
        self.close(scope, result.atom)
    }

    /// If `id` asks for the length of a list built from a number by exact
    /// producers, returns that number. An exact producer adds one element for
    /// each one it reads.
    ///
    /// The length query then doesn't count as a second reader of the list,
    /// which would prevent fusion.
    fn known_length(&mut self, body: Body, base: usize, id: ExprId) -> Option<Atom> {
        let Expr::Call(length, args) = self.program.expr(id) else {
            return None;
        };
        if self.recognised.sequences.get(length.index()) != Some(&Some(SequenceOperation::Length)) {
            return None;
        }
        let mut value = self.program.atoms(args)[0];
        // Only do this if the list also has a consumer. Fusing with the
        // consumer keeps the check that the length fits the target.
        if value.0.index() < base
            || !self.has_consumer(body, base, value.0.index(), self.program.params(length)[0])
        {
            return None;
        }
        loop {
            let binding = walk::bound(self.program, body, base, value.0.index())?;
            let Expr::Call(f, args) = self.program.expr(binding) else {
                return None;
            };
            let producer = self.seeded(f, body, base, |p, i| p.atoms(args)[i])?;
            if !producer.exact {
                return None;
            }
            value = self.program.atoms(args)[producer.list];
            if self.program.params(f)[producer.list] == self.program.function(length).result {
                return Some(value);
            }
        }
    }

    fn lengths(&mut self, body: Body, base: usize) -> Body {
        let mut bindings = None;
        for i in 0..body.bindings.len() {
            let id = self.program.bindings(body.bindings)[i];
            if let Some(count) = self.known_length(body, base, id) {
                let updated =
                    bindings.get_or_insert_with(|| self.program.bindings(body.bindings).to_vec());
                updated[i] = self.program.terms.push(Expr::Atom(count));
            }
        }
        if let Some(updated) = bindings {
            self.program.terms.store_body(&updated, body.tail)
        } else {
            body
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one walk rewrites calls and rebuilds arms, sharing the deferred producers"
    )]
    fn rewrite_into(
        &mut self,
        body: Body,
        mut locals: RewriteLocals,
        scope: &mut Scope,
    ) -> TypedAtom {
        let base = locals.atoms.len();
        let body = self.lengths(body, base);
        let bindings = self.program.bindings(body.bindings).to_vec();
        let mut deferred: HashMap<usize, Deferred> = HashMap::default();
        let mut reads = None;
        let count = bindings.len();
        let mut pending = None;
        for (at, &binding) in bindings
            .iter()
            .chain(std::iter::once(&body.tail))
            .enumerate()
        {
            let level = base + at;
            let expr = self.program.expr(binding);
            let outer = self
                .program
                .terms
                .write_at(self.program.terms.place(binding));
            if let Some((source, reader, taken)) = pending
                && reader == at
            {
                let Expr::Call(callee, args) = expr else {
                    unreachable!("a reader")
                };
                let call = OriginalCall::mapped(callee, self.program.atoms(args), &locals.atoms);
                let result = self.through(
                    bindings[source],
                    &locals.atoms[..base + source],
                    scope,
                    &call,
                    taken,
                );
                self.program.terms.resume(outer);
                locals.atoms.push(result);
                locals.types.push(self.program.function(callee).result);
                pending = None;
                continue;
            }
            let called = match expr {
                Expr::Call(callee, args) => Some(OriginalCall {
                    callee,
                    args: self.program.atoms(args).to_vec(),
                }),
                Expr::Match(on, _) if deferred.contains_key(&on.0.index()) => {
                    Some(self.outlined(binding, &locals.types))
                }
                _ => None,
            };
            let value = if let Some(OriginalCall {
                callee,
                args: written,
            }) = called
            {
                let mapped: Vec<_> = written.iter().map(|a| locals.atoms[a.0.index()]).collect();
                let call = self.fusing(
                    Deferred {
                        callee,
                        written,
                        args: mapped,
                    },
                    &mut deferred,
                    scope,
                );
                let value = if at < count && self.defers(&call, body, base, level, &mut reads) {
                    deferred.insert(level, call);
                    UNREAD
                } else {
                    call.mapped().emit(self.program, scope)
                };
                TypedAtom {
                    atom: value,
                    ty: self.program.function(callee).result,
                }
            } else if let Expr::Match(on, arms) = expr {
                if at < count
                    && let Some((reader, taken)) = self.reader(body, base, at, arms)
                {
                    pending = Some((at, reader, taken));
                    locals.atoms.push(UNREAD);
                    locals
                        .types
                        .push(typed(self.program, binding, &locals.types));
                    self.program.terms.resume(outer);
                    continue;
                }
                let mut rebuilt = Vec::new();
                let mut result_type = None;
                for arm in self.program.arms(arms).to_vec() {
                    let fields = self.program.fields(arm.ctor);
                    let mut inner = locals.clone();
                    inner
                        .atoms
                        .extend((0..fields.len()).map(|at| Atom(Local::at(scope.level + at))));
                    inner.types.extend_from_slice(fields);
                    let mut arm_scope = Scope::at(scope.level + fields.len());
                    let result = self.rewrite_into(arm.body, inner, &mut arm_scope);
                    result_type = Some(result.ty);
                    rebuilt.push(Arm {
                        ctor: arm.ctor,
                        body: self.close(arm_scope, result.atom),
                    });
                }
                let arms = self.program.terms.store_arms(&rebuilt);
                let value = copy::push(
                    self.program,
                    scope,
                    Expr::Match(locals.atoms[on.0.index()], arms),
                );
                TypedAtom {
                    atom: value,
                    ty: result_type.expect("a match has an arm"),
                }
            } else {
                let ty = typed(self.program, binding, &locals.types);
                TypedAtom {
                    // An unused construction may mention a producer whose call
                    // is deferred to its only live reader, so don't copy it.
                    atom: if matches!(expr, Expr::Con(..))
                        && reads.as_ref().and_then(|r| r.get(at)) == Some(&0)
                    {
                        UNREAD
                    } else {
                        copy::expr(self.program, binding, &locals.atoms, scope, None)
                    },
                    ty,
                }
            };
            self.program.terms.resume(outer);
            locals.atoms.push(value.atom);
            locals.types.push(value.ty);
        }
        TypedAtom {
            atom: locals.atoms.pop().expect("a body must produce a result"),
            ty: locals.types.pop().expect("a body must produce a result"),
        }
    }

    // Finds the only reader of the match at binding `at`, if an arm of the
    // match ends with a producer. Returns the reader's position and the
    // argument that takes the list. The match is then moved to the reader, so
    // no call or match may come between them.
    fn reader(
        &mut self,
        body: Body,
        base: usize,
        at: usize,
        arms: super::Range,
    ) -> Option<(usize, usize)> {
        self.runs?;
        let bindings = self.program.bindings(body.bindings);
        let (next, &id) = bindings
            .iter()
            .chain([&body.tail])
            .enumerate()
            .skip(at + 1)
            .find(|(_, id)| matches!(self.program.expr(**id), Expr::Call(..) | Expr::Match(..)))?;
        let Expr::Call(callee, args) = self.program.expr(id) else {
            return None;
        };
        let Consumer { list, .. } = self.consumer(callee)?;
        let level = base + at;
        (self.program.atoms(args)[list].0.index() == level
            && self.reads_after(body, base, level) == 1
            && self.producing_arm(arms, level))
        .then_some((next, list))
    }

    fn producing_arm(&mut self, arms: super::Range, level: usize) -> bool {
        self.program.arms(arms).to_vec().into_iter().any(|arm| {
            let base = level + self.program.fields(arm.ctor).len();
            match self.program.expr(arm.body.tail) {
                Expr::Match(_, inner) => {
                    self.producing_arm(inner, base + self.program.bindings(arm.body.bindings).len())
                }
                Expr::Call(id, args) => self
                    .seeded(id, arm.body, base, |p, i| p.atoms(args)[i])
                    .is_some(),
                _ => false,
            }
        })
    }

    /// Copies the match `id` into `scope` and passes the result of each arm to
    /// `reader`. If an arm ends with a producer that starts from an empty list,
    /// the producer is fused with the reader.
    fn through(
        &mut self,
        id: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
        reader: &OriginalCall,
        taken: usize,
    ) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(id) else {
            unreachable!("a match")
        };
        let mut rebuilt = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|i| Atom(Local::at(scope.level + i))));
            let base = inner.len();
            let mut nest = Scope::at(scope.level + fields);
            for binding in self.program.bindings(arm.body.bindings).to_vec() {
                inner.push(copy::expr(self.program, binding, &inner, &mut nest, None));
            }
            let tail = arm.body.tail;
            let result = match self.program.expr(tail) {
                Expr::Match(..) => self.through(tail, &inner, &mut nest, reader, taken),
                Expr::Call(id, args)
                    if let Some(producer) =
                        self.seeded(id, arm.body, base, |p, i| p.atoms(args)[i]) =>
                {
                    let call = OriginalCall::mapped(id, self.program.atoms(args), &inner);
                    self.combine(&call, producer, reader, taken, &mut nest)
                        .emit(self.program, &mut nest)
                }
                _ => {
                    let mut args = reader.args.clone();
                    args[taken] = copy::expr(self.program, tail, &inner, &mut nest, None);
                    let args = self.program.terms.store_atoms(args.into_iter());
                    copy::push(self.program, &mut nest, Expr::Call(reader.callee, args))
                }
            };
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body: copy::close(self.program, nest, result),
            });
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
    }

    /// Moves the match `id` into a new function, so that it can be fused like
    /// any other consumer.
    fn outlined(&mut self, id: ExprId, types: &[TypeId]) -> OriginalCall {
        let Expr::Match(on, arms) = self.program.expr(id) else {
            unreachable!("only a match is outlined")
        };
        let mut read = vec![on.0.index()];
        for arm in self.program.arms(arms) {
            let operands = walk::within(self.program, arm.body)
                .flat_map(|expr| walk::operands(self.program, expr))
                .map(|atom| atom.0.index());
            read.extend(operands.filter(|&at| at < types.len()));
        }
        read[1..].sort_unstable();
        read.dedup();
        let mut map = vec![UNREAD; types.len()];
        for (at, &level) in read.iter().enumerate() {
            map[level] = Atom(Local::at(at));
        }
        let params: Vec<_> = read.iter().map(|&level| types[level]).collect();
        let name = format!(
            "{}.read",
            self.program.name(self.program.function(self.within).name)
        );
        let reader = self
            .program
            .declare(&name, &params, typed(self.program, id, types));
        self.pure.push(true);
        self.reading.push(self.within);
        let mut inner = Scope::at(params.len());
        let result = copy::expr(self.program, id, &map, &mut inner, None);
        let body = copy::close(self.program, inner, result);
        self.program.replace_body(reader, body);
        OriginalCall {
            callee: reader,
            args: read
                .into_iter()
                .map(|level| Atom(Local::at(level)))
                .collect(),
        }
    }

    fn fusing(
        &mut self,
        plain: Deferred,
        deferred: &mut HashMap<usize, Deferred>,
        scope: &mut Scope,
    ) -> Deferred {
        let Deferred {
            callee,
            ref written,
            ref args,
        } = plain;
        if self.reversal(callee)
            && let Some(prior) = deferred.remove(&written[0].0.index())
        {
            return self.prepended(callee, &prior, written, args);
        }
        if self.prepends(callee)
            && let Some(prior) = deferred.remove(&written[0].0.index())
        {
            return Deferred {
                callee: prior.callee,
                written: vec![prior.written[0], written[1]],
                args: vec![prior.args[0], args[1]],
            };
        }
        let Some(Consumer { list: taken, .. }) = self.consumer(callee) else {
            return plain;
        };
        let Some(prior) = deferred.remove(&written[taken].0.index()) else {
            return plain;
        };
        let producer = self.producer_shape(prior.callee);
        let acc = producer.acc;

        let written_args = but(&prior.written, acc)
            .chain(but(written, taken))
            .collect();
        let combined = self.combine(&prior.mapped(), producer, &plain.mapped(), taken, scope);
        Deferred {
            callee: combined.callee,
            written: written_args,
            args: combined.args,
        }
    }

    fn combine(
        &mut self,
        source: &OriginalCall,
        producer: Producer,
        reader: &OriginalCall,
        taken: usize,
        scope: &mut Scope,
    ) -> OriginalCall {
        let fused = self.fused(source.callee, reader.callee);
        let mut args: Vec<Atom> = but(&source.args, producer.acc)
            .chain(but(&reader.args, taken))
            .collect();
        self.checked_length(source.callee, producer, &mut args, scope);
        self.producers.remove(&fused);
        self.consumers.remove(&fused);
        OriginalCall {
            callee: fused,
            args,
        }
    }

    fn seeded(
        &mut self,
        id: FnId,
        body: Body,
        base: usize,
        argument: impl FnOnce(&Program, usize) -> Atom,
    ) -> Option<Producer> {
        if self.runs.is_some_and(|runs| !runs.contains(&id)) {
            return None;
        }
        let producer = self.producer(id)?;
        self.empty_seed(
            id,
            producer,
            body,
            base,
            argument(self.program, producer.acc),
        )
    }

    fn empty_seed(
        &self,
        id: FnId,
        producer: Producer,
        body: Body,
        base: usize,
        seed: Atom,
    ) -> Option<Producer> {
        let onto = walk::bound(self.program, body, base, seed.0.index())?;
        let sequence =
            super::sequence::sequence(self.program, self.program.params(id)[producer.acc])?;
        (self.program.constructor_of(onto) == Some(sequence.empty)).then_some(producer)
    }

    fn defers(
        &mut self,
        call: &Deferred,
        body: Body,
        base: usize,
        level: usize,
        reads: &mut Option<Vec<usize>>,
    ) -> bool {
        if self.runs.is_none() && self.reversal(call.callee) {
            return self.reversed_twice(call, body, base, level);
        }
        if self
            .seeded(call.callee, body, base, |_, i| call.written[i])
            .is_none()
        {
            return self.runs.is_none() && self.reads_segments(call, body, base, level);
        }
        if reads.get_or_insert_with(|| walk::live_reads(self.program, body, base))[level - base]
            != 1
        {
            return false;
        }
        self.has_consumer(body, base, level, self.program.function(call.callee).result)
    }

    fn has_consumer(&mut self, body: Body, base: usize, level: usize, built: TypeId) -> bool {
        let mut rest = self.program.bindings(body.bindings)[level + 1 - base..].to_vec();
        rest.push(body.tail);
        rest.into_iter()
            .enumerate()
            .any(|(at, id)| match self.program.expr(id) {
                Expr::Call(callee, args) => {
                    let args = self.program.atoms(args).to_vec();
                    self.consumer(callee)
                        .is_some_and(|Consumer { list, .. }| args[list].0.index() == level)
                }
                Expr::Match(on, arms) => {
                    on.0.index() == level
                        && self
                            .consumes(arms, built, level + 1 + at, level, None)
                            .is_some()
                }
                _ => false,
            })
    }
}

fn walked(program: &Program, ty: TypeId) -> Option<crate::sequence::SequenceConstructors> {
    match super::type_shape(program, ty) {
        TypeShape::Natural {
            empty,
            push,
            recursive,
        }
        | TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } => Some(crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        }),
        _ => None,
    }
}

fn typed(program: &Program, id: ExprId, types: &[TypeId]) -> TypeId {
    match program.expr(id) {
        Expr::Atom(atom) => types[atom.0.index()],
        Expr::Static(value) => program.constant(value).owner(),
        Expr::Con(ctor, _) => program.ctor(ctor).owner,
        Expr::Call(callee, _) => program.function(callee).result,
        Expr::Match(_, arms) => {
            let arm = program.arms(arms)[0];
            let mut inner = types.to_vec();
            inner.extend_from_slice(program.fields(arm.ctor));
            for &binding in program.bindings(arm.body.bindings) {
                let ty = typed(program, binding, &inner);
                inner.push(ty);
            }
            typed(program, arm.body.tail, &inner)
        }
    }
}

fn but<T: Copy>(items: &[T], skip: usize) -> impl Iterator<Item = T> + '_ {
    items
        .iter()
        .enumerate()
        .filter(move |&(at, _)| at != skip)
        .map(|(_, &item)| item)
}
