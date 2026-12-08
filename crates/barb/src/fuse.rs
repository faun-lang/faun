//! Fuse a list producer with its sole consumer to avoid allocating the
//! intermediate list.
//!
//! Fusion can skip part of the producer when the consumer stops early, so both
//! definitions must reach no bodyless calls.

use super::program::FunctionBody;
use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::walk;
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeId, TypeShape,
};

/// Fusion requires the producer's result to have exactly one reader.
pub(crate) fn fuse(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut fusion = Fusion {
        pure: super::calls::pure(program, &recognised),
        recognised,
        producers: HashMap::default(),
        consumers: HashMap::default(),
        fused: HashMap::default(),
        prepends: HashMap::default(),
        as_lengths: HashMap::default(),
        within: FnId::at(0),
        reading: Vec::new(),
        program,
    };
    let mut bodies = Vec::new();
    let count = fusion.program.functions().len();
    for at in 0..count {
        let id = FnId::at(at);
        if fusion.recognised.is_recognised(id) {
            continue;
        }
        if let Some(rewritten) = fusion.rewrite_function(id) {
            bodies.push(FunctionBody::new(id, rewritten));
        }
    }
    fusion.program.replace_bodies(bodies);
    // Visit newly fused definitions because their steps can contain further
    // producer and consumer calls.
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
            fusion.consumers.remove(&id);
        }
    }
    // Inlining can restore a match extracted as a temporary consumer.
    fusion.reading.dedup();
    super::normalize::reinline(fusion.program, &fusion.reading);
}

/// Where revisiting stops in a program that had `count` definitions: a
/// fused definition past it is left as it was made. Fusion makes under a
/// fifth as many definitions as it reads in this repository's programs.
const fn revisited(count: usize) -> usize {
    count.saturating_mul(5).saturating_add(256)
}

#[derive(Clone, Copy)]
struct Producer {
    list: usize,
    acc: usize,
}

#[derive(Clone, Copy)]
struct Consumer {
    list: usize,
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

struct Pair {
    id: FnId,
    list: usize,
    /// The fused walk omits both parameters because the intermediate list never
    /// exists.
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
    fused: FnId,
}

#[derive(Clone, Copy)]
struct ConsumerStep {
    rest: Atom,
    step: Arm,
    empty: Arm,
}

#[derive(Clone)]
struct Deferred {
    callee: FnId,
    written: Vec<Atom>,
    args: Vec<Atom>,
}

struct Fusion<'a> {
    program: &'a mut Program,
    recognised: Recognised,
    pure: Vec<bool>,
    producers: HashMap<FnId, Option<Producer>>,
    consumers: HashMap<FnId, Option<Consumer>>,
    fused: HashMap<(FnId, FnId), FnId>,
    prepends: HashMap<TypeId, FnId>,
    as_lengths: HashMap<TypeId, FnId>,
    within: FnId,
    reading: Vec<FnId>,
}

/// An invalid local makes any accidental read fail validation.
const UNREAD: Atom = Atom(Local(u32::MAX));

/// The consumer can pass the rest only to another consumer call, which fusion
/// redirects.
const REST: Atom = Atom(Local(u32::MAX - 1));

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
        #[expect(
            clippy::needless_collect,
            reason = "asking whether a callee is a producer caches the answer, which the walk's borrow forbids"
        )]
        let callees: Vec<FnId> = walk::within(self.program, body)
            .filter_map(|id| match self.program.expr(id) {
                Expr::Call(callee, _) => Some(callee),
                _ => None,
            })
            .collect();
        callees
            .into_iter()
            .any(|callee| self.producer(callee).is_some() || self.reversal(callee))
    }

    /// Each recursive path reads the accumulator at most once and adds at most
    /// one element. A forward producer can also return early.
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
        let crate::sequence::SequenceConstructors { empty, push, .. } =
            walked(self.program, params[list])?;
        let arity = params.len();
        let [nil_arm, push_arm] = walk::split_arms(self.program, arms, empty, push)?;
        let (acc, ended) = match self.program.expr(nil_arm.body.tail) {
            Expr::Atom(Atom(acc)) => (acc.index(), None),
            Expr::Call(reverse, args) => {
                let &[Atom(acc), Atom(onto)] = self.program.atoms(args) else {
                    return None;
                };
                (acc.index(), Some((reverse, onto)))
            }
            _ => return None,
        };
        if acc >= arity || acc == list {
            return None;
        }
        let built = super::sequence::sequence(self.program, params[acc])?;
        if let Some((reverse, onto)) = ended {
            let ends = super::sequence::reverses(self.program, reverse)
                || self.recognised.sequences.get(reverse.index())
                    == Some(&Some(SequenceOperation::Prepend));
            let onto = walk::bound(self.program, nil_arm.body, arity, onto.index())?;
            if !ends || !self.empty_constant(onto, built.empty) {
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
        let mut append_paths = 0;
        for &RecursivePath {
            body: inner,
            base,
            args,
        } in &recursive_paths
        {
            let args = self.program.atoms(args);
            if args[acc].0.index() == acc {
                continue;
            }
            append_paths += 1;
            let pushed = walk::bound(self.program, inner, base, args[acc].0.index())?;
            // An unchanged element can be pushed in either direction without
            // changing a repeated sequence.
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
        (append_paths > 0 && reads == recursive_paths.len() + stops.paths + 1)
            .then_some(Producer { list, acc })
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
        self.pure[id.index()]
            && (id.index() >= self.recognised.operations.len()
                || !self.recognised.is_recognised(id))
    }

    /// The match must be the list's only reader, and each path may pass the
    /// rest to a consumer at most once.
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
        let walk::TopMatch {
            subject: list,
            arms,
        } = walk::top_match(self.program, body)?;
        let params = self.program.params(id);
        self.consumes(arms, params[list], params.len(), list, Some(id))
            .then_some(Consumer { list })
    }

    fn consumes(
        &mut self,
        arms: super::Range,
        ty: TypeId,
        at: usize,
        list: usize,
        own: Option<FnId>,
    ) -> bool {
        let Some(crate::sequence::SequenceConstructors {
            empty,
            push,
            recursive,
        }) = super::sequence::sequence(self.program, ty)
        else {
            return false;
        };
        let Some([nil_arm, push_arm]) = walk::split_arms(self.program, arms, empty, push) else {
            return false;
        };
        if self.reads(nil_arm.body, list) + self.reads(push_arm.body, list) != 0 {
            return false;
        }
        let rest = at + recursive;
        let consumer_calls = self.consumer_calls(
            push_arm.body,
            rest,
            own.map(|id| ConsumerInput { id, list }),
        );
        consumer_calls.len() == self.reads(push_arm.body, rest)
            && self.most_reads(push_arm.body, rest) <= 1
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
            // Only accept the current consumer or another nonproducer here so
            // continued fusion terminates.
            let taken = match own {
                Some(ConsumerInput { id, list }) if id == callee => Some(list),
                _ if self.producer(callee).is_some() => None,
                _ => self.consumer(callee).map(|Consumer { list }| list),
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

    fn empty_constant(&self, expr: ExprId, empty: super::CtorId) -> bool {
        match self.program.expr(expr) {
            Expr::Con(ctor, _) => ctor == empty,
            Expr::Static(value) => self.program.constant(value).constructor() == empty,
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => false,
        }
    }

    /// Every arm binds levels beyond this local, so its reads stay identifiable
    /// throughout the body.
    fn reads(&self, body: Body, level: usize) -> usize {
        walk::reads(self.program, walk::within(self.program, body), level)
    }

    /// An earlier arm can use the same level for a different binding.
    fn reads_after(&self, body: Body, base: usize, level: usize) -> usize {
        let later = &self.program.bindings(body.bindings)[level + 1 - base..];
        let exprs = walk::nested(self.program, later.iter().copied().chain([body.tail]));
        walk::reads(self.program, exprs, level)
    }

    /// The parameters are the producer's without its accumulator, followed by
    /// the consumer's without its list.
    fn fused(&mut self, producer: FnId, consumer: FnId) -> FnId {
        if let Some(&id) = self.fused.get(&(producer, consumer)) {
            return id;
        }
        let mut pair = self.declared(producer, consumer);
        self.fused.insert((producer, consumer), pair.id);
        self.fuse_pair(producer, consumer, &mut pair);
        pair.id
    }

    fn fuse_pair(&mut self, producer: FnId, consumer: FnId, pair: &mut Pair) {
        let p_body = self.program.function(producer).body().expect("a producer");
        let c_body = self.program.function(consumer).body().expect("a consumer");
        let walk::TopMatch { arms: p_arms, .. } =
            walk::top_match(self.program, p_body).expect("a producer's match");
        let walk::TopMatch { arms: c_arms, .. } =
            walk::top_match(self.program, c_body).expect("a consumer's match");
        let crate::sequence::SequenceConstructors { empty, push, .. } =
            walked(self.program, self.program.params(producer)[pair.list])
                .expect("a list or a number");
        let taken = self.program.params(consumer)[pair.taken];
        let sequence = super::sequence::sequence(self.program, taken).expect("a list");
        let [_, p_step] = walk::split_arms(self.program, p_arms, empty, push).expect("two arms");
        let [c_nil, c_step] = walk::split_arms(self.program, c_arms, sequence.empty, sequence.push)
            .expect("two arms");
        self.add_continuations(producer, pair, c_step.body, sequence.recursive);
        let step = ConsumerStep {
            rest: REST,
            step: c_step,
            empty: c_nil,
        };
        let mut arms = Vec::new();
        for arm in self.program.arms(p_arms).to_vec() {
            let body = if arm.ctor == empty {
                let locals = pair.c_locals.clone();
                copy::body(self.program, c_nil.body, locals, pair.arity, None)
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
            let Consumer { list } = self.consumers[&onward].expect("a consumer");
            let fused = self.fused(producer, onward);
            pair.onward.push(Continuation {
                consumer: onward,
                argument: list,
                fused,
            });
        }
    }

    fn declared(&mut self, producer: FnId, consumer: FnId) -> Pair {
        let Producer { list, acc } = self.producers[&producer].expect("a producer");
        let Consumer { list: taken } = self.consumers[&consumer].expect("a consumer");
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
                return self.pushing(pair, body, locals, scope, consumer);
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
                copy::into(self.program, consumer.empty.body, locals, &mut scope, None)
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
        ConsumerStep { rest, step, .. }: ConsumerStep,
    ) -> Body {
        let crate::sequence::SequenceConstructors { recursive, .. } =
            super::sequence::sequence(self.program, self.program.params(pair.consumer)[pair.taken])
                .expect("a list");
        let Expr::Call(_, again) = self.program.expr(body.tail) else {
            unreachable!("a producer's step calls itself")
        };
        let again = self.program.atoms(again).to_vec();
        let pushed = again[pair.acc].0.index() - locals.len();
        let bindings = self.program.bindings(body.bindings).to_vec();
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
        let recursive_args: Vec<_> = but(&again, pair.acc)
            .map(|atom| locals[atom.0.index()])
            .collect();
        let mut consumed = pair.c_locals.clone();
        consumed.extend((0..2).map(|at| if at == recursive { rest } else { element }));
        let onward = &pair.onward;
        let mut redirect = |program: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| {
            let Expr::Call(callee, args) = expr else {
                return expr;
            };
            let atoms = program.atoms(args).to_vec();
            let Some(continuation) = onward
                .iter()
                .find(|entry| entry.consumer == callee && atoms[entry.argument] == rest)
            else {
                return expr;
            };
            let mut going = recursive_args.clone();
            going.extend(but(&atoms, continuation.argument));
            Expr::Call(
                continuation.fused,
                program.terms.store_atoms(going.into_iter()),
            )
        };
        let result = copy::into(
            self.program,
            step.body,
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

    /// A numeric producer replaced by fusion still needs the original
    /// list-length bound; see `AS_LENGTH`.
    fn checked_length(
        &mut self,
        producer: FnId,
        Producer { list, acc }: Producer,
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

    fn reversed_twice(&self, call: &Deferred, body: Body, base: usize, level: usize) -> bool {
        let Some(onto) = walk::bound(self.program, body, base, call.written[1].0.index()) else {
            return false;
        };
        let Some(crate::sequence::SequenceConstructors { empty, .. }) =
            super::sequence::sequence(self.program, self.program.params(call.callee)[1])
        else {
            return false;
        };
        if !self.empty_constant(onto, empty) || self.reads_after(body, base, level) != 1 {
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
        copy::close(self.program, scope, result.atom)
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
        let bindings = self.program.bindings(body.bindings).to_vec();
        let mut deferred: HashMap<usize, Deferred> = HashMap::default();
        let count = bindings.len();
        for (at, &binding) in bindings
            .iter()
            .chain(std::iter::once(&body.tail))
            .enumerate()
        {
            let level = base + at;
            let expr = self.program.expr(binding);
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
                let value = if at < count && self.defers(&call, body, base, level) {
                    deferred.insert(level, call);
                    UNREAD
                } else {
                    let args = self.program.terms.store_atoms(call.args.into_iter());
                    copy::push(self.program, scope, Expr::Call(call.callee, args))
                };
                TypedAtom {
                    atom: value,
                    ty: self.program.function(callee).result,
                }
            } else if let Expr::Match(on, arms) = expr {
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
                        body: copy::close(self.program, arm_scope, result.atom),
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
                    atom: copy::expr(self.program, binding, &locals.atoms, scope, None),
                    ty,
                }
            };
            locals.atoms.push(value.atom);
            locals.types.push(value.ty);
        }
        TypedAtom {
            atom: locals.atoms.pop().expect("a body must produce a result"),
            ty: locals.types.pop().expect("a body must produce a result"),
        }
    }

    /// Extract the match as a function so it can participate in fusion like any
    /// other consumer.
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
        let Some(Consumer { list: taken }) = self.consumer(callee) else {
            return plain;
        };
        let Some(prior) = deferred.remove(&written[taken].0.index()) else {
            return plain;
        };
        let producer = self.producer(prior.callee).expect("deferred producers are");
        let acc = producer.acc;
        let fused = self.fused(prior.callee, callee);
        let written_args = but(&prior.written, acc)
            .chain(but(written, taken))
            .collect();
        let mut mapped: Vec<Atom> = but(&prior.args, acc).chain(but(args, taken)).collect();
        self.checked_length(prior.callee, producer, &mut mapped, scope);
        self.producers.remove(&fused);
        self.consumers.remove(&fused);
        Deferred {
            callee: fused,
            written: written_args,
            args: mapped,
        }
    }

    fn defers(&mut self, call: &Deferred, body: Body, base: usize, level: usize) -> bool {
        if self.reversal(call.callee) {
            return self.reversed_twice(call, body, base, level);
        }
        let Some(Producer { acc, .. }) = self.producer(call.callee) else {
            return false;
        };
        let Some(onto) = walk::bound(self.program, body, base, call.written[acc].0.index()) else {
            return false;
        };
        let Some(crate::sequence::SequenceConstructors { empty, .. }) =
            super::sequence::sequence(self.program, self.program.params(call.callee)[acc])
        else {
            return false;
        };
        if !self.empty_constant(onto, empty) || self.reads_after(body, base, level) != 1 {
            return false;
        }
        let built = self.program.function(call.callee).result;
        let mut rest = self.program.bindings(body.bindings)[level + 1 - base..].to_vec();
        rest.push(body.tail);
        rest.into_iter()
            .enumerate()
            .any(|(at, id)| match self.program.expr(id) {
                Expr::Call(callee, args) => {
                    let args = self.program.atoms(args).to_vec();
                    self.consumer(callee)
                        .is_some_and(|Consumer { list }| args[list].0.index() == level)
                }
                Expr::Match(on, arms) => {
                    on.0.index() == level && self.consumes(arms, built, level + 1 + at, level, None)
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
