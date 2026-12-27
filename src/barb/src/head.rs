//! Build only the start of a list when that is all its reader needs.
//!
//! ```text
//! leaves(tree) = match tree                  leaves.head(tree) = match tree
//!   Leaf(x) -> [x]                             Leaf(x) -> [x]
//!   Node(l, r) ->                    =>        Node(l, r) ->
//!     prepend(leaves(l), leaves(r))              left = leaves.head(l)
//! first(leaves(tree))                            right = leaves.head(r)
//!                                                match left { [] -> right; _ -> left }
//!                                            first(leaves.head(tree))
//! ```
//!
//! If only the first element of a list is read, the second half of a join
//! matters only when the first half is empty. The copy still binds both halves.
//! `cleanup` later moves the second into the arm that reads it.
//!
//! If a function walks the list before the first element is read, the copy
//! includes the walk and returns the walk's result. On a joined list, the walk
//! must return its result for the first half unless it found nothing there. A
//! search does this, and so does a filter or map of which only the first
//! element is read.
//!
//! Only pure definitions are copied, because the program must not be able to
//! observe the skipped work.

use super::partial::{self, Branch, Call, Domain};
use super::pure::Pure;
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap as HashMap;

use super::program::FunctionBody;
use super::recognised::Recognised;
use super::sequence::{SequenceConstructors, sequence};
use super::walk;
use super::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range, SequenceOperation};
use super::{Scope, copy};

pub(crate) fn heads(program: &mut Program) {
    let recognised = program.recognised();
    let sites = sites(program, &recognised);
    if sites.is_empty() {
        return;
    }
    let count = program.functions().len();
    let readings: BTreeSet<Reading> = sites.values().copied().collect();
    let copies = readings
        .into_iter()
        .map(|reading| (reading, declared(program, reading)))
        .collect();
    let rewrite = Rewrite {
        recognised: &recognised,
        sites: &sites,
        copies: &copies,
    };
    let mut bodies: Vec<_> = copies
        .keys()
        .map(|&reading| rewrite.copy_of(program, reading))
        .collect();
    for id in (0..count).map(FnId::at) {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        if walk::within(program, body).any(|expr| sites.contains_key(&expr)) {
            let arity = program.params(id).len();
            let body = copy::body(
                program,
                body,
                params(arity),
                arity,
                Some(&mut rewrite.edit()),
            );
            bodies.push(FunctionBody::new(id, body));
        }
    }
    program.replace_bodies(bodies);
}

fn params(count: usize) -> Vec<Atom> {
    (0..count).map(Atom::at).collect()
}

/// A definition that returns a list, and the reader of that list.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Reading {
    producer: FnId,
    /// The function that walks the list, or `None` if the first element is read
    /// directly.
    walker: Option<Walker>,
    /// The constructor that the reader returns for an empty list.
    nothing: CtorId,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Walker {
    walk: FnId,
    list: usize,
    /// The parameter that the walk appends its results to. It starts empty.
    built: Option<usize>,
}

impl Walker {
    /// Returns the arguments of the walk that the copy also takes. They follow
    /// the producer's arguments.
    fn kept<T: Copy>(self, args: &[T]) -> impl Iterator<Item = T> {
        args.iter()
            .enumerate()
            .filter(move |&(at, _)| at != self.list && Some(at) != self.built)
            .map(|(_, &arg)| arg)
    }
}

/// Declares the copy of the producer for `reading`, without a body.
fn declared(program: &mut Program, reading: Reading) -> FnId {
    let producer = program.function(reading.producer);
    let own = program.name(producer.name);
    let mut params = program.params(reading.producer).to_vec();
    let (name, result) = reading.walker.map_or_else(
        || (format!("{own}.head"), producer.result),
        |walker| {
            let walk = program.function(walker.walk);
            params.extend(walker.kept(program.params(walker.walk)));
            (format!("{own}+{}", program.name(walk.name)), walk.result)
        },
    );
    program.declare(&name, &params, result)
}

/// Finds the calls to replace. If the first element is read directly, that is
/// the call that builds the list. Otherwise it is the call that walks the list.
fn sites(program: &Program, recognised: &Recognised) -> HashMap<ExprId, Reading> {
    let mut finder = Finder {
        program,
        recognised,
        pure: Pure::of(program),
        sites: HashMap::default(),
    };
    for id in (0..program.functions().len()).map(FnId::at) {
        if !recognised.is_recognised(id)
            && let Some(body) = program.function(id).body()
        {
            finder.find(body, program.params(id).len());
        }
    }
    finder.sites
}

struct Finder<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    pure: Pure,
    sites: HashMap<ExprId, Reading>,
}

impl Finder<'_> {
    fn find(&mut self, body: Body, base: usize) {
        let mut exprs = self.program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        for (at, &id) in exprs.iter().enumerate() {
            match self.program.expr(id) {
                Expr::Call(producer, _) if self.joins_last(producer) => {
                    let site = self.reading(&exprs, base, at, producer);
                    self.sites.extend(site);
                }
                Expr::Match(_, arms) => {
                    for arm in self.program.arms(arms) {
                        let fields = self.program.fields(arm.ctor).len();
                        self.find(arm.body, base + at + fields);
                    }
                }
                _ => {}
            }
        }
    }

    fn takes_part(&self, id: FnId) -> bool {
        self.pure.contains(id) && !self.recognised.is_recognised(id)
    }

    /// Returns whether `id` returns a join of two lists on some path.
    fn joins_last(&self, id: FnId) -> bool {
        let program = self.program;
        self.takes_part(id)
            && program.function(id).body().is_some_and(|body| {
                super::flow::tails(program, body)
                    .iter()
                    .any(|&tail| joined(program, self.recognised, tail).is_some())
            })
    }

    /// Returns the reader of the list that `producer` returns at `exprs[at]`,
    /// if the reader needs only its first result.
    fn reading(
        &self,
        exprs: &[ExprId],
        base: usize,
        at: usize,
        producer: FnId,
    ) -> Option<(ExprId, Reading)> {
        let program = self.program;
        let level = base + at;
        let later = &exprs[at + 1..];
        let list = sequence(program, program.function(producer).result)?;
        if self.reads_first(later, level, list) {
            let reading = Reading {
                producer,
                walker: None,
                nothing: list.empty,
            };
            return Some((exprs[at], reading));
        }
        if walk::reads(program, walk::nested(program, later.iter().copied()), level) != 1 {
            return None;
        }
        let (call, walk, args, list) = (at + 1..exprs.len()).find_map(|call| {
            let (walk, args) = program.expr(exprs[call]).call()?;
            let args = program.atoms(args);
            let list = args.iter().position(|arg| arg.0.index() == level)?;
            Some((call, walk, args, list))
        })?;
        let (walker, nothing) = self.walker(walk, list)?;
        if let Some(built) = walker.built {
            let start = args[built].0.index().checked_sub(base)?;
            let result = sequence(program, program.function(walk).result)?;
            if program.constructor_of(*exprs.get(start)?) != Some(nothing)
                || !self.reads_first(&exprs[call + 1..], base + call, result)
            {
                return None;
            }
        }
        let reading = Reading {
            producer,
            walker: Some(walker),
            nothing,
        };
        Some((exprs[call], reading))
    }

    /// Returns whether `later` reads only the first element of the list at
    /// `level`. `later` has the expressions after the one that binds the list.
    fn reads_first(&self, later: &[ExprId], level: usize, list: SequenceConstructors) -> bool {
        let program = self.program;
        let mut firsts = 0;
        for (at, &id) in later.iter().enumerate() {
            let Expr::Match(on, arms) = program.expr(id) else {
                continue;
            };
            if on.0.index() != level {
                continue;
            }
            let Some([_, step]) = walk::split_arms(program, arms, list.empty, list.push) else {
                return false;
            };
            let rest = level + 1 + at + list.recursive;
            if walk::reads(program, walk::within(program, step.body), rest) != 0 {
                return false;
            }
            firsts += 1;
        }
        let reads = walk::reads(program, walk::nested(program, later.iter().copied()), level);
        firsts > 0 && reads == firsts
    }

    /// Returns `walk` as a walker of its parameter `list`, and its result for
    /// an empty list. Returns `None` if the walk can't be moved into a join.
    fn walker(&self, walk: FnId, list: usize) -> Option<(Walker, CtorId)> {
        if !self.takes_part(walk) {
            return None;
        }
        let program = self.program;
        let function = program.function(walk);
        let params = program.params(walk);
        let input = walk::spine(program, walk)?;
        if input.subject != list || program.fields(input.step.ctor).len() != 2 {
            return None;
        }
        let empty = input.done.body.tail;
        let (built, nothing) = match program.expr(empty) {
            Expr::Atom(Atom(built)) => {
                let built = built.index();
                let is_result = params.get(built) == Some(&function.result);
                if !is_result || built == list {
                    return None;
                }
                (Some(built), sequence(program, function.result)?.empty)
            }
            _ => (None, program.constructor_of(empty)?),
        };
        let walker = Walker { walk, list, built };
        let mut proof = Steps {
            program,
            recognised: self.recognised,
            walker,
            nothing,
        };
        let args = walker.inputs(params.len(), input.recursive);
        let result = partial::inspect(program, &mut proof, input.step.body, args)?;
        (result == Source::Answer).then_some((walker, nothing))
    }
}

/// Splitting a join changes the input, its tail and the accumulator.
/// Only the current element and the other arguments can be inspected.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Whole,
    Rest,
    Built,
    Parameter(usize),
    Other,
    /// Found a nonempty result, or continued on the tail.
    Answer,
}

impl Source {
    const fn independent(&self) -> bool {
        matches!(self, Self::Other | Self::Parameter(_))
    }
}

impl Walker {
    /// The recursive call advances exactly one step and preserves every
    /// parameter except the list and its append-only accumulator.
    fn next(self, at: usize) -> Source {
        if at == self.list {
            Source::Rest
        } else if self.built == Some(at) {
            Source::Built
        } else {
            Source::Parameter(at)
        }
    }

    fn inputs(self, arity: usize, tail: usize) -> impl ExactSizeIterator<Item = Source> {
        (0..arity + 2).map(move |at| {
            if at == self.list {
                Source::Whole
            } else if at < arity {
                self.next(at)
            } else if at == arity + tail {
                Source::Rest
            } else {
                Source::Other
            }
        })
    }
}

struct Steps<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    walker: Walker,
    nothing: CtorId,
}

impl Domain for Steps<'_> {
    type Value = Source;

    fn constant(&mut self, id: crate::ConstId) -> Option<Source> {
        self.construct(self.program.constant(id).constructor(), vec![])
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Source>) -> Option<Source> {
        if !fields.iter().all(Source::independent) {
            return None;
        }
        // A fold cannot replace earlier appends with a fresh result.
        // Only a search can finish immediately on a nonempty constructor.
        let found = self.walker.built.is_none()
            && ctor != self.nothing
            && self.program.ctor(ctor).owner == self.program.ctor(self.nothing).owner;
        Some(if found { Source::Answer } else { Source::Other })
    }

    fn call(&mut self, callee: FnId, args: Vec<Source>, _: usize) -> Option<Call<Source>> {
        if callee == self.walker.walk {
            let continues = args
                .iter()
                .enumerate()
                .all(|(at, &arg)| arg == self.walker.next(at));
            return continues.then_some(Call::Return(Source::Answer));
        }
        if let [Source::Built, item] = args.as_slice()
            && item.independent()
            && self.recognised.sequence(callee) == Some(SequenceOperation::Append)
        {
            return Some(Call::Return(Source::Built));
        }
        args.iter()
            .all(Source::independent)
            .then_some(Call::Return(Source::Other))
    }

    fn branch(&mut self, value: &Source, _: &[Arm]) -> Option<Branch<Source>> {
        value
            .independent()
            .then(|| Branch::agree(|_| Source::Other))
    }
}

/// Returns the two halves if `id` is a join of two lists.
fn joined(program: &Program, recognised: &Recognised, id: ExprId) -> Option<[Atom; 2]> {
    let (callee, args) = program.expr(id).call()?;
    (recognised.sequence(callee) == Some(SequenceOperation::Prepend))
        .then(|| program.atoms(args).try_into().ok())?
}

struct Rewrite<'a> {
    recognised: &'a Recognised,
    sites: &'a HashMap<ExprId, Reading>,
    copies: &'a BTreeMap<Reading, FnId>,
}

impl Rewrite<'_> {
    /// Replaces the call at each site with a call of the copy. For a walk, the
    /// copy is passed the arguments that the list was built from, so nothing
    /// reads the list any more.
    fn edit(&self) -> impl FnMut(&mut Program, &mut Scope, ExprId, Expr) -> Expr + '_ {
        |program, scope, id, expr| {
            let (Some(reading), Expr::Call(_, args)) = (self.sites.get(&id), expr) else {
                return expr;
            };
            let copy = self.copies[reading];
            let Some(walker) = reading.walker else {
                return Expr::Call(copy, args);
            };
            let args = program.atoms(args).to_vec();
            let list = scope.binding(args[walker.list]).expect("a bound list");
            let Expr::Call(producer, built_from) = program.expr(list) else {
                return expr;
            };
            if producer != reading.producer {
                return expr;
            }
            let mut passed = program.atoms(built_from).to_vec();
            passed.extend(walker.kept(&args));
            Expr::Call(copy, program.terms.store_atoms(passed))
        }
    }

    fn copy_of(&self, program: &mut Program, reading: Reading) -> FunctionBody {
        let id = self.copies[&reading];
        let body = program
            .function(reading.producer)
            .body()
            .expect("a producer has a body");
        let mut params = params(program.params(id).len());
        let kept = params.split_off(program.params(reading.producer).len());
        let head = Head {
            rewrite: self,
            reading,
            copy: id,
            kept,
        };
        let mut scope = Scope::at(params.len() + head.kept.len());
        let result = head.body(program, body, &mut params, &mut scope);
        FunctionBody::new(id, scope.close(program, result))
    }
}

/// Copies a producer's body so that it returns the reader's result.
struct Head<'a> {
    rewrite: &'a Rewrite<'a>,
    reading: Reading,
    copy: FnId,
    kept: Vec<Atom>,
}

impl Head<'_> {
    fn body(
        &self,
        program: &mut Program,
        body: Body,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let base = locals.len();
        let halves = joined(program, self.rewrite.recognised, body.tail);
        let mut exprs = program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        // If something else also reads a half, that half stays a list.
        let read_here: Vec<Atom> = (halves.into_iter().flatten())
            .filter(|half| {
                let level = half.0.index();
                level.checked_sub(base).is_some_and(|at| {
                    let later = exprs[at + 1..].iter().copied();
                    walk::reads(program, walk::nested(program, later), level) == 1
                })
            })
            .collect();
        for (level, &binding) in (base..).zip(&exprs[..exprs.len() - 1]) {
            let value = if read_here.contains(&Atom::at(level)) {
                self.read(program, binding, locals, scope)
            } else {
                self.copied(program, binding, locals, scope)
            };
            locals.push(value);
        }
        if let Some(halves) = halves {
            let [first, second] = halves.map(|half| {
                let value = locals[half.0.index()];
                if read_here.contains(&half) {
                    value
                } else {
                    self.walked(program, value, scope)
                }
            });
            return self.first_found(program, [first, second], scope);
        }
        let Expr::Match(on, arms) = program.expr(body.tail) else {
            return self.read(program, body.tail, locals, scope);
        };
        let arms = self.arms(program, arms, locals, scope.level());
        scope.push(program, Expr::Match(locals[on.0.index()], arms))
    }

    fn arms(
        &self,
        program: &mut Program,
        arms: Range,
        locals: &mut Vec<Atom>,
        level: usize,
    ) -> Range {
        let mut rebuilt = program.arms(arms).to_vec();
        for arm in &mut rebuilt {
            let fields = program.fields(arm.ctor).len();
            let mut scope = Scope::at(level + fields);
            let result = copy::within_arm(locals, level, fields, |locals| {
                self.body(program, arm.body, locals, &mut scope)
            });
            arm.body = scope.close(program, result);
        }
        program.terms.store_arms(&rebuilt)
    }

    /// Returns the reader's result for the list that `id` returns.
    fn read(&self, program: &mut Program, id: ExprId, locals: &[Atom], scope: &mut Scope) -> Atom {
        let read = |program: &Program, args| -> Vec<Atom> {
            let args = program.atoms(args).iter();
            args.map(|arg| locals[arg.0.index()]).collect()
        };
        match program.expr(id) {
            Expr::Call(callee, args) if callee == self.reading.producer => {
                let mut args = read(program, args);
                args.extend(&self.kept);
                return scope.call(program, self.copy, args);
            }
            // Nothing reads past the first element, so the rest can be empty.
            Expr::Con(push, fields)
                if self.reading.walker.is_none() && push != self.reading.nothing =>
            {
                let list = sequence(program, program.ctor(push).owner).expect("a joined list");
                let mut fields = read(program, fields);
                fields[list.recursive] = self.empty(program, scope);
                return scope.con(program, push, fields);
            }
            _ => {}
        }
        let list = self.copied(program, id, locals, scope);
        self.walked(program, list, scope)
    }

    fn copied(
        &self,
        program: &mut Program,
        id: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        copy::expr(program, id, locals, scope, Some(&mut self.rewrite.edit()))
    }

    /// Returns the reader's result for `list`. If only the first element is
    /// read, that is `list` itself.
    fn walked(&self, program: &mut Program, list: Atom, scope: &mut Scope) -> Atom {
        let Some(walker) = self.reading.walker else {
            return list;
        };
        let mut args = self.kept.clone();
        let mut placed = vec![(walker.list, list)];
        if let Some(built) = walker.built {
            placed.push((built, self.empty(program, scope)));
        }
        placed.sort_unstable_by_key(|&(at, _)| at);
        for (at, arg) in placed {
            args.insert(at, arg);
        }
        scope.call(program, walker.walk, args)
    }

    /// Builds the reader's result for an empty list.
    fn empty(&self, program: &mut Program, scope: &mut Scope) -> Atom {
        scope.con(program, self.reading.nothing, [])
    }

    /// Returns the first result, or the second if the first is empty.
    fn first_found(
        &self,
        program: &mut Program,
        [first, second]: [Atom; 2],
        scope: &mut Scope,
    ) -> Atom {
        let owner = program.ctor(self.reading.nothing).owner;
        let mut arms = Vec::new();
        for tag in 0..program.ctors(owner).len() {
            let ctor = program.ctor_at(owner, u32::try_from(tag).expect("few tags"));
            let result = if ctor == self.reading.nothing {
                second
            } else {
                first
            };
            let level = scope.level() + program.fields(ctor).len();
            arms.push(Arm {
                ctor,
                body: Scope::at(level).close(program, result),
            });
        }
        scope.match_(program, first, &arms)
    }
}
