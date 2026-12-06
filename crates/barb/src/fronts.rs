//! A front a counted walk builds, joined to what follows as far into a
//! list, written over that list.
//!
//! A walk counting down a natural, appending one element to what it has
//! built at each step and answering what it built at nought, builds a list
//! exactly as long as the count. Put before what follows that many
//! elements into another list at least that long, it answers that list
//! with its first elements replaced; put before what follows that many
//! into a shorter one, which is nothing, it answers the front alone:
//!
//! ```text
//! w(.., n, built) = match n             w'(.., n, whole, at) = match n
//!   zero => built                         zero => whole
//!   succ(m) =>                            succ(m) =>
//!     .. e ..                               .. e ..
//!     w(.., m, append(built, e))            w'(.., m, replace(whole, at, e), succ(at))
//!
//! concat(w(.., n, empty), drop(xs, n))  =   match monus(n, length(xs))
//!                                             zero => w'(.., n, xs, zero)
//!                                             succ(_) => w(.., n, empty)
//! ```
//!
//! A buffer nothing else holds is then written where it lies, and a shared
//! one is copied once, by the first replacement, where before the front
//! was built in a buffer of its own and the rest copied after it. A count
//! handed on as a list's length, as fusing `List.range(n).map(f)` leaves
//! it, is the number dropped.
//!
//! Only a walk reading what it built nowhere but in appending one element
//! to it, always going round on one fewer, reading that fewer and the
//! count nowhere else, and answering nothing but going round, is
//! rewritten: those make the front exactly the count long, built in order.
//! The front and what follows must be read nowhere but in the join.
//!
//! This runs where the target asks, after the rest of optimization, since
//! the walk writing the front counts its place with numbers no list bounds:
//! see [`super::Counted::fronts`].

use crate::parameter;
use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::inplace::{self, AccumulatorResult, Operations, Steps};
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeShape,
};

#[derive(Clone, Copy)]
struct Walks<'a> {
    recognised: &'a Recognised,
    walks: &'a HashMap<FnId, Counted>,
}

struct CountedParameters {
    count: usize,
    accumulator: usize,
}

struct LocatedBindings<'a> {
    body: Body,
    depth: usize,
    written: &'a [Option<ExprId>],
}

#[derive(Clone, Copy)]
struct PlacedWalk<'a> {
    walk: &'a Counted,
    operations: Operations,
    id: FnId,
}

/// `program` with every such join rewritten, where it has one.
pub(crate) fn fronts(program: &Program) -> Option<Program> {
    let recognised = program.recognition().into_owned();
    let walks: HashMap<FnId, Counted> = (0..program.functions().len())
        .map(FnId::at)
        .filter(|&id| !recognised.is_recognised(id))
        .filter_map(|id| Counted::of(program, &recognised, id).map(|walk| (id, walk)))
        .collect();
    if walks.is_empty() {
        return None;
    }
    let walks = Walks {
        recognised: &recognised,
        walks: &walks,
    };
    let joins = every_join(program, walks);
    if joins.is_empty() {
        return None;
    }
    let mut written = program.clone();
    let mut callers: Vec<FnId> = joins.iter().map(|join| join.caller).collect();
    callers.dedup();
    rewrite(&mut written, walks, joins);
    // Each join's entry is small enough to be written where it is called,
    // and the walk building the front there, and what it dropped, are
    // read no more.
    super::normalize::reinline(&mut written, &callers);
    super::cleanup::cleanup(&mut written);
    super::sweep::sweep(&mut written);
    debug_assert!(
        super::validate(&written).is_ok(),
        "a rewritten program validates"
    );
    Some(written)
}

/// Every join in `program` of a front one of `walks` builds, each with the
/// definition it is in.
fn every_join(program: &Program, context: Walks<'_>) -> Vec<Join> {
    let mut joins = Vec::new();
    for at in 0..program.functions().len() {
        let Some(body) = program.function(FnId::at(at)).body() else {
            continue;
        };
        let mut written = vec![None; program.params(FnId::at(at)).len()];
        let before = joins.len();
        found(program, context, body, &mut written, &mut joins);
        for join in &mut joins[before..] {
            join.caller = FnId::at(at);
        }
    }
    joins
}

/// Send each join to the entry of its walk's rewriting.
fn rewrite(program: &mut Program, context: Walks<'_>, joins: Vec<Join>) {
    let Walks { recognised, walks } = context;
    let mut entries: HashMap<FnId, Option<FnId>> = HashMap::default();
    for join in joins {
        let walk = &walks[&join.walk];
        let entry = *entries.entry(join.walk).or_insert_with(|| {
            let list = program.params(join.walk)[walk.acc];
            let ops = Operations::for_list(program, recognised, list)?;
            (ops.count == program.params(join.walk)[walk.count])
                .then(|| entry(program, join.walk, walk, ops))
        });
        let Some(entry) = entry else {
            continue;
        };
        let mut args = program.atoms(join.args).to_vec();
        args.push(join.list);
        let args = program.terms.store_atoms(args.into_iter());
        program.write(join.expr, Expr::Call(entry, args));
    }
}

/// A walk this rewrites: the parameter it counts down and the one it
/// builds in, its two arms, the appends and the calls iterating in its
/// step.
struct Counted {
    count: usize,
    acc: usize,
    zero: Arm,
    succ: Arm,
    appends: Vec<ExprId>,
    rounds: Vec<ExprId>,
}

impl Counted {
    fn of(program: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = program.function(id).body()?;
        let crate::walk::TopMatch {
            subject: count,
            arms,
        } = super::walk::top_match(program, body)?;
        let params = program.params(id);
        let TypeShape::Natural {
            empty: zero,
            push: succ,
            ..
        } = super::type_shape(program, params[count])
        else {
            return None;
        };
        let [zero, succ] = super::walk::split_arms(program, arms, zero, succ)?;
        let arity = params.len();
        if inplace::read(program, zero.body, count) + inplace::read(program, succ.body, count) != 0
        {
            return None;
        }
        (0..arity).filter(|&acc| acc != count).find_map(|acc| {
            Self::building(
                program,
                recognised,
                id,
                CountedParameters {
                    count,
                    accumulator: acc,
                },
                [zero, succ],
            )
        })
    }

    /// The walk `id` counting down its parameter `count`, building in
    /// `acc`, where it is one.
    fn building(
        program: &Program,
        recognised: &Recognised,
        id: FnId,
        CountedParameters {
            count,
            accumulator: acc,
        }: CountedParameters,
        [zero, succ]: [Arm; 2],
    ) -> Option<Self> {
        let arity = program.params(id).len();
        let crate::sequence::SequenceConstructors { empty, .. } =
            super::sequence::sequence(program, program.params(id)[acc])?;
        if inplace::find_accumulator_result(program, zero.body, acc)
            != Some(AccumulatorResult::Whole)
        {
            return None;
        }
        // The step binds the one fewer after the parameters.
        let known = HashMap::default();
        let walk = inplace::WalkStep {
            id,
            walked: count,
            acc,
            rest: arity,
            empty,
        };
        let mut steps = Steps::new(walk, recognised, &known);
        let mut scope = vec![None; arity + 1];
        steps.body(program, succ.body, &mut scope);
        let inplace::StepEdits {
            appends,
            rounds,
            inner,
        } = steps.builds(program, succ.body)?;
        let mut tails = Vec::new();
        ends(program, succ.body, &mut tails);
        let returns_recursive_result = tails.iter().all(|tail| rounds.contains(tail))
            && rounds.iter().all(|round| tails.contains(round));
        (inner.is_none() && returns_recursive_result).then_some(Self {
            count,
            acc,
            zero,
            succ,
            appends,
            rounds,
        })
    }
}

/// What `body` can answer: its tail, or the tails of the arms of a match
/// it ends in, all the way down.
fn ends(program: &Program, body: Body, tails: &mut Vec<ExprId>) {
    match program.expr(body.tail) {
        Expr::Match(_, arms) => {
            for arm in program.arms(arms) {
                ends(program, arm.body, tails);
            }
        }
        _ => tails.push(body.tail),
    }
}

/// A join of a front a counted walk builds and what follows as far into a
/// list: the join and the definition it is in, the walk and its
/// arguments, and the list.
struct Join {
    expr: ExprId,
    caller: FnId,
    walk: FnId,
    args: super::Range,
    list: Atom,
}

/// Every join in `body` of a front a counted walk builds from nothing and
/// what follows as many into a list, each read nowhere else in the body
/// binding both. `written` says what wrote each local so far, where a
/// binding did.
fn found(
    program: &Program,
    context: Walks<'_>,
    body: Body,
    written: &mut Vec<Option<ExprId>>,
    joins: &mut Vec<Join>,
) {
    let depth = written.len();
    let recognised = context.recognised;
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        match program.expr(expr) {
            Expr::Call(concat, args)
                if recognised.sequences[concat.index()] == Some(SequenceOperation::Prepend) =>
            {
                let read = LocatedBindings {
                    body,
                    depth,
                    written,
                };
                if let Some(join) = joined(program, context, read, program.atoms(args)) {
                    joins.push(Join { expr, ..join });
                }
            }
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    let fields = program.fields(arm.ctor).len();
                    written.extend(std::iter::repeat_n(None, fields));
                    found(program, context, arm.body, written, joins);
                    written.truncate(written.len() - fields);
                }
            }
            _ => {}
        }
        written.push(Some(expr));
    }
    written.truncate(depth);
}

/// Where the two `joined` are what a counted walk built from nothing,
/// counting down a number, and the list it joins without that many of its
/// first elements, each bound in `body`, whose first binding takes `depth`,
/// and read nowhere else in it: the join but for where it is.
fn joined(
    program: &Program,
    Walks { recognised, walks }: Walks<'_>,
    LocatedBindings {
        body,
        depth,
        written,
    }: LocatedBindings<'_>,
    joined: &[Atom],
) -> Option<Join> {
    let &[front, rest] = joined else {
        return None;
    };
    let once = |atom: Atom| {
        let level = atom.0.index();
        level >= depth
            && super::walk::reads(program, super::walk::within(program, body), level) == 1
    };
    if !once(front) || !once(rest) {
        return None;
    }
    let wrote = |atom: Atom| written.get(atom.0.index()).copied().flatten();
    let built = wrote(front)?;
    let Expr::Call(walk, args) = program.expr(built) else {
        return None;
    };
    let counted = walks.get(&walk)?;
    let Expr::Call(drop, dropped) = program.expr(wrote(rest)?) else {
        return None;
    };
    if recognised.sequences[drop.index()] != Some(SequenceOperation::Drop) {
        return None;
    }
    let &[list, many] = program.atoms(dropped) else {
        return None;
    };
    let arguments = program.atoms(args);
    let crate::sequence::SequenceConstructors { empty, .. } =
        super::sequence::sequence(program, program.params(walk)[counted.acc])?;
    let nothing =
        wrote(arguments[counted.acc]).is_some_and(|built| constructs(program, built, empty));
    let same = counts(program, written, arguments[counted.count], many);
    let list_type = program.params(drop)[0];
    (nothing && same && list_type == program.params(walk)[counted.acc]).then_some(Join {
        expr: built,
        caller: walk,
        walk,
        args,
        list,
    })
}

/// Whether `expr` is the constructor `ctor` with nothing in it.
fn constructs(program: &Program, expr: ExprId, ctor: CtorId) -> bool {
    match program.expr(expr) {
        Expr::Con(built, _) => built == ctor,
        Expr::Static(value) => program.constant(value).constructor() == ctor,
        _ => false,
    }
}

/// Whether the count `n` is the number `many` dropped, or that number
/// forwarded as a list's length, which is it where it answers.
fn counts(program: &Program, written: &[Option<ExprId>], n: Atom, many: Atom) -> bool {
    n == many
        || written
            .get(n.0.index())
            .copied()
            .flatten()
            .is_some_and(|checked| match program.expr(checked) {
                Expr::Call(check, arguments) => {
                    super::split::as_length(program, check) && program.atoms(arguments) == [many]
                }
                _ => false,
            })
}

/// The join of what `walk` builds from nothing and what follows as many
/// into a list, which it takes after the walk's own parameters: the walk
/// rewritten over the list where the list is that long, and the front
/// alone where it is not.
fn entry(program: &mut Program, id: FnId, walk: &Counted, ops: Operations) -> FnId {
    let placed = placed(program, id, walk, ops);
    let list = program.params(id)[walk.acc];
    let entry = program.declare_variant(id, "over", |params| {
        params.push(parameter("list".to_owned(), list));
    });
    let arity = program.params(id).len();
    program.define(entry, |b, args| {
        let (own, list) = (&args[..arity], args[arity]);
        let n = own[walk.count];
        let size = b.call(ops.length, &[list]);
        let over = b.call(ops.monus, &[n, size]);
        b.match_(over, ops.count, |b, ctor, _| {
            if ctor == ops.zero {
                let start = b.con(ops.zero, &[]);
                let mut going = own.to_vec();
                going[walk.acc] = list;
                going.push(start);
                b.call(placed, &going)
            } else {
                b.call(id, own)
            }
        })
    });
    entry
}

/// `w'`: the walk `id` writing what it builds over a list from its first
/// element. Its parameters are the walk's, with the list for what it
/// built, and then where the next is written, counted up as the count
/// goes down: a target running the walk with narrow numbers narrows it
/// too.
fn placed(program: &mut Program, id: FnId, walk: &Counted, ops: Operations) -> FnId {
    let arity = program.params(id).len();
    let placed = program.declare_variant(id, "place", |params| {
        "whole".clone_into(&mut params[walk.acc].name);
        params.push(parameter("at".to_owned(), ops.count));
    });
    let param = |at: usize| Atom(Local::at(at));
    let own: Vec<Atom> = (0..arity).map(param).collect();
    let base = copy::body(program, walk.zero.body, own.clone(), arity + 1, None);
    let mut inner = own;
    inner.push(param(arity + 1));
    let arguments = [param(walk.acc), param(arity)];
    let writing = PlacedWalk {
        walk,
        operations: ops,
        id: placed,
    };
    let mut edit = |program: &mut Program, scope: &mut Scope, source: ExprId, expr: Expr| {
        written(program, scope, writing, source, expr, arguments)
    };
    let step = copy::body(program, walk.succ.body, inner, arity + 2, Some(&mut edit));
    let arms = [
        Arm {
            ctor: ops.zero,
            body: base,
        },
        Arm {
            ctor: ops.succ,
            body: step,
        },
    ];
    let arms = program.terms.store_arms(&arms);
    let mut scope = Scope::at(arity + 1);
    let result = copy::push(program, &mut scope, Expr::Match(param(walk.count), arms));
    let body = copy::close(program, scope, result);
    program.replace_body(placed, body);
    placed
}

/// An expression of the walk's step, copied into `w'`. An append to what
/// it built is the element alone, which iterating writes over the
/// `whole` `at` its place, iterating as `w'` on the place after.
fn written(
    program: &mut Program,
    scope: &mut Scope,
    PlacedWalk {
        walk,
        operations: ops,
        id: placed,
    }: PlacedWalk<'_>,
    source: ExprId,
    expr: Expr,
    [whole, at]: [Atom; 2],
) -> Expr {
    let Expr::Call(_, args) = expr else {
        return expr;
    };
    let mut going = program.atoms(args).to_vec();
    if walk.appends.contains(&source) {
        return Expr::Atom(going[1]);
    }
    if !walk.rounds.contains(&source) {
        return expr;
    }
    let args = program
        .terms
        .store_atoms([whole, at, going[walk.acc]].into_iter());
    let written = copy::push(program, scope, Expr::Call(ops.replace, args));
    let args = program.terms.store_atoms(std::iter::once(at));
    let next = copy::push(program, scope, Expr::Con(ops.succ, args));
    going[walk.acc] = written;
    going.push(next);
    Expr::Call(placed, program.terms.store_atoms(going.into_iter()))
}
