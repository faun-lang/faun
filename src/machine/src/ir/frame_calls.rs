//! Passing what a call cannot carry in registers through a block in the
//! caller's frame.
//!
//! A target passes so many values in registers and the rest on the stack.
//! A function threading a large record through itself, as an order book's
//! `matching` takes and answers twenty-six words of book, copies each word
//! several times a call: the caller from its spill slot to the stack, the
//! callee from there to a slot of its own and back out as it returns, and
//! the caller again into its spill slot.
//!
//! A function answering more than the target's result registers carry
//! here takes those values in a block of its caller's frame, the way Rust
//! passes `&mut self`. One that answers in registers keeps its signature:
//! parameters past the registers alone go on the stack as cheaply. So does
//! one called only once, which has no later call to save copies on, and
//! one whose block would hold more than twice what the stack carries. It reads them from the block as
//! it starts and answers into the same block, each result in the place of
//! the parameter it answers unchanged on some path. A return is copied into
//! the arms of the branches that end the function, so each writes only what
//! its own path changed: a word passed through is already in place.
//!
//! The caller writes the block before the call and reads what it needs back
//! after, from one block in its own frame that all its calls share, since
//! one call finishes reading the block before the next writes it. A caller
//! done with what it was given in a block passes that block on instead.
//!
//! A tail call passes on the block it was given, so a function calling
//! itself in tail position keeps one block for the whole recursion. A tail
//! call between two different functions would hand one function's block to
//! the other, laid out for the first, so neither end of one is changed.

use rustc_hash::FxHashMap as HashMap;

use barb::index::append_range;

use super::contract::{Effects, Passing};
use super::model::Parameter;
use super::rewrite::{self, Declarations, Rebuild};
use super::{
    Alignment, Builder, Class, Exit, FRAME_LIMIT, FunctionId, Offset, Op, Program, RegionId,
    Returns, Slot, Terminator, ValueId, Width,
};

/// The most words of block one function takes, well inside a frame.
const MOST_WORDS: usize = 128;

/// How one function's values cross its calls.
#[derive(Clone, Debug, Default)]
struct Plan {
    /// Parameters passed in registers, by position, then the block.
    kept_params: Vec<usize>,
    /// Parameters passed in the block, by position, and the word each takes.
    block_params: Vec<(usize, usize)>,
    /// Results answered in registers, by position.
    kept_results: Vec<usize>,
    /// Results answered in the block, by position, and the word each takes.
    block_results: Vec<(usize, usize)>,
    words: usize,
}

impl Plan {
    fn bytes(&self) -> u32 {
        u32::try_from(self.words * 8).expect("a block within a frame")
    }
}

/// `source` with each function answering more values than the target
/// answers in registers given them in its caller's frame instead.
///
/// `arguments` and `results` are how many values a call passes and answers
/// in registers. Nothing changes where every function fits them.
#[must_use]
pub(crate) fn pass_in_frames(
    source: &Program,
    arguments: usize,
    results: usize,
) -> Option<Program> {
    if arguments < 2 || results < 1 || source.layout.is_none_or(|layout| layout.word_bits != 64) {
        return None;
    }
    let plans = plans(source, arguments, results);
    if plans.iter().all(Option::is_none) {
        return None;
    }
    let frames = caller_frames(source, &plans);
    let declared = declarations(source, &plans);
    let mut pass = FrameCalls {
        plans,
        frames,
        tails: HashMap::default(),
        id: source.entry(),
        given: None,
        own: None,
        known: Known::default(),
        merges: Vec::new(),
        loops: Vec::new(),
        written: Vec::new(),
        lazy: HashMap::default(),
        alias: HashMap::default(),
        regions: Vec::new(),
    };
    Some(rewrite::rebuild_declared(source, declared, &mut pass))
}

fn writers(source: &Program) -> Vec<Option<(usize, usize)>> {
    let mut writers = vec![None; source.values_count()];
    for (at, results) in source.results.iter().enumerate() {
        for (position, value) in source.values(*results).iter().enumerate() {
            writers[value.index()] = Some((at, position));
        }
    }
    writers
}

/// Every region of a body, the body first.
fn regions(source: &Program, body: RegionId) -> Vec<RegionId> {
    let mut found = vec![body];
    let mut at = 0;
    while let Some(&region) = found.get(at) {
        for (op, _) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => found.extend([then_region, else_region]),
                Op::Loop { body, .. } => found.push(body),
                _ => {}
            }
        }
        at += 1;
    }
    found
}

/// Which functions to change and how, by function.
fn plans(source: &Program, arguments: usize, results: usize) -> Vec<Option<Plan>> {
    let wide: Vec<_> = source
        .functions
        .iter_enumerated()
        .filter_map(|(id, function)| {
            let body = function.body()?;
            let answers = source.signature(function.returns.classes());
            (carried(answers) > results).then_some((id, body))
        })
        .collect();
    let mut tracer = Tracer::new(source);
    // A function answering what a call answers learns it from the callee,
    // so each round reaches one call further.
    for _ in 0..3 {
        for &(id, body) in &wide {
            let threads = tracer.threads(id, body);
            tracer.threads[id.index()] = threads;
        }
    }
    let excluded = tail_calls_between(source);
    let repeated = repeated(source);
    let mut plans: Vec<Option<Plan>> = source
        .functions
        .iter_enumerated()
        .map(|(id, function)| {
            let body = function.body()?;
            if id == source.entry() || excluded[id.index()] || !repeated[id.index()] {
                return None;
            }
            plan(
                source,
                &tracer.threads[id.index()],
                id,
                body,
                arguments,
                results,
            )
        })
        .collect();
    within_frames(source, &mut plans);
    plans
}

/// Which functions make or take a tail call to another function that
/// returns, by function.
fn tail_calls_between(source: &Program) -> Vec<bool> {
    let mut excluded = vec![false; source.functions.len()];
    for (id, function) in source.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        for region in regions(source, body) {
            if let Some(Terminator {
                exit: Exit::TailCall(callee),
                ..
            }) = source.region(region).terminator
                && callee != id
                && source.function(callee).returns != Returns::Never
            {
                excluded[id.index()] = true;
                excluded[callee.index()] = true;
            }
        }
    }
    excluded
}

/// Which functions are called again and again, by function: from a loop,
/// from a function that calls itself, or from one of those. A block saves
/// copies on each call, so a function called once has nothing to gain.
fn repeated(source: &Program) -> Vec<bool> {
    let mut repeated = vec![false; source.functions.len()];
    let mut callees = vec![Vec::new(); source.functions.len()];
    for (id, function) in source.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        callees[id.index()] = calls(source, Some(body));
        for (op, _) in source.walk_within(body) {
            if let Op::Loop { body, .. } = *op {
                for callee in calls(source, Some(body)) {
                    repeated[callee.index()] = true;
                }
            }
        }
        let recursive = callees[id.index()].contains(&id)
            || regions(source, body).into_iter().any(|region| {
                matches!(
                    source.region(region).terminator,
                    Some(Terminator { exit: Exit::TailCall(callee), .. }) if callee == id
                )
            });
        if recursive {
            for &callee in &callees[id.index()] {
                repeated[callee.index()] = true;
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for id in 0..repeated.len() {
            if !repeated[id] {
                continue;
            }
            for &callee in &callees[id] {
                changed |= !std::mem::replace(&mut repeated[callee.index()], true);
            }
        }
    }
    repeated
}

/// Drops the plans of every callee of a function whose frame the blocks
/// would take past the limit: a block lies in every caller's frame beside
/// the slots it already has.
fn within_frames(source: &Program, plans: &mut [Option<Plan>]) {
    loop {
        let frames = caller_frames(source, plans);
        let mut changed = false;
        for (id, function) in source.functions.iter_enumerated() {
            let own = frame_bytes(source, function.body());
            if own + frames[id.index()] <= FRAME_LIMIT {
                continue;
            }
            for callee in calls(source, function.body()) {
                changed |= plans[callee.index()].take().is_some();
            }
        }
        if !changed {
            return;
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "which parameters and results go in the block is one placement"
)]
fn plan(
    source: &Program,
    threads: &[Option<usize>],
    id: FunctionId,
    body: RegionId,
    arguments: usize,
    results: usize,
) -> Option<Plan> {
    let function = source.function(id);
    let params = source.signature(function.params);
    let answers = source.signature(function.returns.classes());
    // What fits the result registers comes back cheaper in them, and a
    // block costs a register and an address where the stack would do.
    if carried(answers) <= results {
        return None;
    }
    if !params
        .iter()
        .chain(answers)
        .all(|&class| held(class) || matches!(class, Class::Frame(_)))
    {
        return None;
    }
    let mut threaded = vec![None; answers.len()];
    for (result, &param) in threads.iter().enumerate() {
        if let Some(param) = param
            && held(answers[result])
            && held(params[param])
        {
            threaded[result] = Some(param);
        }
    }
    let mut plan = results_plan(answers, &threaded, results)?;
    let mut placed = vec![None; params.len()];
    for &(result, word) in &plan.block_results {
        if let Some(param) = threaded[result] {
            placed[param] = Some(word);
        }
    }
    let mut kept: Vec<usize> = (0..params.len())
        .filter(|&param| placed[param].is_none())
        .collect();
    // What a call to itself in tail position passes anew each time stays in
    // a register: in the block it would be written and read back each time.
    let varying = varying(source, id, body);
    let room = arguments - 1;
    while kept.len() > room {
        let at = kept
            .iter()
            .rposition(|&param| held(params[param]) && !varying[param])
            .or_else(|| kept.iter().rposition(|&param| held(params[param])))?;
        let param = kept.remove(at);
        placed[param] = Some(plan.words);
        plan.words += 1;
    }
    plan.kept_params = kept;
    plan.block_params = placed
        .iter()
        .enumerate()
        .filter_map(|(param, word)| word.map(|word| (param, word)))
        .collect();
    // Each word of the block is written and read on a call as a word on
    // the stack would be: a block far larger than what the stack carries
    // copies more than it saves.
    let stacked = carried(params).saturating_sub(arguments) + carried(answers) - results;
    (plan.words > 0 && plan.words <= MOST_WORDS && plan.words <= 2 * stacked).then_some(plan)
}

/// Which results a function answers in the block: those threading a
/// parameter, then from the last, any the result registers cannot carry.
fn results_plan(answers: &[Class], threaded: &[Option<usize>], results: usize) -> Option<Plan> {
    let mut unthreaded: Vec<usize> = (0..answers.len())
        .filter(|&result| threaded[result].is_none())
        .collect();
    let spilled = unthreaded.len().saturating_sub(results);
    let overflow: Vec<usize> = unthreaded
        .iter()
        .rev()
        .copied()
        .filter(|&result| held(answers[result]))
        .take(spilled)
        .collect();
    if overflow.len() < spilled {
        return None;
    }
    unthreaded.retain(|result| !overflow.contains(result));
    let mut plan = Plan {
        kept_results: unthreaded,
        ..Plan::default()
    };
    for (result, param) in threaded.iter().enumerate() {
        if param.is_some() || overflow.contains(&result) {
            plan.block_results.push((result, plan.words));
            plan.words += 1;
        }
    }
    Some(plan)
}

/// Which parameters a call to itself in tail position passes something
/// other than the parameter itself in, by position.
fn varying(source: &Program, id: FunctionId, body: RegionId) -> Vec<bool> {
    let params = source.values(source.region(body).params);
    let mut varying = vec![false; params.len()];
    for region in regions(source, body) {
        if let Some(Terminator {
            exit: Exit::TailCall(callee),
            values,
            ..
        }) = source.region(region).terminator
            && callee == id
        {
            for (at, (&arg, &param)) in source.values(values).iter().zip(params).enumerate() {
                varying[at] |= arg != param;
            }
        }
    }
    varying
}

/// Where values come from, for finding what a function answers unchanged.
struct Tracer<'a> {
    source: &'a Program,
    writers: Vec<Option<(usize, usize)>>,
    /// What starts each loop parameter.
    initial: HashMap<ValueId, ValueId>,
    /// For each function, the parameter each result answers unchanged on
    /// some path, as far as is known.
    threads: Vec<Vec<Option<usize>>>,
}

/// The most values one trace visits.
const MOST_STEPS: usize = 256;

impl<'a> Tracer<'a> {
    fn new(source: &'a Program) -> Self {
        let mut initial = HashMap::default();
        for op in &source.ops {
            if let Op::Loop {
                initial: start,
                body,
            } = *op
            {
                for (&param, &value) in source
                    .values(source.region(body).params)
                    .iter()
                    .zip(source.values(start))
                {
                    initial.insert(param, value);
                }
            }
        }
        Self {
            source,
            writers: writers(source),
            initial,
            threads: vec![Vec::new(); source.functions.len()],
        }
    }

    /// For results answered unchanged on some path, the parameter each
    /// answers, counted over every return: through branches, loops that
    /// break with what they started with, and calls answering an argument.
    fn threads(&self, id: FunctionId, body: RegionId) -> Vec<Option<usize>> {
        let source = self.source;
        let params: HashMap<ValueId, usize> = source
            .values(source.region(body).params)
            .iter()
            .enumerate()
            .map(|(position, &value)| (value, position))
            .collect();
        let answers = source
            .signature(source.function(id).returns.classes())
            .len();
        let mut votes: Vec<HashMap<usize, usize>> = vec![HashMap::default(); answers];
        for region in regions(source, body) {
            let Some(Terminator {
                exit: Exit::Return,
                values,
                ..
            }) = source.region(region).terminator
            else {
                continue;
            };
            for (result, &value) in source.values(values).iter().enumerate() {
                let mut seen = rustc_hash::FxHashSet::default();
                let mut origins = Vec::new();
                self.origin(&params, value, &mut seen, &mut origins);
                for param in origins {
                    *votes[result].entry(param).or_default() += 1;
                }
            }
        }
        let mut taken = vec![false; params.len()];
        let mut threads = vec![None; answers];
        for (result, votes) in votes.iter().enumerate() {
            let mut ranked: Vec<_> = votes.iter().collect();
            ranked.sort_by_key(|&(&param, &count)| (std::cmp::Reverse(count), param));
            if let Some((&param, _)) = ranked.into_iter().find(|&(&param, _)| !taken[param]) {
                taken[param] = true;
                threads[result] = Some(param);
            }
        }
        threads
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one walk back through branches, loops and calls"
    )]
    fn origin(
        &self,
        params: &HashMap<ValueId, usize>,
        value: ValueId,
        seen: &mut rustc_hash::FxHashSet<ValueId>,
        found: &mut Vec<usize>,
    ) {
        if seen.len() >= MOST_STEPS || !seen.insert(value) {
            return;
        }
        if let Some(&param) = params.get(&value) {
            found.push(param);
            return;
        }
        if let Some(&start) = self.initial.get(&value) {
            self.origin(params, start, seen, found);
            return;
        }
        let Some((at, position)) = self.writers[value.index()] else {
            return;
        };
        let source = self.source;
        match source.ops[at] {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for arm in [then_region, else_region] {
                    if let Some(yielded) = source.yielded(arm) {
                        self.origin(params, yielded[position], seen, found);
                    }
                }
            }
            Op::Loop { body, .. } => {
                for region in loop_regions(source, body) {
                    if let Some(Terminator {
                        exit: Exit::Break,
                        values,
                        ..
                    }) = source.region(region).terminator
                    {
                        self.origin(params, source.values(values)[position], seen, found);
                    }
                }
            }
            Op::Call { function, args, .. } => {
                if let Some(&Some(param)) = self.threads[function.index()].get(position) {
                    self.origin(params, source.values(args)[param], seen, found);
                }
            }
            _ => {}
        }
    }
}

/// The regions of one loop's body a `Break` there leaves: the body and the
/// arms of its branches, but not the bodies of loops within it.
fn loop_regions(source: &Program, body: RegionId) -> Vec<RegionId> {
    let mut found = vec![body];
    let mut at = 0;
    while let Some(&region) = found.get(at) {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                found.extend([then_region, else_region]);
            }
        }
        at += 1;
    }
    found
}

/// Which parameters of a loop some iteration passes on unchanged, by
/// position: as itself, or as what a branch answers where one of its arms
/// answers it. One that every iteration replaces stays out of the block,
/// where it would be written and read back on each of them. One that an
/// arm passes on stays in it, so that arm writes nothing.
fn kept_somewhere(source: &Program, regions: &[RegionId], params: &[ValueId]) -> Vec<bool> {
    let mut answers = HashMap::default();
    for &region in regions {
        for (op, results) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                for (k, &result) in results.iter().enumerate() {
                    answers.insert(result, ([then_region, else_region], k));
                }
            }
        }
    }
    let mut kept = vec![false; params.len()];
    for &region in regions {
        if let Some(Terminator {
            exit: Exit::Continue,
            values,
            ..
        }) = source.region(region).terminator
        {
            for (at, (&arg, &param)) in source.values(values).iter().zip(params).enumerate() {
                kept[at] |= passes_on(source, &answers, arg, param, PASSING_DEPTH);
            }
        }
    }
    kept
}

/// How many branches deep a parameter passed on is followed.
const PASSING_DEPTH: usize = 4;

/// Whether `value` is `param`, or what a branch answers where an arm of it
/// answers `param`, through `depth` branches.
fn passes_on(
    source: &Program,
    answers: &HashMap<ValueId, ([RegionId; 2], usize)>,
    value: ValueId,
    param: ValueId,
    depth: usize,
) -> bool {
    if value == param {
        return true;
    }
    let Some(&(arms, k)) = answers.get(&value).filter(|_| depth > 0) else {
        return false;
    };
    arms.into_iter().any(|arm| {
        source.region(arm).terminator.is_some_and(|exit| {
            exit.exit == Exit::Yield
                && source
                    .values(exit.values)
                    .get(k)
                    .is_some_and(|&answer| passes_on(source, answers, answer, param, depth - 1))
        })
    })
}

fn calls(source: &Program, body: Option<RegionId>) -> Vec<FunctionId> {
    let Some(body) = body else {
        return Vec::new();
    };
    source
        .walk_within(body)
        .filter_map(|(op, _)| match *op {
            Op::Call { function, .. } => Some(function),
            _ => None,
        })
        .collect()
}

fn frame_bytes(source: &Program, body: Option<RegionId>) -> u32 {
    let Some(body) = body else {
        return 0;
    };
    source
        .walk_within(body)
        .map(|(op, _)| match *op {
            Op::Frame { bytes, align } => bytes + align.bytes(),
            _ => 0,
        })
        .sum()
}

/// The bytes of block each function needs for the calls it makes.
fn caller_frames(source: &Program, plans: &[Option<Plan>]) -> Vec<u32> {
    source
        .functions()
        .iter()
        .map(|function| {
            calls(source, function.body())
                .into_iter()
                .filter_map(|callee| plans[callee.index()].as_ref().map(Plan::bytes))
                .max()
                .unwrap_or(0)
        })
        .collect()
}

fn declarations(source: &Program, plans: &[Option<Plan>]) -> Declarations {
    let mut declared = Declarations::of(source);
    declared.signature.clear();
    declared.parameters.clear();
    for id in source.functions.ids() {
        let function = &mut declared.functions[id];
        let params = source.signature(function.params);
        let names = &source.parameters[function.parameters.range()];
        let (params, names) = match &plans[id.index()] {
            Some(plan) => {
                let mut classes: Vec<_> = plan.kept_params.iter().map(|&p| params[p]).collect();
                classes.push(Class::Frame(Slot::Borrowed));
                let mut kept: Vec<_> = plan.kept_params.iter().map(|&p| names[p]).collect();
                let decided = names.is_empty() || names.iter().any(|name| name.passing.is_some());
                kept.push(Parameter {
                    name: plan
                        .block_params
                        .first()
                        .map_or(function.name, |&(param, _)| names[param].name),
                    passing: decided.then_some(Passing::Borrowed),
                    written: None,
                });
                function.contract.effects = Effects::Observable;
                (classes, kept)
            }
            None => (params.to_vec(), names.to_vec()),
        };
        function.params = append_range(&mut declared.signature, &params);
        function.parameters = append_range(&mut declared.parameters, &names);
        if let Returns::Values(returns) = function.returns {
            let returns = source.signature(returns);
            let returns: Vec<_> = plans[id.index()].as_ref().map_or_else(
                || returns.to_vec(),
                |plan| plan.kept_results.iter().map(|&r| returns[r]).collect(),
            );
            function.returns = Returns::Values(append_range(&mut declared.signature, &returns));
        }
    }
    declared
}

/// What each word of each block is known to hold: a block's address and
/// the word, and the value the word holds on every path reaching here.
type Known = HashMap<(ValueId, usize), ValueId>;

/// A block a function has, and how many words it takes.
#[derive(Clone, Copy)]
struct Block {
    at: ValueId,
    words: usize,
}

/// A branch being written: where each result is kept, if it is, and what
/// each arm that comes back knows as it yields.
struct Merge {
    homes: Vec<Option<(ValueId, usize)>>,
    arms: Vec<Known>,
}

/// Where a loop keeps what it carries.
struct Homes {
    /// For each value the loop carries, the word holding it, if any.
    state: Vec<Option<(ValueId, usize)>>,
    /// For each result, the word holding it as the loop breaks, if any.
    results: Vec<Option<(ValueId, usize)>>,
}

/// The most values a loop carries in registers before it keeps those it
/// can in a block.
const LOOP_REGISTERS: usize = 12;

struct FrameCalls {
    plans: Vec<Option<Plan>>,
    frames: Vec<u32>,
    /// What a region returns, where its yield becomes the function's
    /// return, as old values. Empty where a branch ending the region
    /// returned in each arm.
    tails: HashMap<RegionId, Vec<ValueId>>,
    id: FunctionId,
    /// The block this function was given, and the one its calls share.
    given: Option<Block>,
    own: Option<Block>,
    known: Known,
    /// The branches being written, innermost last.
    merges: Vec<Merge>,
    loops: Vec<Homes>,
    /// What each parameter given in the block was read from, so a use
    /// outside any loop can read it again where the word still holds it,
    /// rather than keep it in a register from the start: the word and the
    /// parameter's class.
    lazy: HashMap<ValueId, (usize, Class)>,
    /// What each value read again stands for.
    alias: HashMap<ValueId, ValueId>,
    /// The words each loop being written writes, innermost last.
    written: Vec<rustc_hash::FxHashSet<(ValueId, usize)>>,
    /// The regions being written, innermost last.
    regions: Vec<RegionId>,
}

fn offset(word: usize) -> Offset {
    Offset::Words(i32::try_from(word).expect("a word within a frame"))
}

/// How many of `classes` a call has to carry: a value that can be only one
/// number is written where it is read.
fn carried(classes: &[Class]) -> usize {
    classes
        .iter()
        .filter(|class| !matches!(class, Class::Bounded(bounds) if bounds.high == Some(bounds.low)))
        .count()
}

const fn held(class: Class) -> bool {
    matches!(class, Class::Word | Class::Bounded(_) | Class::Address)
}

fn meet(arms: Vec<Known>) -> Known {
    let mut arms = arms.into_iter();
    let Some(mut known) = arms.next() else {
        return Known::default();
    };
    for arm in arms {
        known.retain(|key, value| arm.get(key) == Some(value));
    }
    known
}

impl FrameCalls {
    fn plan(&self, id: FunctionId) -> Option<&Plan> {
        self.plans[id.index()].as_ref()
    }

    /// Whether this function has a block to keep track of.
    const fn tracks(&self) -> bool {
        self.given.is_some() || self.own.is_some()
    }

    /// Whether a word of `block` is known to hold `value`, or what it was
    /// read again for.
    fn holds(&self, block: ValueId, word: usize, value: ValueId) -> bool {
        let value = self.alias.get(&value).unwrap_or(&value);
        self.known.get(&(block, word)) == Some(value)
    }

    /// Write `value` into a word of `block`, unless it already holds it.
    fn put(&mut self, b: &mut Builder, block: ValueId, word: usize, value: ValueId) {
        if !self.holds(block, word, value) {
            b.store(Width::Word, block, offset(word), value);
            let value = self.alias.get(&value).copied().unwrap_or(value);
            self.known.insert((block, word), value);
            self.wrote(block, word..=word);
        }
    }

    /// A word of `block` read at `class`. A load answers a number, so an
    /// address is read as a word and converted, which costs nothing.
    fn get(&mut self, b: &mut Builder, block: ValueId, word: usize, class: Class) -> ValueId {
        let value = if class == Class::Address {
            let loaded = b.load(Width::Word, block, offset(word));
            b.convert(Class::Address, loaded)
        } else {
            b.load_as(Width::Word, block, offset(word), class)
        };
        self.known.insert((block, word), value);
        value
    }

    /// A parameter given in the block read again here, where its word still
    /// holds it and no loop would read it each time round: a load where it
    /// is used costs no more than reloading it from a spill, and needs no
    /// store to spill it.
    fn again(&mut self, b: &mut Builder, value: ValueId) -> Option<ValueId> {
        let &(word, class) = self.lazy.get(&value)?;
        let block = self.given?.at;
        if !self.loops.is_empty() || self.known.get(&(block, word)) != Some(&value) {
            return None;
        }
        let fresh = if class == Class::Address {
            let loaded = b.load(Width::Word, block, offset(word));
            b.convert(Class::Address, loaded)
        } else {
            b.load_as(Width::Word, block, offset(word), class)
        };
        self.alias.insert(fresh, value);
        Some(fresh)
    }

    /// What the new program reads for `old` here.
    fn read(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, old: ValueId) -> ValueId {
        let value = rebuild.value(old);
        self.again(b, value).unwrap_or(value)
    }

    fn reads(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        operands: super::Range,
    ) -> Vec<ValueId> {
        rebuild
            .source()
            .values(operands)
            .iter()
            .map(|&old| self.read(rebuild, b, old))
            .collect()
    }

    /// Forget what a call given `words` words of `block` from `from` may
    /// have written there.
    fn clobber(&mut self, block: ValueId, from: usize, words: usize) {
        self.known
            .retain(|&(at, word), _| at != block || word < from || word >= from + words);
        self.wrote(block, from..=from + words);
    }

    /// Note that every loop being written writes these words.
    fn wrote(&mut self, block: ValueId, words: std::ops::RangeInclusive<usize>) {
        for written in &mut self.written {
            written.extend(words.clone().map(|word| (block, word)));
        }
    }

    /// The branch ending `region`, which returns `returned`, if it yields
    /// what is returned: each arm then returns for itself.
    fn tail_branch(source: &Program, region: RegionId, returned: &[ValueId]) -> Option<usize> {
        let ops = source.region(region).ops.range();
        let last = ops.end.checked_sub(1).filter(|&at| at >= ops.start)?;
        let Op::If { .. } = source.ops[last] else {
            return None;
        };
        let results = source.values(source.results[last]);
        (!results.is_empty() && returned.iter().any(|value| results.contains(value)))
            .then_some(last)
    }

    /// What `region` returns as old values, if it ends the function: a
    /// return, or a yield an enclosing branch returns.
    fn returned(&self, source: &Program, region: RegionId) -> Option<Vec<ValueId>> {
        if let Some(returned) = self.tails.get(&region) {
            return (!returned.is_empty()).then(|| returned.clone());
        }
        match source.region(region).terminator {
            Some(Terminator {
                exit: Exit::Return,
                values,
                ..
            }) => Some(source.values(values).to_vec()),
            _ => None,
        }
    }

    /// Write `values` as the function's return: the planned results into
    /// the block it was given, where a word does not already hold them.
    fn return_(&mut self, b: &mut Builder, values: &[ValueId]) {
        let Some(plan) = self.plan(self.id).cloned() else {
            b.leave(Exit::Return, values);
            return;
        };
        let block = self.given.expect("a planned function is given a block").at;
        for &(result, word) in &plan.block_results {
            self.put(b, block, word, values[result]);
        }
        let kept: Vec<_> = plan.kept_results.iter().map(|&r| values[r]).collect();
        b.leave(Exit::Return, &kept);
    }

    /// Whether none of `words` of the block this function was given, at
    /// `given`, still holds a parameter that could be read again from there.
    fn is_spent(&self, given: ValueId, words: std::ops::Range<usize>) -> bool {
        words
            .filter_map(|word| self.known.get(&(given, word)))
            .all(|value| !self.lazy.contains_key(value))
    }

    /// Call `function` through a block: the block this function was given,
    /// where enough of the arguments already lie in it at some distance or
    /// nothing else does, otherwise the one its calls share. What a call
    /// through the block it was given answers is often in place to return.
    #[expect(
        clippy::too_many_lines,
        reason = "choosing the block, writing it, calling and reading back are one call"
    )]
    fn call(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        function: FunctionId,
        args: &[ValueId],
        results: &[ValueId],
    ) {
        let plan = self.plan(function).expect("a planned callee").clone();
        let own = self
            .own
            .expect("a caller of a planned function has a block");
        let in_place = |block: Block, from: usize| {
            plan.block_params
                .iter()
                .filter(|&&(param, word)| self.holds(block.at, from + word, args[param]))
                .count()
        };
        let mut best = (in_place(own, 0), own, 0);
        if let Some(given) = self.given {
            for from in 0..=given.words.saturating_sub(plan.words) {
                let found = in_place(given, from);
                let is_better = found > best.0
                    || found == best.0 && self.is_spent(given.at, from..from + plan.words);
                if plan.words <= given.words && is_better {
                    best = (found, given, from);
                }
            }
        }
        let (_, block, from) = best;
        for &(param, word) in &plan.block_params {
            self.put(b, block.at, from + word, args[param]);
        }
        let address = if from == 0 {
            block.at
        } else {
            let bytes = b.constant(
                Class::Word,
                u64::try_from(from * 8).expect("a small distance"),
            );
            b.binary(super::Binary::Add, block.at, bytes)
        };
        let mut passed: Vec<_> = plan.kept_params.iter().map(|&p| args[p]).collect();
        passed.push(address);
        let kept = b.call(function, &passed);
        self.clobber(block.at, from, plan.words);
        let source = rebuild.source();
        let mut fresh = vec![address; results.len()];
        for (&result, &value) in plan.kept_results.iter().zip(&kept) {
            fresh[result] = value;
        }
        for &(result, word) in &plan.block_results {
            fresh[result] = self.get(b, block.at, from + word, source.class(results[result]));
        }
        rebuild.stand(results, &fresh);
    }

    /// Write a branch, each arm starting from what is known before it and
    /// what is known after it what both arms that come back agree on.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        classes: &[Class],
        arms: [RegionId; 2],
    ) -> Vec<ValueId> {
        let depth = self.regions.len();
        let before = self.known.clone();
        let homes = Self::branch_homes(rebuild, &before, classes.len(), arms);
        self.merges.push(Merge {
            homes: homes.clone(),
            arms: Vec::new(),
        });
        let condition = self.read(rebuild, b, condition);
        let pass = std::cell::RefCell::new(&mut *self);
        let fresh = b.if_(
            condition,
            classes,
            |b| {
                let mut pass = pass.borrow_mut();
                pass.known.clone_from(&before);
                rebuild.region(b, arms[0], &[], &mut **pass);
            },
            |b| {
                let mut pass = pass.borrow_mut();
                pass.known.clone_from(&before);
                rebuild.region(b, arms[1], &[], &mut **pass);
            },
        );
        let merge = self.merges.pop().expect("the branch's own merge");
        self.known = meet(merge.arms);
        for (&home, &value) in homes.iter().zip(&fresh) {
            if let Some(home) = home {
                self.known.insert(home, value);
            }
        }
        self.regions.truncate(depth);
        fresh
    }

    /// Where a branch keeps each result: the word holding, before the
    /// branch, what some arm yields unchanged. An arm yielding something
    /// else writes it there, so a path that changes nothing writes nothing.
    fn branch_homes(
        rebuild: &Rebuild<'_>,
        before: &Known,
        count: usize,
        arms: [RegionId; 2],
    ) -> Vec<Option<(ValueId, usize)>> {
        let source = rebuild.source();
        let mut holding: HashMap<ValueId, (ValueId, usize)> = HashMap::default();
        for (&key, &value) in before {
            holding
                .entry(value)
                .and_modify(|home| *home = (*home).min(key))
                .or_insert(key);
        }
        let mut used = rustc_hash::FxHashSet::default();
        let holds = |old: ValueId| {
            rebuild
                .standing(old)
                .and_then(|new| holding.get(&new).copied())
        };
        (0..count)
            .map(|k| {
                let yielded: Vec<_> = arms
                    .iter()
                    .filter_map(|&arm| source.yielded(arm).map(|values| values[k]))
                    .collect();
                if !yielded.iter().all(|&value| held(source.class(value))) {
                    return None;
                }
                // One arm passes on what a word holds and the others make
                // something new, as a check that copies a shared list does.
                // A choice between two words already held keeps neither.
                let mut homes: Vec<_> = yielded.iter().filter_map(|&value| holds(value)).collect();
                homes.dedup();
                let &[home] = homes.as_slice() else {
                    return None;
                };
                used.insert(home).then_some(home)
            })
            .collect()
    }

    /// Where the loop keeps each value it carries: a word already holding
    /// what starts it, or the word a call in the loop takes it in.
    #[expect(
        clippy::too_many_lines,
        reason = "the homes of a loop's values and of its results are chosen together"
    )]
    fn homes(&self, source: &Program, initial: &[ValueId], body: RegionId) -> Homes {
        let params = source.values(source.region(body).params);
        let mut state = vec![None; params.len()];
        if params.len() <= LOOP_REGISTERS {
            return Homes {
                state,
                results: Vec::new(),
            };
        }
        let regions = loop_regions(source, body);
        let kept = kept_somewhere(source, &regions, params);
        let mut used = rustc_hash::FxHashSet::default();
        for (m, &start) in initial.iter().enumerate() {
            if !held(source.class(params[m])) || !kept[m] {
                continue;
            }
            if let Some((&home, _)) = self
                .known
                .iter()
                .filter(|&(home, &value)| value == start && !used.contains(home))
                .min_by_key(|&(&(_, word), _)| word)
            {
                used.insert(home);
                state[m] = Some(home);
            }
        }
        if let Some(own) = self.own {
            for (op, _) in source.walk_within(body) {
                let Op::Call { function, args, .. } = *op else {
                    continue;
                };
                let Some(plan) = self.plan(function) else {
                    continue;
                };
                let args = source.values(args);
                for &(param, word) in &plan.block_params {
                    if let Some(m) = params.iter().position(|&p| p == args[param])
                        && state[m].is_none()
                        && kept[m]
                        && held(source.class(params[m]))
                        && used.insert((own.at, word))
                    {
                        state[m] = Some((own.at, word));
                    }
                }
            }
        }
        let breaks: Vec<_> = regions
            .iter()
            .filter_map(|&region| match source.region(region).terminator {
                Some(Terminator {
                    exit: Exit::Break,
                    values,
                    ..
                }) => Some(source.values(values)),
                _ => None,
            })
            .collect();
        let count = breaks.first().map_or(0, |values| values.len());
        let results = (0..count)
            .map(|k| {
                let m = params.iter().position(|&p| p == breaks[0][k])?;
                (breaks.iter().all(|values| values[k] == params[m]))
                    .then_some(state[m])
                    .flatten()
            })
            .collect();
        Homes { state, results }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "writing the homes, building the loop and restoring what memory holds are one loop"
    )]
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: super::Range,
        body: RegionId,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        // A loop iterates at the classes it was written with, however much
        // narrower what now starts it is.
        let initial: Vec<_> = rebuild
            .args(initial)
            .into_iter()
            .zip(params)
            .map(|(value, &param)| {
                let class = source.class(param);
                if b.class(value) == class {
                    value
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        let homes = self.homes(source, &initial, body);
        for (m, home) in homes.state.iter().enumerate() {
            if let &Some((block, word)) = home {
                self.put(b, block, word, initial[m]);
            }
        }
        let carried: Vec<_> = (0..params.len())
            .filter(|&m| homes.state[m].is_none())
            .collect();
        let answered: Vec<_> = (0..results.len())
            .filter(|&k| homes.results.get(k).is_none_or(Option::is_none))
            .collect();
        let state = homes.state.clone();
        let breaks = homes.results.clone();
        let answers: Vec<_> = answered.iter().map(|&k| source.class(results[k])).collect();
        let starting: Vec<_> = carried.iter().map(|&m| initial[m]).collect();
        let held = rebuild.carried(b, body, &initial);
        let held: Vec<_> = carried.iter().map(|&m| held[m]).collect();
        let depth = self.regions.len();
        let before = self.known.clone();
        self.loops.push(homes);
        self.written.push(rustc_hash::FxHashSet::default());
        let pass = std::cell::RefCell::new(&mut *self);
        let fresh = b.loop_carrying(&held, &starting, &answers, |b, new| {
            let mut pass = pass.borrow_mut();
            pass.known.clear();
            let mut old = vec![None; params.len()];
            for (&m, &value) in carried.iter().zip(new) {
                old[m] = Some(value);
            }
            for (m, home) in state.iter().enumerate() {
                if let &Some((block, word)) = home {
                    old[m] = Some(pass.get(b, block, word, source.class(params[m])));
                }
            }
            let old: Vec<_> = old
                .into_iter()
                .map(|value| value.expect("every value the loop carries"))
                .collect();
            rebuild.region(b, body, &old, &mut **pass);
        });
        self.loops.pop();
        self.regions.truncate(depth);
        // What the loop never wrote holds what it held before it.
        let written = self.written.pop().expect("the loop's own writes");
        self.known = before;
        self.known.retain(|key, _| !written.contains(key));
        let mut out = vec![None; results.len()];
        for (&k, &value) in answered.iter().zip(&fresh) {
            out[k] = Some(value);
        }
        for (k, home) in breaks.iter().enumerate() {
            if let &Some((block, word)) = home {
                out[k] = Some(self.get(b, block, word, source.class(results[k])));
            }
        }
        let out: Vec<_> = out
            .into_iter()
            .map(|value| value.expect("every result"))
            .collect();
        rebuild.stand(results, &out);
    }
}

impl rewrite::Pass for FrameCalls {
    fn region(&mut self, id: RegionId) {
        self.regions.push(id);
    }

    fn enter(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        self.regions.clear();
        self.tails.clear();
        self.known.clear();
        self.merges.clear();
        self.loops.clear();
        self.written.clear();
        self.lazy.clear();
        self.alias.clear();
        self.id = function;
        let bytes = self.frames[function.index()];
        self.own = (bytes > 0).then(|| Block {
            at: b.frame(bytes, Alignment::new(8).expect("a word alignment")),
            words: usize::try_from(bytes / 8).expect("a block within a frame"),
        });
        let Some(plan) = self.plan(function).cloned() else {
            self.given = None;
            return params.to_vec();
        };
        let classes = source.signature(source.function(function).params);
        let at = *params.last().expect("a planned function is given a block");
        self.given = Some(Block {
            at,
            words: plan.words,
        });
        let mut old = vec![at; classes.len()];
        for (&param, &value) in plan.kept_params.iter().zip(params) {
            old[param] = value;
        }
        for &(param, word) in &plan.block_params {
            old[param] = self.get(b, at, word, classes[param]);
            self.lazy.insert(old[param], (word, classes[param]));
        }
        old
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one match over the operations the pass changes"
    )]
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if !self.tracks() {
            return false;
        }
        let source = rebuild.source();
        match op {
            Op::Call { function, args, .. } if self.plan(function).is_some() => {
                let args = self.reads(rebuild, b, args);
                self.call(rebuild, b, function, &args, results);
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                let region = *self.regions.last().expect("inside a region");
                let last = source.region(region).ops.range().end - 1;
                let tail = self
                    .given
                    .and_then(|_| self.returned(source, region))
                    .filter(|returned| {
                        Self::tail_branch(source, region, returned) == Some(last)
                            && source.values(source.results[last]) == results
                    });
                if let Some(returned) = tail {
                    for arm in [then_region, else_region] {
                        if let Some(yielded) = source.yielded(arm) {
                            let arm_returns = returned
                                .iter()
                                .map(|value| {
                                    results
                                        .iter()
                                        .position(|result| result == value)
                                        .map_or(*value, |at| yielded[at])
                                })
                                .collect();
                            self.tails.insert(arm, arm_returns);
                        }
                    }
                    self.branch(rebuild, b, condition, &[], [then_region, else_region]);
                    // Each arm returned, so nothing reads what the branch
                    // answered.
                    let unused = b.constant(Class::Word, 0);
                    for &result in results {
                        rebuild.stands_for(result, unused);
                    }
                    self.tails.insert(region, Vec::new());
                    return true;
                }
                let classes = rebuild.classes(results);
                let fresh =
                    self.branch(rebuild, b, condition, &classes, [then_region, else_region]);
                rebuild.stand(results, &fresh);
            }
            Op::Loop { initial, body } => {
                self.loop_(rebuild, b, initial, body, results);
            }
            plain => {
                let mut restore = Vec::new();
                for old in source.operands(&plain) {
                    let value = rebuild.value(old);
                    if let Some(fresh) = self.again(b, value) {
                        rebuild.restand(old, Some(fresh));
                        restore.push((old, value));
                    }
                }
                rebuild.plain(b, plain, results);
                for (old, value) in restore {
                    rebuild.restand(old, Some(value));
                }
            }
        }
        true
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one match over the ways a region leaves"
    )]
    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if !self.tracks() {
            return false;
        }
        let region = *self.regions.last().expect("inside a region");
        if let Some(returned) = self.tails.get(&region).cloned() {
            // A region whose closing branch returned in each arm leaves
            // nothing after it.
            if !returned.is_empty() {
                let values: Vec<_> = returned
                    .iter()
                    .map(|&old| self.read(rebuild, b, old))
                    .collect();
                self.return_(b, &values);
            }
            return true;
        }
        let args = self.reads(rebuild, b, terminator.values);
        match terminator.exit {
            Exit::Yield => {
                let homes = self
                    .merges
                    .last()
                    .map(|merge| merge.homes.clone())
                    .unwrap_or_default();
                for (k, home) in homes.into_iter().enumerate() {
                    if let Some((block, word)) = home {
                        self.put(b, block, word, args[k]);
                    }
                }
                let known = self.known.clone();
                if let Some(merge) = self.merges.last_mut() {
                    merge.arms.push(known);
                }
                b.leave(Exit::Yield, &args);
            }
            Exit::Return if self.given.is_some() => {
                self.return_(b, &args);
            }
            Exit::TailCall(callee) if callee == self.id && self.given.is_some() => {
                let plan = self.plan(callee).expect("a plan").clone();
                let block = self.given.expect("a block").at;
                for &(param, word) in &plan.block_params {
                    self.put(b, block, word, args[param]);
                }
                let mut passed: Vec<_> = plan.kept_params.iter().map(|&p| args[p]).collect();
                passed.push(block);
                b.leave(Exit::TailCall(callee), &passed);
            }
            Exit::Continue | Exit::Break => {
                let loop_homes = self.loops.last().expect("inside a loop");
                let places = if terminator.exit == Exit::Continue {
                    &loop_homes.state
                } else {
                    &loop_homes.results
                };
                let homed: Vec<_> = places
                    .iter()
                    .enumerate()
                    .filter_map(|(at, home)| home.map(|home| (at, home)))
                    .collect();
                let kept: Vec<_> = (0..args.len())
                    .filter(|&at| places.get(at).is_none_or(Option::is_none))
                    .map(|at| args[at])
                    .collect();
                for (at, (block, word)) in homed {
                    self.put(b, block, word, args[at]);
                }
                b.leave(terminator.exit, &kept);
            }
            exit => {
                b.leave(exit, &args);
            }
        }
        true
    }
}
