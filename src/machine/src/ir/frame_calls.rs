//! Passes values that don't fit in registers through a block in the caller's
//! frame.
//!
//! A target passes a fixed number of values in registers and the rest on the
//! stack. Suppose a function takes a large record and returns it, changed or
//! not, such as one that updates an order book. Each word of the record is then
//! copied several times in a call. The caller copies it from its spill slot to
//! the stack. The callee copies it from there to its own spill slot, and back
//! out when it returns. The caller then copies the result into its spill slot.
//!
//! This pass changes a function that returns more values than the result
//! registers hold. Its caller passes the address of a block in the caller's
//! frame, much as Rust passes `&mut self`. The function reads its parameters
//! from the block and writes its results to the same block. If a result is an
//! unchanged parameter on some path, it uses that parameter's word. The return
//! is copied into the arms of the branches that end the function, so each path
//! writes only the words that it changed.
//!
//! A function keeps its signature in these cases:
//!
//! - Its results fit in registers. Parameters that don't fit cost no more on
//!   the stack than in a block.
//! - It isn't called repeatedly, so there are too few calls to save copies on.
//! - Its block would hold more than twice as many words as the stack would.
//! - It makes a tail call to a different function that returns, or receives
//!   one. A tail call passes on the block that the function was given, and that
//!   block is laid out for the first function.
//!
//! A function that calls itself in tail position uses one block for the whole
//! recursion.
//!
//! All the calls in a caller share one block in its frame, because the results
//! of one call are read before the next call writes its arguments. If the
//! caller was itself given a block and has finished with the values in it, it
//! can pass that block instead.

use rustc_hash::FxHashMap as HashMap;

use barb::index::append_range;

use super::contract::{Effects, Passing};
use super::model::Parameter;
use super::program::Within;
use super::rewrite::{self, Declarations, Rebuild};
use super::{
    Alignment, Builder, Class, Exit, FRAME_LIMIT, FrameLayout, FunctionId, Offset, Op, Program,
    RegionId, Returns, Slot, Terminator, ValueId, Width,
};

/// The most words in one function's block, which is well below the frame limit.
const MOST_WORDS: usize = 128;

#[derive(Clone, Debug, Default)]
struct Plan {
    /// Positions of the parameters passed in registers. The block's address is
    /// passed after them.
    kept_params: Vec<usize>,
    /// Positions of the parameters passed in the block, each with its word.
    block_params: Vec<(usize, usize)>,
    /// Positions of the results returned in registers.
    kept_results: Vec<usize>,
    /// Positions of the results returned in the block, each with its word.
    block_results: Vec<(usize, usize)>,
    words: usize,
}

impl Plan {
    fn bytes(&self) -> u32 {
        u32::try_from(self.words * 8).expect("a block within a frame")
    }
}

/// Rewrites `source` so that functions with too many results for registers
/// return them in a block in the caller's frame.
///
/// `arguments` and `results` are the numbers of values that a call passes and
/// returns in registers. Returns `None` if no function changes.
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
    // If a function returns the result of a call, its threads depend on the
    // callee's. Each round follows one more call.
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

/// Marks the functions that make or receive a tail call to a different
/// function, unless that function never returns.
fn tail_calls_between(source: &Program) -> Vec<bool> {
    let mut excluded = vec![false; source.functions.len()];
    for (id, function) in source.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        for region in source.regions(body, Within::Function) {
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

/// Marks the functions that are called repeatedly: from a loop, from a function
/// that calls itself, or from another function marked here.
///
/// A block saves copies between calls, so a single call has nothing to gain.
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
            || source.tail_calls_within(body).any(|callee| callee == id);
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

/// Drops plans until every frame fits the limit.
///
/// Each caller's frame holds a block beside the slots that it already has. If a
/// frame would be too large, every function it calls loses its plan.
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
    // Results that fit in registers are cheaper there. For parameters alone, a
    // block needs a register and an address, and the stack doesn't.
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
    // If a tail call to itself changes a parameter each time, the parameter
    // stays in a register if there's room. In the block it would be written and
    // read back each time.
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
    // Each word in the block is written and read once per call, as it would be
    // on the stack. A block much larger than the stack arguments and results
    // would copy more than it saves.
    let stacked = carried(params).saturating_sub(arguments) + carried(answers) - results;
    (plan.words > 0 && plan.words <= MOST_WORDS && plan.words <= 2 * stacked).then_some(plan)
}

/// Chooses the results returned in the block. These are the ones that thread a
/// parameter, and then as many of the last others as don't fit in the result
/// registers.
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

/// Marks the parameters that some tail call of the function to itself changes.
fn varying(source: &Program, id: FunctionId, body: RegionId) -> Vec<bool> {
    let params = source.params(body);
    let mut varying = vec![false; params.len()];
    for region in source.regions(body, Within::Function) {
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

/// Finds the parameters that a function returns unchanged.
struct Tracer<'a> {
    source: &'a Program,
    writers: Vec<Option<(usize, usize)>>,
    /// The initial value of each loop parameter.
    initial: HashMap<ValueId, ValueId>,
    /// For each function, the parameter that each result returns unchanged on
    /// some path, as far as is known.
    threads: Vec<Vec<Option<usize>>>,
}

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
                for (&param, &value) in source.params(body).iter().zip(source.values(start)) {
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

    /// Finds the parameter that each result returns unchanged on some path.
    ///
    /// It looks through branches, loops that break with a value they started
    /// with, and calls that return an argument. If a result could have several
    /// parameters, the one that the most returns use is chosen.
    fn threads(&self, id: FunctionId, body: RegionId) -> Vec<Option<usize>> {
        let source = self.source;
        let params: HashMap<ValueId, usize> = source
            .params(body)
            .iter()
            .enumerate()
            .map(|(position, &value)| (value, position))
            .collect();
        let answers = source
            .signature(source.function(id).returns.classes())
            .len();
        let mut votes: Vec<HashMap<usize, usize>> = vec![HashMap::default(); answers];
        for region in source.regions(body, Within::Function) {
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
            branch @ Op::If { .. } => {
                for arm in branch.regions() {
                    if let Some(yielded) = source.yielded(arm) {
                        self.origin(params, yielded[position], seen, found);
                    }
                }
            }
            Op::Loop { body, .. } => {
                for region in source.regions(body, Within::Loop) {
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

#[derive(Clone, Copy, Default)]
struct Forwarding {
    /// Some path passes this parameter on, possibly through a branch.
    kept: bool,
    /// Some back edge passes something other than the parameter itself.
    changed: bool,
}

/// How the loop forwards its parameters, and whether it contains another loop.
///
/// Prefer a register for a parameter replaced on every round. A block
/// would need both a write and a read. If some path passes it on unchanged,
/// the block can save that path a write.
fn forwarding(
    source: &Program,
    regions: &[RegionId],
    params: &[ValueId],
) -> (Vec<Forwarding>, bool) {
    let mut has_inner_loop = false;
    let mut answers = HashMap::default();
    for &region in regions {
        for (op, results) in source.walk(region) {
            has_inner_loop |= matches!(op, Op::Loop { .. });
            if let Some((_, arms)) = op.branch() {
                for (k, &result) in results.iter().enumerate() {
                    answers.insert(result, (arms, k));
                }
            }
        }
    }
    let mut passed = vec![Forwarding::default(); params.len()];
    for &region in regions {
        if let Some(Terminator {
            exit: Exit::Continue,
            values,
            ..
        }) = source.region(region).terminator
        {
            for (at, (&arg, &param)) in source.values(values).iter().zip(params).enumerate() {
                passed[at].changed |= arg != param;
                passed[at].kept |= passes_on(source, &answers, arg, param, PASSING_DEPTH);
            }
        }
    }
    (passed, has_inner_loop)
}

/// The number of nested branches that [`passes_on`] looks through.
const PASSING_DEPTH: usize = 4;

/// Returns whether `value` is `param`, or the result of a branch with an arm
/// that yields `param`, looking through `depth` nested branches.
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

/// The bytes that the slots take where a block lies before them.
fn frame_bytes(source: &Program, body: Option<RegionId>) -> u32 {
    let slots = body.map_or(0, |body| FrameLayout::of(source, body).bytes());
    slots.next_multiple_of(8)
}

/// Returns the size in bytes of the block that each function needs in its frame
/// for the calls it makes.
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

/// The known contents of blocks. The key is a block's address and a word in it.
/// The value is what the word holds on every path to this point.
type Known = HashMap<(ValueId, usize), ValueId>;

#[derive(Clone, Copy)]
struct Block {
    at: ValueId,
    words: usize,
}

/// A branch that is being written. `homes` has the word that holds each result,
/// if any. `arms` has the known contents at the end of each arm that yields.
struct Merge {
    homes: Vec<Option<(ValueId, usize)>>,
    arms: Vec<Known>,
}

/// The words that hold a loop's values.
struct Homes {
    /// The word that holds each value the loop carries, if any.
    state: Vec<Option<(ValueId, usize)>>,
    /// The word that holds each result when the loop breaks, if any.
    results: Vec<Option<(ValueId, usize)>>,
}

/// The most values that a loop carries in registers. A loop with more keeps
/// those it can in a block.
const LOOP_REGISTERS: usize = 12;

struct FrameCalls {
    plans: Vec<Option<Plan>>,
    frames: Vec<u32>,
    /// For a region that ends the function by yielding, the old values that the
    /// function returns. The list is empty if a branch at the end of the region
    /// has already returned in each arm.
    tails: HashMap<RegionId, Vec<ValueId>>,
    id: FunctionId,
    /// The block that this function was given, and the block that its own calls
    /// share.
    given: Option<Block>,
    own: Option<Block>,
    known: Known,
    /// The branches being written, with the innermost last.
    merges: Vec<Merge>,
    loops: Vec<Homes>,
    /// The word and class of each parameter passed in the block. A use outside
    /// a loop can load the parameter again while the word still holds it, which
    /// avoids keeping it in a register from the start.
    lazy: HashMap<ValueId, (usize, Class)>,
    /// Maps each value that was loaded again to the original parameter.
    alias: HashMap<ValueId, ValueId>,
    /// The words written by each loop being rebuilt, with the innermost last.
    written: Vec<rustc_hash::FxHashSet<(ValueId, usize)>>,
    /// The regions being rebuilt, with the innermost last.
    regions: Vec<RegionId>,
}

fn offset(word: usize) -> Offset {
    Offset::Words(i32::try_from(word).expect("a word within a frame"))
}

/// Counts the `classes` that a call has to pass. A value with only one possible
/// number is written as a constant where it's read.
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

    /// Returns whether this function has a block, its own or one it was given.
    const fn tracks(&self) -> bool {
        self.given.is_some() || self.own.is_some()
    }

    /// Returns whether a word of `block` is known to hold `value`, or the
    /// parameter that `value` was loaded again from.
    fn holds(&self, block: ValueId, word: usize, value: ValueId) -> bool {
        let value = self.alias.get(&value).unwrap_or(&value);
        self.known.get(&(block, word)) == Some(value)
    }

    /// Writes `value` to a word of `block`, unless the word already holds it.
    fn put(&mut self, b: &mut Builder, block: ValueId, word: usize, value: ValueId) {
        if !self.holds(block, word, value) {
            b.store(Width::Word, block, offset(word), value);
            let value = self.alias.get(&value).copied().unwrap_or(value);
            self.known.insert((block, word), value);
            self.wrote(block, word..=word);
        }
    }

    /// Loads a word of `block` as `class`. A load returns a number, so an
    /// address is loaded as a word and then converted, which costs nothing.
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

    /// Loads a parameter from the block again, if its word still holds it.
    ///
    /// This costs no more than reloading the parameter from a spill slot, and
    /// it saves the store that would spill it. It isn't done in a loop, which
    /// would load the parameter on every iteration.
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

    /// Returns the new value to use for `old` here, which may be a fresh load.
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

    /// Forgets the contents of the `words` words of `block` starting at `from`,
    /// because a call may have written them.
    fn clobber(&mut self, block: ValueId, from: usize, words: usize) {
        self.known
            .retain(|&(at, word), _| at != block || word < from || word >= from + words);
        self.wrote(block, from..=from + words);
    }

    /// Records that these words are written in every loop being rebuilt.
    fn wrote(&mut self, block: ValueId, words: std::ops::RangeInclusive<usize>) {
        for written in &mut self.written {
            written.extend(words.clone().map(|word| (block, word)));
        }
    }

    /// Returns the index of the branch that ends `region`, if the function
    /// returns any of its results. Each arm can then return for itself.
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

    /// Returns the old values that the function returns at the end of `region`,
    /// or `None` if `region` doesn't end the function. The region may return
    /// itself, or yield to a branch that returns.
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

    /// Returns `values` from the function. Results that go in the block are
    /// written there unless their word already holds them.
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

    /// Returns whether no word in `words` of the given block still holds a
    /// parameter that could be loaded again.
    fn is_spent(&self, given: ValueId, words: std::ops::Range<usize>) -> bool {
        words
            .filter_map(|word| self.known.get(&(given, word)))
            .all(|value| !self.lazy.contains_key(value))
    }

    /// Calls `function` through a block, choosing the block that already holds
    /// the most arguments in place.
    ///
    /// The choice is between the block that this function's calls share and any
    /// part of the block it was given. If they are equal, the given block is
    /// used when no parameter is still needed from that part. Results left in
    /// the given block are often already in place to be returned.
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

    /// Writes a branch. Both arms start with the block contents known before
    /// it. Afterwards, only what all the arms that yield agree on is known.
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

    /// Chooses a word to hold each result of a branch. This is the word that
    /// held the value before the branch, if some arm yields the value
    /// unchanged. An arm that yields something else writes it there.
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
                // A check that copies a list only if it's shared yields the old
                // list in one arm and a new one in the other. If the arms yield
                // values from two different words, no word is chosen.
                let mut homes: Vec<_> = yielded.iter().filter_map(|&value| holds(value)).collect();
                homes.dedup();
                let &[home] = homes.as_slice() else {
                    return None;
                };
                used.insert(home).then_some(home)
            })
            .collect()
    }

    /// Chooses a word for each value the loop carries: one that already holds
    /// the initial value, or the one that a call in the loop reads it from.
    #[expect(
        clippy::too_many_lines,
        reason = "the homes of a loop's values and of its results are chosen together"
    )]
    fn homes(&self, source: &Program, initial: &[ValueId], body: RegionId) -> Homes {
        let params = source.params(body);
        let mut state = vec![None; params.len()];
        if params.len() <= LOOP_REGISTERS {
            return Homes {
                state,
                results: Vec::new(),
            };
        }
        let regions = source.regions(body, Within::Loop);
        let (passed, has_inner_loop) = forwarding(source, &regions, params);
        // Leave an unchanged parameter for steady to remove. Keeping it
        // in a block forces a load each round. Keep an existing slot across
        // inner loops, where holding it live can spill other values.
        let mut used = rustc_hash::FxHashSet::default();
        for (m, &start) in initial.iter().enumerate() {
            if !held(source.class(params[m]))
                || !passed[m].kept
                || (!passed[m].changed && !has_inner_loop)
            {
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
                        // A fixed argument needs no new slot just to carry it around the loop.
                        && passed[m].kept
                        && passed[m].changed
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
        let params = source.params(body);
        // A loop's values keep the classes that the loop was written with, even
        // if the new initial values have narrower ones.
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
        let held = rebuild.held(body);
        let held: Vec<_> = carried.iter().map(|&m| held[m]).collect();
        let depth = self.regions.len();
        let before = self.known.clone();
        self.loops.push(homes);
        self.written.push(rustc_hash::FxHashSet::default());
        let pass = std::cell::RefCell::new(&mut *self);
        let fresh = b.loop_at(&held, &starting, &answers, |b, new| {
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
        // A word that the loop never writes still holds its earlier value.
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
                    // Each arm returned, so the results of the branch are never
                    // read.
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
            // If the last branch returned in each arm, nothing is left to
            // write.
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

#[cfg(test)]
mod tests {
    use super::{LOOP_REGISTERS, pass_in_frames};
    use crate::ir::{Binary, Class, FunctionId, Layout, Op, Program, Relation, steady, validate};

    // The first word counts, the second changes only on the first round,
    // and every other word goes straight back to the start.
    fn wide_loop(nested: bool) -> (Program, FunctionId) {
        let (mut p, main) = Program::new("main");
        p.bind_layout(Layout { word_bits: 64 }).unwrap();
        let words = [Class::Word; LOOP_REGISTERS + 1];
        let step = p.declare("step", &words, &words);
        p.define(step, |b, args| {
            let result = b.loop_(args, &words, |b, state| {
                let zero = b.constant(Class::Word, 0);
                let one = b.constant(Class::Word, 1);
                let limit = if nested {
                    b.loop_(&[], &[Class::Word], |b, _| b.break_(&[state[2]]))[0]
                } else {
                    state[2]
                };
                let done = b.compare(Relation::Equal, state[0], limit);
                b.exit_if(done, |b| b.break_(state));
                let first = b.compare(Relation::Equal, state[0], zero);
                let mut next = state.to_vec();
                next[0] = b.binary(Binary::Add, state[0], one);
                next[1] = b.if_(
                    first,
                    &[Class::Word],
                    |b| b.yield_(&[one]),
                    |b| b.yield_(&[state[1]]),
                )[0];
                b.continue_(&next);
            });
            b.ret(&result);
        });
        p.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let result = b.loop_(&[zero], &[Class::Word], |b, state| {
                let mut args = [one; LOOP_REGISTERS + 1];
                args[0] = state[0];
                let answers = b.call(step, &args);
                b.break_(&answers[..1]);
            });
            b.ret(&result);
        });
        (p, step)
    }

    fn loads_per_round(nested: bool) -> usize {
        let (p, step) = wide_loop(nested);
        let framed = pass_in_frames(&p, 2, 1).unwrap();
        let ready = steady(&framed);
        validate(&ready).unwrap();
        let entry = ready.function(step).body().unwrap();
        let body = ready
            .walk(entry)
            .find_map(|(op, _)| match *op {
                Op::Loop { body, .. } => Some(body),
                _ => None,
            })
            .unwrap();
        assert_eq!(ready.region(body).params.len(), 1);
        ready
            .ops(body)
            .iter()
            .filter(|op| matches!(op, Op::Load { .. }))
            .count()
    }

    #[test]
    fn loads_only_the_partly_forwarded_word_each_round() {
        assert_eq!(loads_per_round(false), 1);
    }

    #[test]
    fn keeps_existing_slots_across_inner_loops() {
        assert_eq!(loads_per_round(true), LOOP_REGISTERS);
    }
}
