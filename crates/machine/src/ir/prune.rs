//! Delete unused computations and results from the lowered IR.
//!
//! Calls and observable stores remain even when their results are unused. Entry
//! and external signatures follow their interface contracts. A pure loop whose
//! result is unused is left out only where it is seen to end, so one with
//! [`Op::MayNotEnd`] stays: its result may be unused only because of what is
//! known of it, which holds once the loop has ended.

use super::liveness::Live;
use super::{Definition, Op, Origin, Program, Range, Region, Returns, Span, Terminator};

/// `program` without what nothing reads or calls: instructions, what
/// functions take and return, and what branches and loops carry.
#[must_use]
pub(crate) fn prune(mut program: Program) -> Program {
    let live = Live::of(&program);
    let dropped: Vec<_> = (0..program.ops.len()).map(|at| !live.needs(at)).collect();
    for region in program.regions.ids() {
        if !live.reaches(region) {
            program.regions[region] = Region::EMPTY;
        } else if let Some(Terminator { exit, values }) = program.region(region).terminator {
            let kept = live.carried(&program, region, exit);
            let values = keep(&mut program, values, &kept);
            program.regions[region].terminator = Some(Terminator { exit, values });
        }
    }
    for at in (0..program.ops.len()).filter(|&at| !dropped[at]) {
        let results = program.results[at];
        let read = live.read_of(program.values(results));
        match program.ops[at] {
            Op::If { .. } => program.results[at] = keep(&mut program, results, &read),
            Op::Loop { initial, body } => {
                let taken = live.taken(&program, body);
                let initial = keep(&mut program, initial, &taken);
                program.ops[at] = Op::Loop { initial, body };
                program.results[at] = keep(&mut program, results, &read);
            }
            Op::Call { function, args, .. } => {
                let taken = live.passed(&program, function);
                let kept = keep(&mut program, args, &taken);
                if let Op::Call { args, .. } = &mut program.ops[at] {
                    *args = kept;
                }
                program.results[at] = keep(&mut program, results, live.returned(function));
            }
            _ => {}
        }
    }
    sign_again(&mut program, &live);
    for region in program.regions.ids() {
        let taken = live.taken(&program, region);
        let params = program.region(region).params;
        program.regions[region].params = keep(&mut program, params, &taken);
    }
    super::rewrite::compact(&mut program, &dropped);
    super::rewrite::renumber(&mut program);
    pack(&mut program);
    program
}

const ALIGNED: u32 = 16;

/// Preserve data IDs and existing alignment up to `ALIGNED` so surviving
/// references stay valid. Globals whose bytes are all zero follow the
/// others, so an image need hold only the first part: the rest is zeros the
/// loader supplies.
fn pack(program: &mut Program) {
    let named = named(program);
    let within_table = within_table(program);
    let zeroed = zeroed(program);
    let (mut data, mut globals) = (Vec::new(), Vec::new());
    let mut spans: Vec<Span> = program.spans.iter().copied().collect();
    for pass in [false, true] {
        for (at, span) in spans.iter_mut().enumerate() {
            if zeroed[at] != pass {
                continue;
            }
            if !named[at] {
                *span = Span {
                    origin: span.origin,
                    start: 0,
                    len: 0,
                };
                continue;
            }
            let (from, to) = match span.origin {
                Origin::Data => (&program.data, &mut data),
                Origin::Globals => (&program.globals, &mut globals),
            };
            if !within_table.contains(&at) {
                let alignment = 1 << span.start.trailing_zeros().min(ALIGNED.trailing_zeros());
                to.resize(to.len().next_multiple_of(alignment), 0);
            }
            let (start, len) = range(span);
            span.start = u32::try_from(to.len()).expect("no longer than it was");
            to.extend_from_slice(&from[start..start + len]);
        }
    }
    for (slot, span) in program.spans.iter_mut().zip(spans) {
        *slot = span;
    }
    program.data = data;
    program.globals = globals;
}

/// The slots of the table of cell sizes after its first. `cell.sweep` walks the
/// table by stride, so each must follow the last without padding.
fn within_table(program: &Program) -> std::ops::Range<usize> {
    program
        .kept_heap
        .and_then(|heap| heap.runs)
        .map_or(0..0, |runs| {
            let first = runs.slots.index();
            first + 1..first + runs.count
        })
}

/// Which data an instruction addresses.
fn named(program: &Program) -> Vec<bool> {
    let mut named = vec![false; program.spans.len()];
    for op in &program.ops {
        if let Op::AddressOf(data) | Op::NaturalConstant(data) = *op {
            named[data.index()] = true;
        }
    }
    // The sweep reads and writes a slot without a direct cell.take too.
    let rest = within_table(program);
    if !rest.is_empty() && named[rest.start - 1] {
        named[rest].fill(true);
    }
    named
}

/// Which data are globals of nothing but zeros.
fn zeroed(program: &Program) -> Vec<bool> {
    let zero = |span: &Span| {
        let (start, len) = range(span);
        span.origin == Origin::Globals
            && program.globals[start..start + len]
                .iter()
                .all(|&byte| byte == 0)
    };
    program.spans.iter().map(zero).collect()
}

fn range(span: &Span) -> (usize, usize) {
    let start = usize::try_from(span.start).expect("a validated datum offset");
    let len = usize::try_from(span.len).expect("a validated datum length");
    (start, len)
}

/// Write the signature pool again, so unused classes do not survive through
/// old signatures. A function nothing calls becomes a declaration, which
/// costs nothing, so that the IDs of others stay.
fn sign_again(program: &mut Program, live: &Live) {
    let classes = std::mem::take(&mut program.signature);
    let names = std::mem::take(&mut program.parameters);
    for id in program.functions.ids() {
        let taken = live.passed(program, id);
        let function = &mut program.functions[id];
        function.params = cut(&mut program.signature, &classes, function.params, &taken);
        function.parameters = cut(&mut program.parameters, &names, function.parameters, &taken);
        if let Returns::Values(returns) = function.returns {
            let returns = cut(&mut program.signature, &classes, returns, live.returned(id));
            function.returns = Returns::Values(returns);
        }
        if !live.calls(id) {
            function.definition = Definition::External;
        }
    }
}

/// What `kept` marks of `run` in `from`, added to `pool`.
fn cut<T: Copy>(pool: &mut Vec<T>, from: &[T], run: Range, kept: &[bool]) -> Range {
    let start = pool.len();
    let each = from[run.range()].iter().zip(kept);
    pool.extend(each.filter(|&(_, &kept)| kept).map(|(&each, _)| each));
    Range::of(start, pool.len() - start)
}

/// The values of `run` that `kept` marks, as a run of their own.
fn keep(program: &mut Program, run: Range, kept: &[bool]) -> Range {
    if kept.iter().all(|&kept| kept) {
        return run;
    }
    let values: Vec<_> = (program.values(run).iter().zip(kept))
        .filter(|&(_, &kept)| kept)
        .map(|(&value, _)| value)
        .collect();
    program.store_operands(&values)
}
