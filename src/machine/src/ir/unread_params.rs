//! Removes parameters that nothing reads from functions and loops.
//!
//! A function that walks a record takes all its fields. Once its callers read
//! the unchanged fields from what they passed, the function may read only a few
//! and pass the rest to its own recursive calls or next rounds. Every call
//! still passes all of them. If they don't fit in the target's registers, each
//! call writes them to memory and reads them back.
//!
//! A parameter that is only passed on, to a function or to the next round of a
//! loop, is read if the parameter it becomes is read. Any other use reads it. A
//! parameter that isn't read is removed, together with its arguments.
//!
//! The entry and functions without a body keep their signatures. So do
//! functions that a later tier recognizes by the order of their parameters. The
//! start and length after a buffer are also kept, because the uniqueness
//! analysis finds the parts of a list by their position after its buffer.

use rustc_hash::FxHashMap as HashMap;

use super::model::{Exit, Terminator};
use super::prune::keep_run;
use super::{Class, FunctionId, Op, Program, Range, RegionId, ValueId};

/// Removes unread parameters. Like pruning, this leaves unwritten values for
/// the final compaction, so other bodies keep their original value IDs.
#[must_use]
pub(crate) fn unread_params(program: &mut Program) -> bool {
    let Walk {
        read,
        boundaries,
        sites,
        ..
    } = Walk::of(program);
    let mut masks = HashMap::default();
    for (body, function) in boundaries {
        let params = program.params(body);
        if params.iter().all(|param| read[param.index()]) {
            continue;
        }
        let kept: Vec<_> = params.iter().map(|param| read[param.index()]).collect();
        let run = &mut program.regions[body].params;
        *run = keep_run(&mut program.operands, *run, &kept);
        if let Some(id) = function {
            let f = &mut program.functions[id];
            f.params = keep_run(&mut program.signature, f.params, &kept);
            f.parameters = keep_run(&mut program.parameters, f.parameters, &kept);
        }
        masks.insert(body, kept);
    }
    if masks.is_empty() {
        return false;
    }
    // Chunk positions refer to operands before the edit.
    program.chunks.clear();
    for (body, site) in sites {
        if let Some(kept) = masks.get(&body) {
            site.cut(program, kept);
        }
    }
    true
}

/// A boundary in the caller. The analysis records its location while the loop
/// stack is known. Editing needs neither a second traversal nor a new body.
enum Site {
    Instruction(usize),
    Exit(RegionId),
}

impl Site {
    fn cut(self, program: &mut Program, kept: &[bool]) {
        let run = match self {
            Self::Instruction(at) => match &mut program.ops[at] {
                Op::Call { args, .. } | Op::Loop { initial: args, .. } => args,
                _ => unreachable!("recorded a call or a loop"),
            },
            Self::Exit(region) => {
                &mut program.regions[region]
                    .terminator
                    .as_mut()
                    .expect("recorded a tail call or a continue")
                    .values
            }
        };
        *run = keep_run(&mut program.operands, *run, kept);
    }
}

/// Returns whether a function's parameters may be changed. The entry's may not,
/// and neither may those of a function that a later tier recognizes by the
/// order of its parameters.
pub(super) fn reshapable(source: &Program, id: FunctionId) -> bool {
    let function = source.function(id);
    id != source.entry()
        && function.contract
            == super::Contract {
                effects: function.contract.effects,
                frequency: function.contract.frequency,
                ..super::Contract::default()
            }
}

struct Walk<'a> {
    source: &'a Program,
    read: Vec<bool>,
    /// Each value that is passed on, with the parameter it becomes.
    passed: Vec<(ValueId, ValueId)>,
    boundaries: Vec<(RegionId, Option<FunctionId>)>,
    sites: Vec<(RegionId, Site)>,
}

impl<'a> Walk<'a> {
    fn of(source: &'a Program) -> Self {
        let mut walk = Self {
            source,
            read: vec![false; source.values_count()],
            passed: Vec::new(),
            boundaries: Vec::new(),
            sites: Vec::new(),
        };
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            if reshapable(source, id) {
                walk.boundaries.push((body, Some(id)));
                walk.list_parts(body);
            } else {
                walk.read_all(source.params(body));
            }
            walk.region(body, None);
        }
        // Follow demand through arguments until even recursive calls agree.
        let mut changed = true;
        while changed {
            changed = false;
            for &(value, param) in &walk.passed {
                if !walk.read[value.index()] && walk.read[param.index()] {
                    walk.read[value.index()] = true;
                    changed = true;
                }
            }
        }
        walk
    }

    fn read_all(&mut self, values: &[ValueId]) {
        for value in values {
            self.read[value.index()] = true;
        }
    }

    /// Marks the start and length after each buffer parameter as read. A later
    /// tier finds them by position, so if one were removed, the parameter after
    /// it would be read in its place.
    fn list_parts(&mut self, body: RegionId) {
        let params = self.source.params(body);
        for (at, &param) in params.iter().enumerate() {
            if matches!(self.source.class(param), Class::Buffer(_)) {
                self.read_all(params.get(at + 1..params.len().min(at + 3)).unwrap_or(&[]));
            }
        }
    }

    fn pass(&mut self, args: Range, body: Option<RegionId>, site: Site) {
        let values = self.source.values(args);
        let Some(body) = body else {
            self.read_all(values);
            return;
        };
        if !values.is_empty() {
            self.sites.push((body, site));
            self.passed.extend(
                values
                    .iter()
                    .copied()
                    .zip(self.source.params(body).iter().copied()),
            );
        }
    }

    /// Records the values that `region` reads and passes on. `looping` is the
    /// body of the innermost loop around it.
    fn region(&mut self, region: RegionId, looping: Option<RegionId>) {
        let source = self.source;
        for at in source.region(region).ops.range() {
            let op = &source.ops[at];
            match *op {
                Op::Call { function, args, .. } => {
                    let target = source.function(function).body();
                    self.pass(args, target, Site::Instruction(at));
                }
                Op::Loop { initial, body } => {
                    self.boundaries.push((body, None));
                    self.list_parts(body);
                    self.pass(initial, Some(body), Site::Instruction(at));
                    self.region(body, Some(body));
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.read[condition.index()] = true;
                    self.region(then_region, looping);
                    self.region(else_region, looping);
                }
                _ => {
                    for value in source.operands(op) {
                        self.read[value.index()] = true;
                    }
                }
            }
        }
        let Some(Terminator { exit, values, .. }) = source.region(region).terminator else {
            return;
        };
        let target = match exit {
            Exit::TailCall(function) => source.function(function).body(),
            Exit::Continue => looping,
            _ => None,
        };
        self.pass(values, target, Site::Exit(region));
    }
}
