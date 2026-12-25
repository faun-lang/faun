//! Finds the effects of each reported function by following its calls, after
//! legalization.
//!
//! The effects of a runtime helper count as effects of its caller. If an effect
//! comes from a call to another reported function, the report names that
//! function.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::{self, Display, Formatter};

use super::{Op, Program, Report};
use crate::ir::natural::{CellBlocks, Library};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Effect {
    Heap,
    Host,
    Unique,
    Checked,
    Grow,
    Reserved,
    ReuseCell,
    CopyShared,
    CopyEntry,
    CopyReserve,
    CopyGrowth,
    CopySlices,
    CopyText,
    CopyElements,
}

#[derive(Debug, Default)]
pub(super) struct Summary {
    // The value is `None` if the function has the effect itself. Otherwise it
    // is the name of the first reported function on a path to the effect.
    effects: BTreeMap<Effect, Option<String>>,
}

impl Summary {
    pub(super) fn contains(&self, effect: Effect) -> bool {
        self.effects.contains_key(&effect)
    }

    pub(super) fn note(&mut self, effect: Effect) {
        self.effects.insert(effect, None);
    }
}

impl Display for Summary {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        use Effect::{
            Checked, CopyEntry, CopyGrowth, CopyShared, CopySlices, Grow, Heap, Host, Reserved,
            ReuseCell, Unique,
        };
        if matches!(self.effects.get(&Host), Some(None)) {
            return writeln!(out, "  Memory: host effects unknown");
        }
        self.line(out, "Faun heap allocation", &[(Heap, "possible")])?;
        self.line(
            out,
            "Mutation",
            &[
                (Unique, "in place on unique buffer"),
                (Checked, "in place if unique"),
                (Grow, "reuse buffer if unique with room"),
                (Reserved, "writes to reserved capacity"),
                (ReuseCell, "reuse cell if unshared"),
            ],
        )?;
        self.line(
            out,
            "Buffer copies",
            &[
                (CopyShared, "if shared"),
                (CopyEntry, "if shared on loop entry"),
                (Effect::CopyReserve, "if reservation needs new storage"),
                (CopyGrowth, "possible on growth"),
                (CopySlices, "into fresh storage"),
                (Effect::CopyText, "from stored text"),
                (Effect::CopyElements, "may copy joined elements"),
            ],
        )?;
        if let Some(Some(name)) = self.effects.get(&Host) {
            writeln!(out, "  Host effects: unknown via {name}")?;
        }
        Ok(())
    }
}

impl Summary {
    fn line(&self, out: &mut Formatter<'_>, label: &str, kinds: &[(Effect, &str)]) -> fmt::Result {
        write!(out, "  {label}: ")?;
        let mut separator = "";
        for &(kind, description) in kinds {
            let Some(via) = self.effects.get(&kind) else {
                continue;
            };
            write!(out, "{separator}{description}")?;
            if let Some(name) = via {
                write!(out, " via {name}")?;
            }
            separator = ", ";
        }
        if separator.is_empty() {
            write!(out, "none")?;
        }
        writeln!(out)
    }
}

impl Report {
    pub(in crate::ir) fn summarize(&mut self, program: &Program, library: Option<&Library>) {
        let mut graph = Calls::of(program, self.functions.len());
        for (id, function) in self.functions.iter().enumerate() {
            for &effect in function.summary.effects.keys() {
                graph.seed(id, effect);
            }
        }
        if let Some(library) = library {
            if let Some(alloc) = library.heap_entry {
                graph.seed(alloc.index(), Effect::Heap);
            }
            // This routine can take a cell from a free list without calling the
            // general allocator, so it needs the effect itself.
            if let Some(CellBlocks::Listed(alloc)) = library.shared_cell {
                graph.seed(alloc.index(), Effect::Heap);
            }
        }
        graph.propagate();
        for (function, effects) in self.functions.iter_mut().zip(graph.effects) {
            for (effect, via) in effects {
                let name = via.map(|at| {
                    let name = program.name(program.functions()[at].name);
                    name.strip_prefix("start ").unwrap_or(name).to_owned()
                });
                function.summary.effects.insert(effect, name);
            }
        }
    }
}

struct Calls {
    boundary: usize,
    callers: Vec<Vec<usize>>,
    effects: Vec<BTreeMap<Effect, Option<usize>>>,
    pending: VecDeque<(usize, Effect)>,
}

impl Calls {
    fn of(program: &Program, boundary: usize) -> Self {
        let count = program.functions().len();
        let mut graph = Self {
            boundary,
            callers: vec![Vec::new(); count],
            effects: vec![BTreeMap::new(); count],
            pending: VecDeque::new(),
        };
        for (id, function) in program.functions().iter().enumerate() {
            let Some(body) = function.body() else {
                if id < boundary {
                    graph.seed(id, Effect::Host);
                }
                continue;
            };
            let calls = program.every(body).filter_map(|op| match *op {
                Op::Call { function, .. } => Some(function),
                _ => None,
            });
            for callee in calls.chain(program.tail_calls_within(body)) {
                graph.callers[callee.index()].push(id);
            }
        }
        graph
    }

    fn seed(&mut self, id: usize, effect: Effect) {
        self.effects[id].insert(effect, None);
        self.pending.push_back((id, effect));
    }

    // An effect can only go from absent to inherited to local, so this ends
    // even if functions call each other in a cycle.
    fn propagate(&mut self) {
        while let Some((id, effect)) = self.pending.pop_front() {
            let via = if id < self.boundary {
                Some(id)
            } else {
                self.effects[id][&effect]
            };
            for &caller in &self.callers[id] {
                if let Some(known) = self.effects[caller].get(&effect)
                    && (known.is_none() || via.is_some())
                {
                    continue;
                }
                self.effects[caller].insert(effect, via);
                self.pending.push_back((caller, effect));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Calls, Effect, Report};
    use crate::ir::{Class, Program, Returns};

    #[test]
    fn follows_mutual_recursion_and_nested_tail_calls() {
        let (mut program, entry) = Program::new("entry");
        let left = program.declare("left", &[], &[Class::Word]);
        let right = program.declare("right", &[], &[Class::Word]);
        let leaf = program.declare("leaf", &[], &[Class::Word]);
        program.define(entry, |b, _| b.tail_call(left, &[]));
        program.define(left, |b, _| {
            let result = b.call(right, &[]);
            b.ret(&result);
        });
        program.define(right, |b, _| {
            let flag = b.constant(Class::Word, 1);
            b.if_(
                flag,
                &[],
                |b| b.tail_call(left, &[]),
                |b| b.tail_call(leaf, &[]),
            );
            b.tail_call(left, &[]);
        });
        program.define(leaf, |b, _| {
            let value = b.constant(Class::Word, 0);
            b.ret(&[value]);
        });
        let mut graph = Calls::of(&program, program.functions().len());
        graph.seed(leaf.index(), Effect::Checked);
        graph.propagate();
        assert_eq!(
            graph.effects[entry.index()][&Effect::Checked],
            Some(left.index())
        );
        assert_eq!(
            graph.effects[right.index()][&Effect::Checked],
            Some(leaf.index())
        );
        assert!(!graph.effects[left.index()].contains_key(&Effect::Heap));
        assert_eq!(graph.effects[leaf.index()][&Effect::Checked], None);
    }

    #[test]
    fn helper_allocation_is_local_and_unrelated_calls_stay_clean() {
        let (mut program, entry) = Program::new("entry");
        let reader = program.declare("reader", &[], &[]);
        let helper = program.declare("helper", &[], &[]);
        let allocator = program.declare("allocator", &[], &[]);
        program.define(entry, |b, _| {
            b.call(reader, &[]);
            b.call(helper, &[]);
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        program.define(reader, |b, _| b.ret(&[]));
        program.define(helper, |b, _| b.tail_call(allocator, &[]));
        program.define(allocator, |b, _| b.ret(&[]));
        let mut graph = Calls::of(&program, helper.index());
        graph.seed(allocator.index(), Effect::Heap);
        graph.propagate();
        assert_eq!(graph.effects[entry.index()][&Effect::Heap], None);
        assert!(graph.effects[reader.index()].is_empty());
    }

    #[test]
    fn scalar_only_programs_keep_external_effects_unknown() {
        let (mut program, entry) = Program::new("entry");
        let host = program.external("host", &[], Returns::Values(&[Class::Word]));
        program.define(entry, |b, _| b.tail_call(host, &[]));
        let mut report = Report::default();
        report.contracts(&program);
        report.summarize(&program, None);
        let output = report.to_string();
        assert!(output.contains("Faun heap allocation: none"), "{output}");
        assert!(
            output.contains("Host effects: unknown via host"),
            "{output}"
        );
    }
}
