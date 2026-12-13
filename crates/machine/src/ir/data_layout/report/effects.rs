//! Follow legalized calls, including helper calls and tail calls. A runtime
//! helper is part of its caller's implementation. A call to another reported
//! function is a boundary, so we retain a witness for inherited effects.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::{self, Display, Formatter};

use super::{Op, Program, Report};
use crate::ir::natural::{CellBlocks, Library};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Effect {
    Heap,
    Host,
    Unique,
    Checked,
    Grow,
    Reserved,
    ReuseCell,
    CopyShared,
    CopyEntry,
    CopyGrowth,
    CopySlices,
}

#[derive(Debug, Default)]
pub(super) struct Summary {
    // None means local. Otherwise record one immediate callee on a path to the effect.
    effects: BTreeMap<Effect, Option<String>>,
}

impl Summary {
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
                (Reserved, "in place in reserved space"),
                (ReuseCell, "reuse cell if unshared"),
            ],
        )?;
        self.line(
            out,
            "Buffer copies",
            &[
                (CopyShared, "if shared"),
                (CopyEntry, "if shared on loop entry"),
                (CopyGrowth, "possible on growth"),
                (CopySlices, "into fresh storage"),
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
            // Listed cells can take a free block without calling the general allocator.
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

    // A fact can only go from absent to inherited to local, even in a cycle.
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
