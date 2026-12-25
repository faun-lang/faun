//! Finds which buffers are unshared whenever they are passed to a function or
//! returned from it.
//!
//! Every owned parameter and every result is first assumed to be unshared. If a
//! call or a return may pass a shared buffer, the assumption is dropped, and
//! the functions that relied on it are checked again. Each assumption is
//! dropped at most once.

use std::collections::VecDeque;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Carried, Fresh, Site, Transfer, Walk};
use crate::ir::{Class, FunctionId, Op, ValueId};

/// The index of a parameter or a result of a function.
type Position = (FunctionId, usize);

/// The arguments and results that a function may pass or return shared.
struct Shared {
    arguments: Vec<Position>,
    results: Vec<Position>,
}

enum Caller {
    Call {
        walk: usize,
        results: Vec<ValueId>,
    },
    /// A tail call. This function returns whatever the callee returns.
    Tail(FunctionId),
}

/// Removes from each walk's `unshared` the values that some call or return may
/// pass shared. Returns the results that may be shared.
pub(super) fn settle(walks: &mut [Walk<'_>]) -> HashSet<Position> {
    let numbered = walks.iter().enumerate();
    let walk_of: HashMap<_, _> = numbered.map(|(at, walk)| (walk.function, at)).collect();
    let callers = callers(walks);
    let mut shared_results: HashSet<Position> = HashSet::default();
    let mut pending: VecDeque<usize> = (0..walks.len()).collect();
    let mut is_pending = vec![true; walks.len()];
    while let Some(at) = pending.pop_front() {
        is_pending[at] = false;
        let Shared {
            arguments,
            mut results,
        } = walks[at].shared();
        let mut lost: Vec<(usize, ValueId)> = arguments
            .into_iter()
            .filter_map(|(function, place)| {
                let &callee = walk_of.get(&function)?;
                Some((callee, walks[callee].params()[place]))
            })
            .collect();
        while let Some((function, place)) = results.pop() {
            if !shared_results.insert((function, place)) {
                continue;
            }
            for caller in callers.get(&function).into_iter().flatten() {
                match caller {
                    Caller::Call { walk, results } => lost.push((*walk, results[place])),
                    Caller::Tail(caller) => results.push((*caller, place)),
                }
            }
        }
        for (walk, value) in lost {
            if walks[walk].unshared.remove(&value) && !is_pending[walk] {
                is_pending[walk] = true;
                pending.push_back(walk);
            }
        }
    }
    shared_results
}

fn callers(walks: &[Walk<'_>]) -> HashMap<FunctionId, Vec<Caller>> {
    let mut callers: HashMap<FunctionId, Vec<Caller>> = HashMap::default();
    for (at, walk) in walks.iter().enumerate() {
        for instruction in &walk.ops {
            if let Op::Call { function, .. } = instruction.op {
                let results = instruction.results.clone();
                let caller = Caller::Call { walk: at, results };
                callers.entry(function).or_default().push(caller);
            }
        }
        for &(function, _) in &walk.tail_calls {
            let caller = Caller::Tail(walk.function);
            callers.entry(function).or_default().push(caller);
        }
    }
    callers
}

impl Walk<'_> {
    pub(super) fn assume_unshared(&mut self) {
        let source = self.source;
        let is_buffer = |value: &ValueId| matches!(source.class(*value), Class::Buffer(_));
        if self.function != source.entry() {
            let params = self.params().iter().zip(&self.owned[self.function.index()]);
            let owned = params.filter(|&(_, &owned)| owned).map(|(&param, _)| param);
            self.unshared.extend(owned.filter(is_buffer));
        }
        for instruction in &self.ops {
            if let Op::Call { function, .. } = instruction.op
                && source.function(function).body().is_some()
            {
                let results = instruction.results.iter().copied();
                self.unshared.extend(results.filter(is_buffer));
            }
        }
    }

    fn shared(&self) -> Shared {
        let source = self.source;
        // A loop whose buffer would have to be copied on entry may be left as
        // it is. Only a buffer that is unshared without a copy counts here.
        let carried = self.settled(self.loop_buffers().collect(), |_| false);
        let mut known = Fresh::default();
        let mut shared = |function: FunctionId, values: &[ValueId], site: Site| {
            self.shared_places(values, site, &carried, &mut known)
                .into_iter()
                .map(|place| (function, place))
                .collect::<Vec<Position>>()
        };
        let mut arguments = Vec::new();
        for instruction in &self.ops {
            if let Op::Call { function, args, .. } = instruction.op {
                arguments.extend(shared(function, source.values(args), instruction.site));
            }
        }
        for (function, Transfer { values, site }) in &self.tail_calls {
            arguments.extend(shared(*function, values, *site));
        }
        let results = self
            .returns
            .iter()
            .flat_map(|Transfer { values, site }| shared(self.function, values, *site))
            .collect();
        Shared { arguments, results }
    }

    fn shared_places(
        &self,
        values: &[ValueId],
        site: Site,
        carried: &Carried,
        known: &mut Fresh,
    ) -> Vec<usize> {
        let is_buffer = |value: ValueId| matches!(self.source.class(value), Class::Buffer(_));
        values
            .iter()
            .enumerate()
            .filter(|&(_, &value)| is_buffer(value) && !self.passes(value, site, carried, known))
            .map(|(place, _)| place)
            .collect()
    }
}
