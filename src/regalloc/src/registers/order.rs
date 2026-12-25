use super::*;

pub(super) fn heavy_blocks<R: Register>(code: &Code<R>) -> Vec<bool> {
    let file = RegSet::of(&code.registers);
    let half = file.len() / 2;
    let overwrites_most = |id: &InstId| {
        let clobbers = code.instructions[*id].clobbers;
        clobbers.intersection(file).len() > half
    };
    (code.blocks.iter_enumerated())
        .map(|(id, block)| {
            code.deferred.get(id.index()).copied().unwrap_or(false)
                || code.order[block.instructions.range()]
                    .iter()
                    .any(overwrites_most)
        })
        .collect()
}

/// A block allocated before all its predecessors makes each of them move
/// values to match it. One allocated after only heavy predecessors makes the
/// light edge move back what they moved out around their calls.
pub(super) fn allocation_order(liveness: &Liveness, flow: &Flow, heavy: &[bool]) -> Vec<usize> {
    let count = liveness.blocks.len();
    let mut position = vec![usize::MAX; flow.incoming.len()];
    for (at, layout) in liveness.blocks.iter().enumerate() {
        position[layout.block.index()] = at;
    }
    let mut order = Ordering {
        liveness,
        predecessors: &flow.incoming,
        successors: &flow.forward,
        heavy,
        position,
        done: vec![false; count],
        deferred: vec![Vec::new(); count],
        deferred_for_light: vec![false; count],
        released: vec![false; count],
        marks: Marks {
            seen: vec![0; flow.forward.len()],
            search: 0,
        },
        order: Vec::with_capacity(count),
    };
    for next in 0..count {
        order.take(next);
    }
    while let Some(at) = order.release_next() {
        order.take(at);
    }
    let Ordering {
        done, mut order, ..
    } = order;
    order.extend((0..count).filter(|&at| !done[at]));
    order
}

/// Blocks are indexed by position.
pub(super) struct Ordering<'a> {
    pub(super) liveness: &'a Liveness,
    pub(super) predecessors: &'a [Vec<Predecessor>],
    pub(super) successors: &'a [[Option<BlockId>; 2]],
    pub(super) heavy: &'a [bool],
    /// Indexed by block.
    pub(super) position: Vec<usize>,
    pub(super) done: Vec<bool>,
    pub(super) deferred: Vec<Vec<usize>>,
    pub(super) deferred_for_light: Vec<bool>,
    pub(super) released: Vec<bool>,
    pub(super) marks: Marks,
    pub(super) order: Vec<usize>,
}

#[derive(Debug)]
pub(super) struct Marks {
    pub(super) seen: Vec<u32>,
    pub(super) search: u32,
}

impl Ordering<'_> {
    pub(super) fn take(&mut self, start: usize) {
        let mut ready = std::collections::BinaryHeap::from([std::cmp::Reverse(start)]);
        while let Some(std::cmp::Reverse(at)) = ready.pop() {
            if self.done[at] {
                continue;
            }
            let pending = self.pending_predecessors(at);
            if !pending.is_empty() {
                self.deferred_for_light[at] |= self.has_done_predecessor(at);
                for from in pending {
                    self.deferred[from].push(at);
                }
                continue;
            }
            self.done[at] = true;
            self.order.push(at);
            ready.extend(
                std::mem::take(&mut self.deferred[at])
                    .into_iter()
                    .map(std::cmp::Reverse),
            );
        }
    }

    pub(super) fn predecessors_of(&self, at: usize) -> &[Predecessor] {
        &self.predecessors[self.liveness.blocks[at].block.index()]
    }

    pub(super) fn is_done(&self, block: BlockId) -> bool {
        self.done[self.position[block.index()]]
    }

    pub(super) fn is_heavy(&self, block: BlockId) -> bool {
        self.heavy.get(block.index()).copied().unwrap_or(false)
    }

    pub(super) fn has_done_predecessor(&self, at: usize) -> bool {
        self.predecessors_of(at)
            .iter()
            .any(|predecessor| self.is_done(predecessor.from))
    }

    pub(super) fn pending_predecessors(&mut self, at: usize) -> Vec<usize> {
        if !self.has_done_predecessor(at) {
            let predecessors = self.predecessors_of(at);
            return predecessors
                .iter()
                .map(|predecessor| self.position[predecessor.from.index()])
                .collect();
        }
        let predecessors = self.predecessors_of(at);
        if self.released[at]
            || predecessors.iter().any(|predecessor| {
                self.is_done(predecessor.from) && !self.is_heavy(predecessor.from)
            })
        {
            return Vec::new();
        }
        let often: Vec<_> = predecessors
            .iter()
            .filter(|predecessor| {
                !self.is_heavy(predecessor.from) && !self.is_done(predecessor.from)
            })
            .map(|predecessor| predecessor.from)
            .collect();
        if often.is_empty() {
            return Vec::new();
        }
        reach_from(
            self.liveness.blocks[at].block,
            self.successors,
            &mut self.marks,
        );
        let Marks { seen, search } = &self.marks;
        often
            .into_iter()
            .filter(|from| seen[from.index()] != *search)
            .map(|from| self.position[from.index()])
            .collect()
    }

    pub(super) fn release_next(&mut self) -> Option<usize> {
        let at = (0..self.done.len()).find(|&at| {
            !self.done[at]
                && self.deferred_for_light[at]
                && !self.released[at]
                && self.has_done_predecessor(at)
        })?;
        self.released[at] = true;
        Some(at)
    }
}

pub(super) fn reach_from(block: BlockId, successors: &[[Option<BlockId>; 2]], marks: &mut Marks) {
    let Marks { seen, search } = marks;
    *search += 1;
    let mut stack: Vec<_> = successors[block.index()].into_iter().flatten().collect();
    while let Some(next) = stack.pop() {
        if seen[next.index()] == *search {
            continue;
        }
        seen[next.index()] = *search;
        stack.extend(successors[next.index()].into_iter().flatten());
    }
}
