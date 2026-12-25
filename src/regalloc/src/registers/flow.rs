//! The graph of blocks: its edges, functions and loops.

use barb::index::Range;

use super::code::Edge;
use super::{BlockId, Code, VReg, successors};
use crate::Register;

pub(super) struct Flow {
    /// The block each value is defined in.
    definitions: Vec<Option<BlockId>>,
    pub(super) incoming: Vec<Vec<Predecessor>>,
    /// Each block comes after every successor it reaches by an edge that does
    /// not close a loop.
    pub(super) finished: Vec<BlockId>,
    pub(super) loops: Loops,
    /// Each function's blocks, in order.
    pub(super) functions: Vec<Vec<BlockId>>,
    /// The blocks each function is entered at.
    pub(super) entries: Vec<Vec<BlockId>>,
}

impl Flow {
    pub(super) fn new<R: Register>(code: &Code<R>) -> Self {
        let DepthFirst { back, finished } = depth_first(code);
        let incoming = predecessors(code, &back);
        Self {
            definitions: definition_blocks(code),
            finished,
            loops: Loops::new(code, &incoming, &back),
            functions: function_blocks(code),
            entries: function_entries(code),
            incoming,
        }
    }

    /// The block `value`, which is live somewhere, is defined in.
    pub(super) fn definition(&self, value: VReg) -> BlockId {
        self.definitions[value.index()].expect("a live value is defined")
    }

    /// Whether `block` writes `value`, as a parameter or a result.
    pub(super) fn is_written_in(&self, value: VReg, block: BlockId) -> bool {
        self.definitions[value.index()] == Some(block)
    }

    /// Whether `value`, live as `block` starts, is one of its parameters.
    /// Liveness has rejected code that reads a result before it is written.
    pub(super) fn is_param_of(&self, value: VReg, block: BlockId) -> bool {
        self.is_written_in(value, block)
    }

    /// Walk back from each use outside its defining block. Visiting values
    /// in order keeps each list sorted and makes its last value the visit mark.
    pub(super) fn live_out<R: Register>(&self, code: &Code<R>) -> Vec<Vec<VReg>> {
        let mut uses = vec![Vec::new(); code.values];
        for id in code.blocks.ids() {
            let mut read = |value: VReg| {
                let uses = &mut uses[value.index()];
                if self.definitions[value.index()] != Some(id) && uses.last() != Some(&id) {
                    uses.push(id);
                }
            };
            for &instruction in code.instructions_in(id) {
                code.reads(&code.instructions[instruction])
                    .iter()
                    .copied()
                    .for_each(&mut read);
            }
            code.read_at_end(id).for_each(read);
        }
        let mut out = vec![Vec::new(); code.blocks.len()];
        for (at, mut pending) in uses.into_iter().enumerate() {
            let value = VReg::at(at);
            while let Some(id) = pending.pop() {
                for edge in &self.incoming[id.index()] {
                    let values = &mut out[edge.from.index()];
                    if values.last() == Some(&value) {
                        continue;
                    }
                    values.push(value);
                    if self.definitions[at] != Some(edge.from) {
                        pending.push(edge.from);
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Predecessor {
    pub(super) from: BlockId,
    pub(super) args: Range,
    /// Whether the block it leads to leads back to `from`.
    pub(super) closes_loop: bool,
}

fn definition_blocks<R: Register>(code: &Code<R>) -> Vec<Option<BlockId>> {
    let mut definitions = vec![None; code.values];
    for id in code.blocks.ids() {
        for &param in code.params(id) {
            definitions[param.index()] = Some(id);
        }
        for &instruction in code.instructions_in(id) {
            if let Some(result) = code.instructions[instruction].result {
                definitions[result.index()] = Some(id);
            }
        }
    }
    definitions
}

/// `back` says which edges of each block close a loop.
fn predecessors<R: Register>(code: &Code<R>, back: &[[bool; 2]]) -> Vec<Vec<Predecessor>> {
    let mut found = vec![Vec::new(); code.blocks.len()];
    for (from, block) in code.blocks.iter_enumerated() {
        let edges = block.terminator.edges().zip(back[from.index()]);
        for (Edge { target, args }, closes_loop) in edges {
            found[target.index()].push(Predecessor {
                from,
                args,
                closes_loop,
            });
        }
    }
    found
}

fn function_blocks<R: Register>(code: &Code<R>) -> Vec<Vec<BlockId>> {
    let mut blocks = vec![Vec::new(); code.function_count()];
    for (id, block) in code.blocks.iter_enumerated() {
        blocks[block.owner.index()].push(id);
    }
    blocks
}

fn function_entries<R: Register>(code: &Code<R>) -> Vec<Vec<BlockId>> {
    let mut entries = vec![Vec::new(); code.function_count()];
    for function in &code.functions {
        entries[function.source.index()].push(function.entry);
    }
    entries
}

/// A loop is all the blocks on a path from its head to an edge back to it.
pub(super) struct Loops {
    /// The loops each block is in, by number.
    around: Vec<Vec<usize>>,
    heads: Vec<bool>,
}

impl Loops {
    /// `back` says which edges of each block close a loop.
    fn new<R: Register>(code: &Code<R>, incoming: &[Vec<Predecessor>], back: &[[bool; 2]]) -> Self {
        let mut around: Vec<Vec<usize>> = vec![Vec::new(); code.blocks.len()];
        // Every edge back to the same head closes the same loop. A tail call
        // taken on several arms gives one such edge from each arm.
        let mut numbers: Vec<Option<usize>> = vec![None; code.blocks.len()];
        let mut loops = 0;
        for (id, block) in code.blocks.iter_enumerated() {
            for (head, &closes_loop) in successors(block.terminator)
                .into_iter()
                .zip(&back[id.index()])
            {
                let Some(head) = head.filter(|_| closes_loop) else {
                    continue;
                };
                let number = *numbers[head.index()].get_or_insert_with(|| {
                    around[head.index()].push(loops);
                    loops += 1;
                    loops - 1
                });
                let mut pending = vec![id];
                while let Some(member) = pending.pop() {
                    if !around[member.index()].contains(&number) {
                        around[member.index()].push(number);
                        pending.extend(incoming[member.index()].iter().map(|edge| edge.from));
                    }
                }
            }
        }
        Self {
            around,
            heads: numbers.iter().map(Option::is_some).collect(),
        }
    }

    pub(super) fn is_head(&self, block: BlockId) -> bool {
        self.heads[block.index()]
    }

    pub(super) fn is_in_loop(&self, block: BlockId) -> bool {
        !self.around[block.index()].is_empty()
    }

    /// How many loops an edge from `from` to `target` leaves.
    pub(super) fn left(&self, from: BlockId, target: BlockId) -> usize {
        let around = &self.around[target.index()];
        (self.around[from.index()].iter())
            .filter(|found| !around.contains(found))
            .count()
    }

    /// Whether `block` is in a loop that `outside` is not in.
    pub(super) fn is_in_deeper_loop(&self, block: BlockId, outside: BlockId) -> bool {
        self.left(block, outside) > 0
    }
}

struct DepthFirst {
    /// Block order does not show back edges, because a branch's join may be
    /// created before its arms.
    back: Vec<[bool; 2]>,
    finished: Vec<BlockId>,
}

fn depth_first<R: Register>(code: &Code<R>) -> DepthFirst {
    let count = code.blocks.len();
    let mut seen = vec![Seen::Not; count];
    let mut traversal = DepthFirst {
        back: vec![[false; 2]; count],
        finished: Vec::with_capacity(count),
    };
    let roots = code
        .functions
        .iter()
        .map(|function| function.entry)
        .chain((0..count).map(BlockId::at));
    for root in roots {
        if seen[root.index()] == Seen::Not {
            depth_first_from(code, root, &mut seen, &mut traversal);
        }
    }
    traversal
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    Not,
    Within,
    Finished,
}

fn depth_first_from<R: Register>(
    code: &Code<R>,
    root: BlockId,
    seen: &mut [Seen],
    traversal: &mut DepthFirst,
) {
    seen[root.index()] = Seen::Within;
    let mut stack = vec![Visit {
        block: root,
        edge: 0,
    }];
    while let Some(top) = stack.last_mut() {
        let Visit { block: at, edge } = *top;
        if edge == 2 {
            seen[at.index()] = Seen::Finished;
            traversal.finished.push(at);
            stack.pop();
            continue;
        }
        top.edge += 1;
        let Some(target) = successors(code.blocks[at].terminator)[edge] else {
            continue;
        };
        match seen[target.index()] {
            Seen::Not => {
                seen[target.index()] = Seen::Within;
                stack.push(Visit {
                    block: target,
                    edge: 0,
                });
            }
            Seen::Within => traversal.back[at.index()][edge] = true,
            Seen::Finished => {}
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Visit {
    block: BlockId,
    edge: usize,
}
