//! The control flow graph: predecessors, functions and loops.

use barb::index::Range;

use super::code::Edge;
use super::{BlockId, Code, Terminator, VReg, successors};
use crate::{FunctionId, Register};

pub(super) struct Flow {
    /// The block that defines each value.
    definitions: Vec<Option<BlockId>>,
    pub(super) incoming: Vec<Vec<Predecessor>>,
    /// The blocks in the order that a depth-first search finishes them.
    /// Except on back edges, each block comes after its successors.
    pub(super) finished: Vec<BlockId>,
    pub(super) loops: Loops,
    /// The blocks of each function, in order.
    pub(super) functions: Vec<Vec<BlockId>>,
    /// Callees before callers. Functions that call each other are in
    /// one group, in declaration order.
    pub(super) groups: Vec<Vec<FunctionId>>,
    /// The entry blocks of each function.
    pub(super) entries: Vec<Vec<BlockId>>,
}

impl Flow {
    pub(super) fn new<R: Register>(code: &Code<R>) -> Self {
        let DepthFirst { back, finished } = depth_first(code);
        let count = code.function_count();
        let mut functions = vec![Vec::new(); count];
        let mut calls = vec![Vec::new(); count];
        let mut definitions = vec![None; code.values];
        for (id, block) in code.blocks.iter_enumerated() {
            let owner = block.owner.index();
            functions[owner].push(id);
            for &param in code.params(id) {
                definitions[param.index()] = Some(id);
            }
            for &instruction in code.instructions_in(id) {
                let inst = &code.instructions[instruction];
                if let Some(result) = inst.result {
                    definitions[result.index()] = Some(id);
                }
                if let Some(callee) = inst.calls {
                    calls[owner].push(callee);
                }
            }
            if let Terminator::Return {
                becomes: Some(next),
                ..
            } = block.terminator
            {
                calls[owner].push(next);
            }
        }
        let incoming = predecessors(code, &back);
        Self {
            definitions,
            finished,
            loops: Loops::new(code, &incoming, &back),
            functions,
            groups: barb::rounds(&calls),
            entries: function_entries(code, count),
            incoming,
        }
    }

    /// The block that defines `value`.
    ///
    /// # Panics
    ///
    /// Panics if nothing defines `value`.
    pub(super) fn definition(&self, value: VReg) -> BlockId {
        self.definitions[value.index()].expect("a live value is defined")
    }

    /// Whether `block` defines `value`, as a parameter or as a result.
    pub(super) fn is_written_in(&self, value: VReg, block: BlockId) -> bool {
        self.definitions[value.index()] == Some(block)
    }

    /// Whether `value`, which must be live at the start of `block`, is one of
    /// its parameters. [`Liveness`](super::Liveness) rejects code that reads
    /// a result before it is defined, so any other value defined in `block`
    /// isn't live there.
    pub(super) fn is_param_of(&self, value: VReg, block: BlockId) -> bool {
        self.is_written_in(value, block)
    }

    pub(super) fn live_out<R: Register>(&self, code: &Code<R>) -> Vec<Vec<VReg>> {
        let reads = code.blocks.ids().flat_map(|id| {
            let instructions = code
                .instructions_in(id)
                .iter()
                .flat_map(|&inst| code.reads(&code.instructions[inst]).iter().copied());
            instructions
                .chain(code.read_at_end(id))
                .map(move |value| (id, value))
        });
        live_out(&self.definitions, &self.incoming, |edge| edge.from, reads)
    }
}

/// The values that are live at the end of each block, in order. Both
/// instruction selection and allocation use this on single-definition code.
///
/// Link uses outside the defining block in one shared list arena. Visit
/// values in order, so the last value in a block's list shows whether
/// the block has been visited for the current value.
///
/// # Panics
/// If a block or value is outside the supplied tables.
pub fn live_out<E>(
    definitions: &[Option<BlockId>],
    incoming: &[Vec<E>],
    predecessor: impl Fn(&E) -> BlockId,
    reads: impl Iterator<Item = (BlockId, VReg)>,
) -> Vec<Vec<VReg>> {
    let mut heads = vec![usize::MAX; definitions.len()];
    let mut uses: Vec<(BlockId, usize)> = Vec::new();
    for (id, value) in reads {
        let head = &mut heads[value.index()];
        if definitions[value.index()] != Some(id)
            && uses.get(*head).is_none_or(|&(last, _)| last != id)
        {
            uses.push((id, *head));
            *head = uses.len() - 1;
        }
    }
    let mut out = vec![Vec::new(); incoming.len()];
    let mut pending = Vec::new();
    for (at, mut head) in heads.into_iter().enumerate() {
        let value = VReg::at(at);
        while let Some(&(block, next)) = uses.get(head) {
            pending.push(block);
            head = next;
        }
        while let Some(id) = pending.pop() {
            for edge in &incoming[id.index()] {
                let from = predecessor(edge);
                let values = &mut out[from.index()];
                if values.last() == Some(&value) {
                    continue;
                }
                values.push(value);
                if definitions[at] != Some(from) {
                    pending.push(from);
                }
            }
        }
    }
    out
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Predecessor {
    pub(super) from: BlockId,
    pub(super) args: Range,
    /// Whether this is a back edge.
    pub(super) closes_loop: bool,
}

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

fn function_entries<R: Register>(code: &Code<R>, count: usize) -> Vec<Vec<BlockId>> {
    let mut entries = vec![Vec::new(); count];
    for function in &code.functions {
        entries[function.source.index()].push(function.entry);
    }
    entries
}

/// The natural loops. A loop contains its head and every block on a path from
/// the head to a back edge.
pub(super) struct Loops {
    /// The numbers of the loops that contain each block.
    around: Vec<Vec<usize>>,
    /// The number of the loop that each block is the head of.
    headed: Vec<Option<usize>>,
}

impl Loops {
    fn new<R: Register>(code: &Code<R>, incoming: &[Vec<Predecessor>], back: &[[bool; 2]]) -> Self {
        let mut around: Vec<Vec<usize>> = vec![Vec::new(); code.blocks.len()];
        // All back edges to one head belong to the same loop. A function that
        // calls itself in tail position from several arms has one back edge
        // for each.
        let mut numbers: Vec<Option<usize>> = vec![None; code.blocks.len()];
        let mut loops = 0;
        let mut pending = Vec::new();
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
                pending.push(id);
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
            headed: numbers,
        }
    }

    pub(super) fn is_head(&self, block: BlockId) -> bool {
        self.headed[block.index()].is_some()
    }

    /// Whether the loop that starts at `head` contains `block`.
    pub(super) fn contains(&self, head: BlockId, block: BlockId) -> bool {
        self.headed[head.index()].is_some_and(|number| self.around[block.index()].contains(&number))
    }

    pub(super) fn is_in_loop(&self, block: BlockId) -> bool {
        !self.around[block.index()].is_empty()
    }

    /// The number of loops that an edge from `from` to `target` exits.
    pub(super) fn left(&self, from: BlockId, target: BlockId) -> usize {
        let around = &self.around[target.index()];
        (self.around[from.index()].iter())
            .filter(|found| !around.contains(found))
            .count()
    }

    /// Whether some loop contains `block` but not `outside`.
    pub(super) fn is_in_deeper_loop(&self, block: BlockId, outside: BlockId) -> bool {
        self.left(block, outside) > 0
    }
}

struct DepthFirst {
    /// Whether each edge of each block is a back edge. Comparing block
    /// numbers wouldn't tell, because the block after a branch can have a
    /// lower number than the arms.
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
    let mut stack = Vec::new();
    for root in roots {
        if seen[root.index()] == Seen::Not {
            depth_first_from(code, root, &mut seen, &mut traversal, &mut stack);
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
    stack: &mut Vec<Visit>,
) {
    seen[root.index()] = Seen::Within;
    stack.push(Visit {
        block: root,
        edge: 0,
    });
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
