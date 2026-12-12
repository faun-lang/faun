//! The registers each call destroys, from what its callee may write.
//!
//! The whole program is allocated at once, so a call need not assume that its
//! callee writes every register the convention lets it. Before allocation,
//! each function called from outside a recursive cycle is given a file: the
//! registers it saves for its callers, those its instructions name, and of
//! the others only the kinds its values may take; a leaf takes only as many
//! as it holds values at once. A call to it then destroys that file, what
//! its instructions overwrite, and what its own callees destroy. Callees come first, so one pass over the call graph decides every
//! call. A call within a cycle keeps the convention's set. After allocation,
//! [`Files::check`] confirms that each function wrote only its file.

use super::{Code, Constraint, InstId, Liveness, RegSet, Register, Terminator};
use crate::FunctionId;

/// What the allocator needs to give each call what its callee destroys.
#[derive(Clone, Debug)]
pub struct Calls {
    /// Each call of a function of the program.
    pub sites: Vec<CallSite>,
    /// What a function may write without saving it for its caller.
    pub unsaved: RegSet,
    /// What every call destroys whatever its callee: the return address,
    /// and any register the target writes outside the allocation.
    pub always: RegSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallSite {
    pub instruction: InstId,
    pub callee: FunctionId,
}

/// Spare registers beyond the most values a leaf holds at once, so that a
/// value kept apart from a clobber still finds one.
const SPARE: usize = 2;

/// How many of the registers its callers do not save a function may take.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Room {
    /// As many as it holds values at once: a leaf's few registers are what
    /// make calls to it cheap.
    Needed,
    /// Every one of each kind its values may take. Narrowing a function that
    /// calls others too made the tally probes run 3.5% more instructions.
    Every,
}

/// The registers each function may hold values in, by function.
pub(super) struct Files {
    files: Vec<RegSet>,
    clobbers: Vec<RegSet>,
}

impl Files {
    /// Every register for every function, as the convention gives.
    pub(super) const fn whole() -> Self {
        Self {
            files: Vec::new(),
            clobbers: Vec::new(),
        }
    }

    /// Only the clobber mask can change when we narrow a call.
    pub(super) fn instruction<R: Register>(&self, code: &Code<R>, id: InstId) -> super::Inst {
        let mut inst = code.instructions[id];
        if let Some(&mask) = self.clobbers.get(id.index()) {
            inst.clobbers = mask;
        }
        inst
    }

    pub(super) fn of(&self, function: FunctionId) -> RegSet {
        self.files
            .get(function.index())
            .copied()
            .unwrap_or(RegSet(u64::MAX))
    }

    /// Whether every function held values only in its own file.
    pub(super) fn check(
        &self,
        liveness: &Liveness,
        occupied: impl Fn(super::Point) -> RegSet,
        owner: impl Fn(super::BlockId) -> FunctionId,
    ) -> bool {
        liveness.blocks.iter().all(|layout| {
            let file = self.of(owner(layout.block));
            (layout.entry.index()..=layout.terminator.index()).all(|at| {
                let point = super::Point::at(at).expect("a point");
                occupied(point).0 & !file.0 == 0
            })
        })
    }
}

/// Compute each function's register file and what each call destroys.
pub(super) fn narrow<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    calls: &Calls,
    homes: &[RegSet],
) -> Files {
    let graph = Graph::of(code, calls);
    let parts = Parts::of(code, liveness);

    let mut files = Files {
        clobbers: code.instructions.iter().map(|inst| inst.clobbers).collect(),
        files: vec![RegSet(u64::MAX); super::function_count(code)],
    };
    let mut destroyed = vec![RegSet::EMPTY; super::function_count(code)];
    for component in graph.components() {
        let recursive = graph.is_recursive(&component);
        for &function in &component {
            if !recursive && graph.is_called(function) {
                let part = parts.part(function);
                let room = graph.room(function);
                files.files[function.index()] =
                    file(code, liveness, homes, part, calls.unsaved, room);
            }
        }
        for &function in &component {
            for site in graph.sites(function) {
                if !component.contains(&site.callee) {
                    let callee = destroyed[site.callee.index()].union(calls.always);
                    let clobbers = &mut files.clobbers[site.instruction.index()];
                    *clobbers = RegSet(clobbers.0 & callee.0);
                }
            }
        }
        let written = component.iter().fold(calls.always, |written, &function| {
            written
                .union(graph.destroyed_by_tails(function, &destroyed))
                .union(RegSet(files.of(function).0 & calls.unsaved.0))
                .union(overwritten(code, parts.part(function), &files))
        });
        for &function in &component {
            destroyed[function.index()] = written;
        }
    }
    files
}

/// Each function's blocks, and where liveness lays each out.
struct Parts {
    parts: Vec<Part>,
}

#[derive(Clone, Default)]
struct Part {
    blocks: Vec<super::BlockId>,
    layouts: Vec<usize>,
}

impl Parts {
    fn of<R>(code: &Code<R>, liveness: &Liveness) -> Self {
        let mut parts = vec![Part::default(); super::function_count(code)];
        for (id, block) in code.blocks.iter_enumerated() {
            if let Some(part) = parts.get_mut(block.owner.index()) {
                part.blocks.push(id);
            }
        }
        for (at, layout) in liveness.blocks.iter().enumerate() {
            if let Some(part) = parts.get_mut(code.blocks[layout.block].owner.index()) {
                part.layouts.push(at);
            }
        }
        Self { parts }
    }

    fn part(&self, function: FunctionId) -> &Part {
        &self.parts[function.index()]
    }
}

/// What the instructions of a function overwrite besides their results.
fn overwritten<R: Register>(code: &Code<R>, part: &Part, files: &Files) -> RegSet {
    part.blocks
        .iter()
        .flat_map(|&block| &code.order[code.blocks[block].instructions.range()])
        .fold(RegSet::EMPTY, |set, &id| {
            let inst = files.instruction(code, id);
            set.union(inst.clobbers).union(inst.scratch)
        })
}

/// The registers a function's values may be held in: every register it
/// saves for its callers, every register an instruction names, and of the
/// others those of each kind its values may take, the first as many as
/// `room` gives.
fn file<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    homes: &[RegSet],
    part: &Part,
    unsaved: RegSet,
    room: Room,
) -> RegSet {
    let mut kinds: Vec<RegSet> = Vec::new();
    let mut most = 0;
    for &at in &part.layouts {
        let layout = &liveness.blocks[at];
        for at in layout.entry.index()..=layout.terminator.index() {
            let point = super::Point::at(at).expect("a point");
            let live = liveness.live(point);
            most = most.max(live.iter().count());
            for value in live.iter() {
                let home = homes[value.index()];
                if !kinds.contains(&home) {
                    kinds.push(home);
                }
            }
        }
    }
    let saved = RegSet(RegSet::of(&code.registers).0 & !unsaved.0);
    let mut file = saved.union(named(code, part));
    for home in kinds {
        for &reg in code
            .registers
            .iter()
            .filter(|&&reg| home.contains(reg) && unsaved.contains(reg))
            .take(match room {
                Room::Needed => most + SPARE,
                Room::Every => usize::MAX,
            })
        {
            file = file.union(RegSet::of(&[reg]));
        }
    }
    file
}

/// Every register an instruction, block or return of a function fixes a
/// value to.
fn named<R: Register>(code: &Code<R>, part: &Part) -> RegSet {
    let mut set = RegSet::EMPTY;
    let mut fix = |constraint: Constraint<R>| {
        if let Constraint::Fixed(reg) = constraint {
            set = set.union(RegSet::of(&[reg]));
        }
    };
    for &id in &part.blocks {
        let block = code.blocks[id];
        for spec in &code.block_param_specs[block.params.range()] {
            fix(spec.constraint);
        }
        for &id in &code.order[block.instructions.range()] {
            for spec in &code.specs[code.instructions[id].specs.range()] {
                fix(spec.constraint);
            }
        }
        if let Terminator::Return { registers, .. } = block.terminator {
            for &reg in registers {
                fix(Constraint::Fixed(reg));
            }
        }
    }
    set
}

/// Which functions call which, and in which instruction.
struct Graph {
    sites: Vec<Vec<CallSite>>,
    /// The functions each one becomes by a tail call, which destroy what
    /// it destroys.
    tails: Vec<Vec<FunctionId>>,
    called: Vec<bool>,
}

impl Graph {
    fn of<R>(code: &Code<R>, calls: &Calls) -> Self {
        let mut owners = vec![None; code.instructions.len()];
        for block in &code.blocks {
            for &id in &code.order[block.instructions.range()] {
                owners[id.index()] = Some(block.owner);
            }
        }
        let count = super::function_count(code);
        let mut sites = vec![Vec::new(); count];
        let mut tails = vec![Vec::new(); count];
        let mut called = vec![false; count];
        for block in &code.blocks {
            if let Terminator::Return {
                becomes: Some(callee),
                ..
            } = block.terminator
                && callee.index() < count
            {
                tails[block.owner.index()].push(callee);
            }
        }
        for &site in &calls.sites {
            if let Some(owner) = owners[site.instruction.index()]
                && site.callee.index() < count
            {
                sites[owner.index()].push(site);
                called[site.callee.index()] = true;
            }
        }
        Self {
            sites,
            tails,
            called,
        }
    }

    fn sites(&self, function: FunctionId) -> &[CallSite] {
        &self.sites[function.index()]
    }

    fn tails(&self, function: FunctionId) -> &[FunctionId] {
        &self.tails[function.index()]
    }

    /// What the functions `function` becomes by tail calls destroy.
    fn destroyed_by_tails(&self, function: FunctionId, destroyed: &[RegSet]) -> RegSet {
        self.tails(function)
            .iter()
            .fold(RegSet::EMPTY, |set, tail| {
                set.union(destroyed[tail.index()])
            })
    }

    /// The function `node` calls or becomes at place `at` of its calls
    /// followed by its tail calls.
    fn callee(&self, node: usize, at: usize) -> Option<usize> {
        let sites = &self.sites[node];
        sites.get(at).map_or_else(
            || {
                self.tails[node]
                    .get(at - sites.len())
                    .map(|tail| tail.index())
            },
            |site| Some(site.callee.index()),
        )
    }

    fn room(&self, function: FunctionId) -> Room {
        if self.sites(function).is_empty() {
            Room::Needed
        } else {
            Room::Every
        }
    }

    fn is_called(&self, function: FunctionId) -> bool {
        self.called[function.index()]
    }

    fn is_recursive(&self, component: &[FunctionId]) -> bool {
        let only = component[0];
        component.len() > 1
            || self.sites(only).iter().any(|site| site.callee == only)
            || self.tails(only).contains(&only)
    }

    /// The strongly connected components, each after every one it calls.
    fn components(&self) -> Vec<Vec<FunctionId>> {
        let count = self.sites.len();
        let mut search = Tarjan {
            index: vec![usize::MAX; count],
            low: vec![0; count],
            on_stack: vec![false; count],
            stack: Vec::new(),
            next: 0,
            components: Vec::new(),
        };
        for root in 0..count {
            if search.index[root] == usize::MAX {
                search.walk(self, root);
            }
        }
        search.components
    }
}

/// Tarjan's algorithm, with an explicit stack in place of recursion.
struct Tarjan {
    index: Vec<usize>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    components: Vec<Vec<FunctionId>>,
}

impl Tarjan {
    fn walk(&mut self, graph: &Graph, root: usize) {
        let mut walk = vec![(root, 0)];
        self.enter(root);
        while let Some(top) = walk.last_mut() {
            let node = top.0;
            if let Some(callee) = graph.callee(node, top.1) {
                top.1 += 1;
                if self.index[callee] == usize::MAX {
                    self.enter(callee);
                    walk.push((callee, 0));
                } else if self.on_stack[callee] {
                    self.low[node] = self.low[node].min(self.index[callee]);
                }
                continue;
            }
            walk.pop();
            if let Some(&(parent, _)) = walk.last() {
                self.low[parent] = self.low[parent].min(self.low[node]);
            }
            if self.low[node] == self.index[node] {
                self.close(node);
            }
        }
    }

    fn enter(&mut self, node: usize) {
        self.index[node] = self.next;
        self.low[node] = self.next;
        self.next += 1;
        self.stack.push(node);
        self.on_stack[node] = true;
    }

    fn close(&mut self, node: usize) {
        let mut component = Vec::new();
        while let Some(member) = self.stack.pop() {
            self.on_stack[member] = false;
            component.push(FunctionId::at(member));
            if member == node {
                break;
            }
        }
        self.components.push(component);
    }
}
