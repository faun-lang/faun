//! A region for a closed recursive constructor. Every non-static cell in
//! the result is made by this invocation or one of its recursive calls.
//! Outside the constructor the root may only be passed to readers that
//! neither publish it nor return any descendant, and carried unchanged by
//! a loop. Its last use can therefore release all the storage without
//! walking the nodes.

#[path = "region/nullable.rs"]
mod nullable;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::natural::{Heap, Helper, Library};
use super::packing::Packed;
use super::{
    Binary, Builder, Class, DataId, FunctionId, Offset, Op, Program, RegionId, Relation, Returns,
    ValueId, Width,
};

const W: Class = Class::Word;
const A: Class = Class::Address;
const CAPACITY: u64 = 4096;
const WORD: u64 = 8;

/// Each region node starts at its tag. Readers use ordinary cell offsets,
/// so its virtual base precedes it by the two omitted heap header words.
const PREFIX: u64 = 2 * WORD;

/// The most a node of `packed` takes, whatever the program's cell header.
const fn most_node_bytes(packed: &Packed) -> u64 {
    (2 * WORD + packed.size).next_multiple_of(WORD)
}

pub(super) fn node_bytes(packed: &Packed, header: super::cell::Header) -> u64 {
    (header.fields() - PREFIX + packed.size).next_multiple_of(WORD)
}

#[derive(Default)]
pub(super) struct Plan {
    pub(super) constructors: HashSet<FunctionId>,
    pub(super) roots: HashSet<ValueId>,
    pub(super) nullable: nullable::Layout,
}

fn returns_cell(p: &Program, id: FunctionId) -> bool {
    matches!(p.function(id).returns, Returns::Values(r) if p.signature(r) == [Class::Cell])
}

/// Require scalar or child fields and no way for an intermediate cell to
/// come from outside, or be published before the constructor returns.
fn constructor(p: &Program, id: FunctionId, packed: &[Packed]) -> bool {
    let f = p.function(id);
    if f.tree_role
        .is_some_and(|role| role != barb::TreeRole::Builder)
    {
        return false;
    }
    let Some(body) = f.body() else { return false };
    if id == p.entry()
        || !returns_cell(p, id)
        || p.signature(f.params)
            .iter()
            .any(|c| !matches!(c, Class::Bounded(_) | Class::Word | Class::Natural))
    {
        return false;
    }
    let mut recursive = false;
    let mut builds = false;
    for op in p.every(body) {
        match *op {
            Op::Call { function, .. } if function == id => recursive = true,
            Op::Cell { shape, fields, .. }
                if p.shaped(shape)
                    .iter()
                    .all(|c| matches!(c, Class::Bounded(_) | Class::Word | Class::Cell))
                    && most_node_bytes(&packed[shape.index()]) <= CAPACITY =>
            {
                builds |= !fields.is_empty();
            }
            // An object laid out before the program runs is read where it
            // lies, its fields where any object's are, and never freed:
            // a node may hold it as a field however its region is freed.
            Op::Known(_) => {}
            ref op if scalar(op) => {}
            _ => return false,
        }
    }
    recursive && builds && connected(p, body)
}

/// Whether a constructor may hold an instruction without leaving its
/// region: a branch, a claim counted, or scalar work.
const fn scalar(op: &Op) -> bool {
    matches!(
        op,
        Op::If { .. }
            | Op::Claim { .. }
            | Op::Release { .. }
            | Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::Compare { .. }
            | Op::Binary { .. }
            | Op::Shift { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::Convert { .. }
    )
}

/// Whether an instruction only counts a claim: it reads a cell without
/// building, publishing or handing on anything.
const fn counts(op: &Op) -> bool {
    matches!(op, Op::Claim { .. } | Op::Release { .. })
}

/// Whether a constructor's instruction may answer a cell: one it builds,
/// one a call or a branch answers, or one laid out before the program runs.
const fn op_returns_cell(op: &Op) -> bool {
    matches!(
        op,
        Op::Cell { .. } | Op::Call { .. } | Op::If { .. } | Op::Known(_)
    )
}

/// Every cell created in the body becomes a field or the result on every
/// path. This rules out accumulating discarded intermediate trees,
/// including paths that return early while another subtree is live.
fn connected(p: &Program, body: RegionId) -> bool {
    consumed(p, body, super::Exit::Return, HashSet::default()).is_some_and(|live| live.is_empty())
}

/// The cells of `live`, those built and not yet stored on entry, that
/// `region` leaves so, where it stores or yields every cell it builds
/// itself. A branch may store a cell built before it where both arms do.
fn consumed(
    p: &Program,
    region: RegionId,
    exit: super::Exit,
    mut live: HashSet<ValueId>,
) -> Option<HashSet<ValueId>> {
    if p.region(region)
        .terminator
        .is_none_or(|term| term.exit != exit)
    {
        return None;
    }
    let mut built = Vec::new();
    for (op, results) in p.walk(region) {
        // Counting a claim neither builds nor forwards a cell.
        if counts(op) {
            continue;
        }
        for v in p.operands(op).filter(|&v| p.class(v) == Class::Cell) {
            if !matches!(op, Op::Cell { .. }) || !live.remove(&v) {
                return None;
            }
        }
        live = after_branch(p, op, live)?;
        for &v in results.iter().filter(|&&v| p.class(v) == Class::Cell) {
            if !op_returns_cell(op) {
                return None;
            }
            live.insert(v);
            built.push(v);
        }
    }
    let leaves = p.outgoing(region).iter();
    (leaves
        .filter(|&&v| p.class(v) == Class::Cell)
        .all(|v| live.remove(v))
        && !built.iter().any(|v| live.contains(v)))
    .then_some(live)
}

/// What is left of `live` after `op`, where it is a branch: each arm must
/// leave the same cells.
fn after_branch(p: &Program, op: &Op, live: HashSet<ValueId>) -> Option<HashSet<ValueId>> {
    let Op::If {
        then_region,
        else_region,
        ..
    } = *op
    else {
        return Some(live);
    };
    let then = consumed(p, then_region, super::Exit::Yield, live.clone())?;
    let otherwise = consumed(p, else_region, super::Exit::Yield, live)?;
    (then == otherwise).then_some(then)
}

/// A reader may recurse with a projected child. No cell can leave through
/// a join, loop, result, call to another routine or stored value.
fn reader(p: &Program, id: FunctionId) -> bool {
    let f = p.function(id);
    if f.tree_role
        .is_some_and(|role| role != barb::TreeRole::Reader)
    {
        return false;
    }
    let Some(body) = f.body() else { return false };
    if !p.signature(f.params).contains(&Class::Cell) {
        return false;
    }
    let mut regions = vec![body];
    while let Some(r) = regions.pop() {
        if p.outgoing(r).iter().any(|&v| p.class(v) == Class::Cell) {
            return false;
        }
        for op in p.ops(r) {
            if p.operands(op).any(|v| p.class(v) == Class::Cell)
                && !counts(op)
                && !matches!(*op, Op::CellTag { .. } | Op::CellField { .. })
                && !matches!(*op, Op::Call { function, .. } if function == id)
            {
                return false;
            }

            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => regions.extend([then_region, else_region]),
                Op::Loop { body, .. } => regions.push(body),
                // A reader building cells may own what it reads, to build
                // them there.
                Op::Cell { fields, .. } if !fields.is_empty() => return false,
                _ => {}
            }
        }
    }
    true
}

/// The constructor each root came from: a constructor's result where
/// another function calls it, and each loop parameter that carries one.
type Roots = HashMap<ValueId, FunctionId>;

fn caller_roots(p: &Program, constructors: &HashSet<FunctionId>) -> Roots {
    let mut roots = HashMap::default();
    for (caller, f) in p.functions.iter_enumerated() {
        if let Some(body) = f.body() {
            for (op, results) in p.walk_within(body) {
                if let Op::Call { function, .. } = *op
                    && caller != function
                    && constructors.contains(&function)
                {
                    roots.insert(results[0], function);
                }
            }
        }
    }
    roots
}

/// Finds the constructors whose roots escape. A root may be counted,
/// passed to a reader, and carried by a loop whose every `continue` passes
/// it on in its own place: that parameter is then a root too. Any other
/// use could keep a node past the root's release.
struct Escapes<'a> {
    p: &'a Program,
    readers: &'a HashSet<FunctionId>,
    roots: Roots,
    escaped: HashSet<FunctionId>,
}

impl Escapes<'_> {
    fn escape(&mut self, value: ValueId) {
        if let Some(&constructor) = self.roots.get(&value) {
            self.escaped.insert(constructor);
        }
    }

    /// `carried` is the parameters of the innermost loop around `region`.
    fn region(&mut self, region: RegionId, carried: &[ValueId]) {
        let p = self.p;
        for op in p.ops(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(then_region, carried);
                    self.region(else_region, carried);
                }
                Op::Loop { initial, body } => {
                    let params = p.values(p.region(body).params);
                    for (initial, &param) in p.values(initial).iter().zip(params) {
                        if let Some(&constructor) = self.roots.get(initial) {
                            self.roots.insert(param, constructor);
                        }
                    }
                    self.region(body, params);
                }
                Op::Call { function, .. } if self.readers.contains(&function) => {}
                ref op if counts(op) => {}
                ref op => p.operands(op).for_each(|value| self.escape(value)),
            }
        }
        let Some(terminator) = p.region(region).terminator else {
            return;
        };
        for (place, &value) in p.values(terminator.values).iter().enumerate() {
            let slot = carried
                .get(place)
                .filter(|_| terminator.exit == super::Exit::Continue);
            if slot != Some(&value) {
                self.escape(value);
                if let Some(&param) = slot {
                    self.escape(param);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum AllocationSites {
    Ordinary,
    Regional,
}

impl Plan {
    fn shapes<'a>(
        &'a self,
        p: &'a Program,
        sites: AllocationSites,
    ) -> impl Iterator<Item = super::ShapeId> + 'a {
        p.functions
            .iter_enumerated()
            .filter(move |(id, _)| match sites {
                AllocationSites::Ordinary => !self.constructors.contains(id),
                AllocationSites::Regional => self.constructors.contains(id),
            })
            .filter_map(|(_, f)| f.body())
            .flat_map(|body| p.every(body))
            .filter_map(|op| match *op {
                Op::Cell { shape, fields, .. } if !fields.is_empty() => Some(shape),
                _ => None,
            })
    }

    /// The shapes of the cells built outside a region, each with a count.
    pub(super) fn counted_shapes<'a>(
        &'a self,
        p: &'a Program,
    ) -> impl Iterator<Item = super::ShapeId> + 'a {
        self.shapes(p, AllocationSites::Ordinary)
    }

    /// If removing region nodes leaves a single layout of owned fields
    /// among ordinary allocations, its destructor can release them directly.
    /// A foreign cell or buffer could carry a layout absent from our sites.
    pub(super) fn remaining_claims(
        &self,
        p: &Program,
        packed: &[Packed],
    ) -> Option<Vec<(u64, u64)>> {
        if self.constructors.is_empty() {
            return None;
        }
        for (id, f) in p.functions.iter_enumerated() {
            if (f.body().is_none() || id == p.entry())
                && p.signature(f.params)
                    .iter()
                    .chain(p.signature(f.returns.classes()))
                    .any(|c| matches!(c, Class::Cell | Class::Buffer))
            {
                return None;
            }
        }
        let mut shapes = self.shapes(p, AllocationSites::Ordinary);
        let fixed: Vec<_> = packed[shapes.next()?.index()].managed().collect();
        (fixed.len() <= 1
            && shapes.all(|s| packed[s.index()].managed().eq(fixed.iter().copied()))
            && self
                .shapes(p, AllocationSites::Regional)
                .any(|s| !packed[s.index()].managed().eq(fixed.iter().copied())))
        .then_some(fixed)
    }

    /// Check that claims placement counted no node of a region. A node has
    /// no count and no block of its own, so a claim or a release of one
    /// would write into its neighbour or free part of a chunk.
    ///
    /// # Panics
    /// Where a constructor or a reader of a root claims or releases a node,
    /// or anything claims a root.
    pub(super) fn assert_uncounted(&self, p: &Program) {
        let readers: HashSet<_> = p
            .ops
            .iter()
            .filter_map(|op| match *op {
                Op::Call { function, args } => p
                    .values(args)
                    .iter()
                    .any(|arg| self.roots.contains(arg))
                    .then_some(function),
                _ => None,
            })
            .collect();
        for (id, f) in p.functions.iter_enumerated() {
            let Some(body) = f.body() else { continue };
            let mut nodes: HashSet<ValueId> = HashSet::default();
            if readers.contains(&id) {
                nodes.extend(p.values(p.region(body).params));
            }
            let constructs = self.constructors.contains(&id);
            for (op, results) in p.walk_within(body) {
                if matches!(op, Op::CellField { cell, .. } if nodes.contains(cell)) {
                    nodes.extend(results);
                }
                let (Op::Claim { value } | Op::Release { value }) = *op else {
                    continue;
                };
                let name = p.name(f.name);
                assert!(
                    p.class(value) != Class::Cell || !(constructs || nodes.contains(&value)),
                    "a region node has no count, but `{name}` counts one"
                );
                assert!(
                    !matches!(op, Op::Claim { .. }) || !self.roots.contains(&value),
                    "a region root has one holder, but `{name}` claims it"
                );
            }
        }
    }

    /// The plan for a 64-bit heap that can grow, and an empty one for others.
    pub(super) fn for_heap(p: &Program, packed: &[Packed], word_bits: u16, heap: Heap) -> Self {
        if heap.is_requested() && word_bits == 64 {
            Self::of(p, packed)
        } else {
            Self::default()
        }
    }

    pub(super) fn of(p: &Program, packed: &[Packed]) -> Self {
        let mut constructors: HashSet<_> = p
            .functions
            .ids()
            .filter(|&id| constructor(p, id, packed))
            .collect();
        if constructors.is_empty() {
            return Self::default();
        }
        let readers: HashSet<_> = p.functions.ids().filter(|&id| reader(p, id)).collect();
        let mut escapes = Escapes {
            p,
            readers: &readers,
            roots: caller_roots(p, &constructors),
            escaped: HashSet::default(),
        };
        for body in p.functions().iter().filter_map(super::Function::body) {
            escapes.region(body, &[]);
        }
        let Escapes {
            mut roots, escaped, ..
        } = escapes;
        constructors.retain(|id| !escaped.contains(id) && roots.values().any(|f| f == id));
        roots.retain(|_, f| constructors.contains(f));
        let nullable = nullable::Layout::of(p, &roots);
        Self {
            constructors,
            roots: roots.into_keys().collect(),
            nullable,
        }
    }
}

/// Only the construction itself uses the current chunk. The outer call
/// detaches the list before another construction can start. Independent
/// roots, including overlapping long-lived roots, own separate lists.
#[derive(Clone, Copy)]
pub(super) struct Chunks {
    head: DataId,
    pub(super) allocate: FunctionId,
    pub(super) release: FunctionId,
    /// Distance from a returned pointer to the beginning of its reservation.
    /// Ordinary region cells use a virtual base to match heap field offsets.
    pub(super) payload_offset: u64,
}

impl Chunks {
    pub(super) fn append(p: &mut Program, library: &Library, plan: &Plan) -> Self {
        let head = p.global(&[0; 8]);
        let allocate = p.declare("region.bump", &[W], &[A]);
        let release = p.declare("region.release", &[W], &[]);
        let payload_offset = if plan.nullable.builders.len() == plan.constructors.len() {
            0
        } else {
            PREFIX
        };
        define_allocate(p, allocate, head, library, payload_offset);
        p.define(release, |b, args| {
            b.loop_(args, &[], |b, state| {
                b.exit_unless(state[0], |b| b.ret(&[]));
                let block = b.convert(A, state[0]);
                let next = b.load(Width::Word, block, Offset::Words(3));
                // A chunk is exclusively owned from allocation to here.
                let free = b.constant(W, 0);
                b.store(Width::Word, block, Offset::Words(1), free);
                b.continue_(&[next]);
            });
        });
        Self {
            head,
            allocate,
            release,
            payload_offset,
        }
    }

    pub(super) fn detach(self, b: &mut Builder) -> ValueId {
        let at = b.address_of(self.head);
        let head = b.load(Width::Word, at, Offset::Words(0));
        let zero = b.constant(W, 0);
        b.store(Width::Word, at, Offset::Words(0), zero);
        head
    }
}

fn define_allocate(
    p: &mut Program,
    allocate: FunctionId,
    head: DataId,
    library: &Library,
    payload_offset: u64,
) {
    p.define(allocate, |b, args| {
        let head_at = b.address_of(head);
        let head = b.load(Width::Word, head_at, Offset::Words(0));
        let current = b.convert(A, head);
        let room = b.if_(
            head,
            &[W],
            |b| {
                let room = b.load(Width::Word, current, Offset::Words(2));
                b.yield_(&[room]);
            },
            |b| b.yield_(&[head]),
        )[0];
        let short = b.compare(Relation::Less, room, args[0]);
        let chunk = b.if_(
            short,
            &[A, W],
            |b| {
                let bytes = b.constant(W, CAPACITY + WORD);
                let block = b.call_one(library.require(Helper::Allocate), &[bytes]);
                b.store(Width::Word, block, Offset::Words(3), head);
                let address = b.convert(W, block);
                b.store(Width::Word, head_at, Offset::Words(0), address);
                let room = b.constant(W, CAPACITY);
                b.yield_(&[block, room]);
            },
            |b| b.yield_(&[current, room]),
        );
        bump(b, chunk[0], chunk[1], args[0], payload_offset);
    });
}

fn bump(b: &mut Builder, block: ValueId, room: ValueId, bytes: ValueId, payload_offset: u64) {
    let left = b.binary(Binary::Sub, room, bytes);
    b.store(Width::Word, block, Offset::Words(2), left);
    // The first reservation begins after the four chunk header words.
    let prefix = b.constant(W, 4 * WORD - payload_offset);
    let offset = b.binary(Binary::Add, prefix, left);
    let result = super::cell::byte_offset(b, block, offset);
    b.ret(&[result]);
}
