//! A region for a closed recursive constructor. Every non-static cell in
//! the result is made by this invocation or one of its recursive calls.
//! Outside the constructor the root may only be passed to readers that
//! neither publish it nor return any descendant, and carried unchanged by
//! a loop. Its last use can therefore release all the storage without
//! walking the nodes.

#[path = "region/buffers.rs"]
mod buffers;
#[path = "region/destination.rs"]
mod destination;
#[path = "region/forest.rs"]
mod forest;
#[path = "region/group.rs"]
mod group;
#[path = "region/nullable.rs"]
mod nullable;
mod prefix;
#[path = "region/scratch.rs"]
mod scratch;
pub(super) use prefix::share_prefixes;

pub(super) use buffers::Buffers;
pub(super) use destination::Destination;
pub(super) use forest::Forest;
pub(super) use group::Candidates;
use group::Groups;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::natural::{Helper, Library};
use super::packing::Packed;
use super::{
    Binary, Builder, Class, DataId, FunctionId, Offset, Op, Program, RegionId, Relation, Returns,
    ValueId, Width,
};

const W: Class = Class::Word;
const A: Class = Class::Address;
pub(super) const CAPACITY: u64 = 4096;

/// A chunk is a block: its size and count, as every block's, then the
/// bytes left to reserve and the next chunk. Reservations follow, taken
/// from the end down.
const ROOM: Offset = Offset::Words(2);
const NEXT: Offset = Offset::Words(3);
const CHUNK_WORDS: u64 = 4;

/// Each region node starts at its tag. Readers use ordinary cell offsets,
/// so its virtual base precedes it by the two omitted heap header words.
const fn prefix(word: u64) -> u64 {
    2 * word
}

/// The most a node of `packed` takes, whatever the word and the header.
const fn most_node_bytes(packed: &Packed) -> u64 {
    (prefix(8) + packed.size).next_multiple_of(8)
}

pub(super) fn node_bytes(packed: &Packed, header: super::cell::Header) -> u64 {
    let word = u64::from(header.word_bits() / 8);
    (header.fields() - prefix(word) + packed.size).next_multiple_of(word)
}

#[derive(Default)]
pub(super) struct Plan {
    pub(super) constructors: HashSet<FunctionId>,
    pub(super) roots: HashSet<ValueId>,
    pub(super) nullable: nullable::Layout,
    /// The readers that would count the cells they read, and are only
    /// ever given nodes of a region.
    pub(super) readers: HashSet<FunctionId>,
}

impl Plan {
    /// Whether `function` builds a region's tree or reads one, which the
    /// region's claims are placed around.
    pub(super) fn is_region_function(&self, function: FunctionId) -> bool {
        self.constructors.contains(&function) || self.readers.contains(&function)
    }
}

fn returns_cell(p: &Program, id: FunctionId) -> bool {
    matches!(p.function(id).returns, Returns::Values(r) if matches!(p.signature(r), [class] if class.is_cell()))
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
            Op::Cell { shape, fields, .. } if group::is_node(p, shape, packed) => {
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
            | Op::Truncate { .. }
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
        for v in p.operands(op).filter(|&v| p.class(v).is_cell()) {
            if !matches!(op, Op::Cell { .. }) || !live.remove(&v) {
                return None;
            }
        }
        live = after_branch(p, op, live)?;
        for &v in results.iter().filter(|&&v| p.class(v).is_cell()) {
            if !op_returns_cell(op) {
                return None;
            }
            live.insert(v);
            built.push(v);
        }
    }
    let leaves = p.outgoing(region).iter();
    (leaves
        .filter(|&&v| p.class(v).is_cell())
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

/// Whether `op`, which is given a cell in reader `id`, only reads it, counts
/// it, or passes it to the reader again.
fn reads(op: &Op, id: FunctionId) -> bool {
    match *op {
        Op::CellTag { .. } | Op::CellField { .. } | Op::Loop { .. } => true,
        Op::Call { function, .. } => function == id,
        ref op => counts(op),
    }
}

/// A reader may recurse with a projected child, and loop with one. No
/// cell can leave through a join, a loop's result, a result, a call to
/// another routine or a stored value.
fn reader(p: &Program, id: FunctionId) -> bool {
    let f = p.function(id);
    if f.tree_role
        .is_some_and(|role| role != barb::TreeRole::Reader)
    {
        return false;
    }
    let Some(body) = f.body() else { return false };
    if !p.signature(f.params).iter().any(|class| class.is_cell()) {
        return false;
    }
    let mut regions = vec![body];
    while let Some(r) = regions.pop() {
        let continues = p
            .region(r)
            .terminator
            .is_some_and(|terminator| terminator.exit == super::Exit::Continue);
        if !continues && p.outgoing(r).iter().any(|&v| p.class(v).is_cell()) {
            return false;
        }
        for op in p.ops(r) {
            if p.operands(op).any(|v| p.class(v).is_cell()) && !reads(op, id) {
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

/// The group each root came from: a constructor's cell result where a
/// function outside its group calls it, a branch's result where its arms
/// yield roots, and each loop parameter that carries one.
type Roots = HashMap<ValueId, FunctionId>;

/// Whether a reader would count the cells it reads: it loops with one, or
/// owns one. It may then only be given nodes of a region.
fn counts_what_it_reads(p: &Program, id: FunctionId, owned: &[Vec<bool>]) -> bool {
    let f = p.function(id);
    let is_cell = |value: ValueId| p.class(value).is_cell();
    let loops = f.body().is_some_and(|body| {
        p.every(body)
            .any(|op| matches!(op, Op::Loop { .. }) && p.operands(op).any(is_cell))
    });
    let owns = p.signature(f.params).iter().zip(&owned[id.index()]);
    loops
        || owns
            .into_iter()
            .any(|(&class, &owned)| class.is_cell() && owned)
}

/// The cells laid out before the program runs.
fn statics(p: &Program) -> HashSet<ValueId> {
    let mut statics = HashSet::default();
    for body in p.functions().iter().filter_map(super::Function::body) {
        for (op, results) in p.walk_within(body) {
            if matches!(op, Op::Known(_))
                || matches!(op, Op::Cell { fields, .. } if fields.is_empty())
            {
                statics.extend(results);
            }
        }
    }
    statics
}

/// Finds the groups whose roots escape. A root may be released, passed to
/// a reader or to a member of its group, yielded to a branch whose result
/// is then a root, and carried by a loop whose every `continue` passes it
/// on in its own place. Any other use could keep a node past the release
/// of its chunks, and a claim would have two holders release them.
struct Escapes<'a> {
    p: &'a Program,
    constructors: &'a HashSet<FunctionId>,
    groups: &'a Groups,
    readers: &'a HashSet<FunctionId>,
    counting: &'a HashSet<FunctionId>,
    statics: HashSet<ValueId>,
    roots: Roots,
    escaped: HashSet<FunctionId>,
    /// The groups with a root that is a branch's result.
    merged: HashSet<FunctionId>,
    /// The groups whose roots each counting reader is given.
    given: HashMap<FunctionId, HashSet<FunctionId>>,
    /// The counting readers given a cell that is no root.
    counted: HashSet<FunctionId>,
}

impl Escapes<'_> {
    /// Walk the program, noting every root and every group that escapes.
    fn found(mut self) -> Self {
        self.find_roots();
        for (caller, f) in self.p.functions.iter_enumerated() {
            if let Some(body) = f.body() {
                self.region(caller, body, &[]);
            }
        }
        self.escape_counted_readers();
        self
    }

    fn find_roots(&mut self) {
        let p = self.p;
        for (caller, f) in p.functions.iter_enumerated() {
            let Some(body) = f.body() else { continue };
            for (op, results) in p.walk_within(body) {
                if let Op::Call { function, .. } = *op
                    && self.constructors.contains(&function)
                    && !self.groups.is_within(caller, function)
                {
                    let group = self.groups.of_member(function);
                    let cells = results.iter().filter(|&&v| p.class(v).is_cell());
                    self.roots.extend(cells.map(|&root| (root, group)));
                }
            }
        }
    }

    fn escape(&mut self, value: ValueId) {
        if let Some(&group) = self.roots.get(&value) {
            self.escaped.insert(group);
        }
    }

    /// A counting reader given a counted cell counts, so every group it
    /// is given roots of must build counted cells, and so on.
    fn escape_counted_readers(&mut self) {
        loop {
            let before = self.escaped.len();
            for (reader, groups) in &self.given {
                if self.counted.contains(reader)
                    || groups.iter().any(|group| self.escaped.contains(group))
                {
                    self.escaped.extend(groups);
                }
            }
            if self.escaped.len() == before {
                return;
            }
        }
    }

    fn call(&mut self, caller: FunctionId, function: FunctionId, args: &[ValueId]) {
        let p = self.p;
        let cells = || args.iter().copied().filter(|&v| p.class(v).is_cell());
        if self.readers.contains(&function) {
            if !self.counting.contains(&function) || caller == function {
                return;
            }
            for cell in cells() {
                if let Some(&group) = self.roots.get(&cell) {
                    self.given.entry(function).or_default().insert(group);
                } else if !self.statics.contains(&cell) {
                    self.counted.insert(function);
                }
            }
        } else if self.constructors.contains(&function) && !self.groups.is_within(caller, function)
        {
            let group = self.groups.of_member(function);
            let roots = cells().filter(|cell| self.roots.contains_key(cell)).count();
            let passes_its_tree = cells()
                .all(|cell| self.roots.get(&cell) == Some(&group) || self.statics.contains(&cell));
            if roots > 1 || !passes_its_tree {
                self.escaped.insert(group);
                cells().for_each(|cell| self.escape(cell));
            }
        } else {
            for &value in args {
                self.escape(value);
            }
        }
    }

    /// A branch's result is a root where every arm yields a root of one
    /// group or a cell laid out before the program runs.
    fn merge(&mut self, results: &[ValueId], arms: [RegionId; 2]) {
        let p = self.p;
        let yielding = arms.into_iter().filter(|&arm| {
            p.region(arm)
                .terminator
                .is_some_and(|terminator| terminator.exit == super::Exit::Yield)
        });
        let yielded: Vec<_> = yielding.map(|arm| p.outgoing(arm)).collect();
        for (place, &result) in results.iter().enumerate() {
            let mut groups = yielded.iter().filter_map(|arm| self.roots.get(&arm[place]));
            let Some(&group) = groups.next() else {
                continue;
            };
            let one_tree = yielded.iter().all(|arm| {
                self.roots
                    .get(&arm[place])
                    .map_or_else(|| self.statics.contains(&arm[place]), |&g| g == group)
            });
            if one_tree {
                self.roots.insert(result, group);
                self.merged.insert(group);
            } else {
                for arm in &yielded {
                    self.escape(arm[place]);
                }
            }
        }
    }

    /// `carried` is the parameters of the innermost loop around `region`.
    fn region(&mut self, caller: FunctionId, region: RegionId, carried: &[ValueId]) {
        let p = self.p;
        for (op, results) in p.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(caller, then_region, carried);
                    self.region(caller, else_region, carried);
                    self.merge(results, [then_region, else_region]);
                }
                Op::Loop { initial, body } => {
                    let params = p.values(p.region(body).params);
                    for (initial, &param) in p.values(initial).iter().zip(params) {
                        if let Some(&group) = self.roots.get(initial) {
                            self.roots.insert(param, group);
                        }
                    }
                    self.region(caller, body, params);
                }
                Op::Call { function, args, .. } => self.call(caller, function, p.values(args)),
                Op::Release { .. } => {}
                ref op => p.operands(op).for_each(|value| self.escape(value)),
            }
        }
        self.leave(region, carried);
    }

    /// A root leaving `region` escapes, unless a branch's result takes it
    /// or it goes back round the loop in its own place.
    fn leave(&mut self, region: RegionId, carried: &[ValueId]) {
        let p = self.p;
        let Some(terminator) = p.region(region).terminator else {
            return;
        };
        if terminator.exit == super::Exit::Yield {
            return;
        }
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

/// What the program does with every root.
struct Uses {
    roots: Roots,
    escaped: HashSet<FunctionId>,
    merged: HashSet<FunctionId>,
    given: HashMap<FunctionId, HashSet<FunctionId>>,
}

impl Uses {
    fn of(
        p: &Program,
        constructors: &HashSet<FunctionId>,
        groups: &Groups,
        owned: &[Vec<bool>],
    ) -> Self {
        let readers: HashSet<_> = p.functions.ids().filter(|&id| reader(p, id)).collect();
        let counting: HashSet<_> = readers
            .iter()
            .copied()
            .filter(|&id| counts_what_it_reads(p, id, owned))
            .collect();
        let escapes = Escapes {
            p,
            constructors,
            groups,
            readers: &readers,
            counting: &counting,
            statics: statics(p),
            roots: Roots::default(),
            escaped: HashSet::default(),
            merged: HashSet::default(),
            given: HashMap::default(),
            counted: HashSet::default(),
        };
        let Escapes {
            roots,
            escaped,
            merged,
            given,
            ..
        } = escapes.found();
        Self {
            roots,
            escaped,
            merged,
            given,
        }
    }
}

impl Plan {
    /// Whether any region's nodes keep a tag, and so a cell's layout but
    /// for its size and count.
    pub(super) fn has_headed_nodes(&self) -> bool {
        self.nullable.builders.len() != self.constructors.len()
    }

    /// The shapes of the cells built outside a region, each with a count.
    pub(super) fn counted_shapes<'a>(
        &'a self,
        p: &'a Program,
    ) -> impl Iterator<Item = super::ShapeId> + 'a {
        p.functions
            .iter_enumerated()
            .filter(|(id, _)| !self.constructors.contains(id))
            .filter_map(|(_, f)| f.body())
            .flat_map(|body| p.every(body))
            .filter_map(|op| match *op {
                Op::Cell { shape, fields, .. } if !fields.is_empty() => Some(shape),
                _ => None,
            })
    }

    /// Check that claims placement counted no node of a region. A node has
    /// no count and no block of its own, so a claim or a release of one
    /// would write into its neighbour or free part of a chunk.
    ///
    /// # Panics
    /// Where a constructor or a reader of a root claims or releases a node,
    /// or anything claims a root.
    pub(super) fn assert_uncounted(&self, p: &Program) {
        let is_root = |value: &ValueId| self.roots.contains(value);
        let reads_roots = |op: &Op| match *op {
            Op::Call { function, args, .. } => {
                p.values(args).iter().any(is_root).then_some(function)
            }
            _ => None,
        };
        let readers: HashSet<_> = p.ops.iter().filter_map(reads_roots).collect();
        let statics = statics(p);
        for (id, f) in p.functions.iter_enumerated() {
            let Some(body) = f.body() else { continue };
            let within = self.constructors.contains(&id) || readers.contains(&id);
            for op in p.every(body) {
                let (Op::Claim { value } | Op::Release { value }) = *op else {
                    continue;
                };
                let name = p.name(f.name);
                assert!(
                    !within || !p.class(value).is_cell() || statics.contains(&value),
                    "a region node has no count, but `{name}` counts one"
                );
                assert!(
                    !matches!(op, Op::Claim { .. }) || !is_root(&value),
                    "a region root has one holder, but `{name}` claims it"
                );
            }
        }
    }

    pub(super) fn of(p: &Program, candidates: Candidates) -> Self {
        let closed: HashSet<_> = p
            .functions
            .ids()
            .filter(|&id| candidates.allows(id) && constructor(p, id, candidates.packed))
            .collect();
        let groups = Groups::of(p, candidates, &closed);
        let mut constructors = closed;
        constructors.extend(groups.members());
        if constructors.is_empty() {
            return Self::default();
        }
        let Uses {
            mut roots,
            escaped,
            merged,
            given,
        } = Uses::of(p, &constructors, &groups, candidates.owned);
        constructors.retain(|&id| {
            let group = groups.of_member(id);
            !escaped.contains(&group) && roots.values().any(|&from| from == group)
        });
        roots.retain(|_, group| !escaped.contains(group));
        let mut headed = merged;
        headed.extend(groups.members().map(|member| groups.of_member(member)));
        let nullable = nullable::Layout::of(p, &roots, &headed);
        let readers = given.into_iter();
        Self {
            constructors,
            readers: readers
                .filter(|(_, groups)| !groups.iter().any(|group| escaped.contains(group)))
                .map(|(reader, _)| reader)
                .collect(),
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
    pub(super) fn append(p: &mut Program, library: &Library, plan: &Plan, word_bits: u16) -> Self {
        let word = u64::from(word_bits / 8);
        let head = p.global(&vec![0; usize::from(word_bits / 8)]);
        let allocate = p.declare("region.bump", &[W], &[A]);
        let release = p.declare("region.release", &[W], &[]);
        let payload_offset = if plan.has_headed_nodes() {
            prefix(word)
        } else {
            0
        };
        define_allocate(
            p,
            allocate,
            head,
            library,
            Bump {
                word,
                payload_offset,
            },
        );
        p.define(release, |b, args| {
            let freed = park_one(b, head, args[0]);
            b.loop_(&[freed], &[], |b, state| {
                b.exit_unless(state[0], |b| b.ret(&[]));
                let block = b.convert(A, state[0]);
                let next = b.load(Width::Word, block, NEXT);
                // A chunk is exclusively owned from allocation to here.
                let free = b.constant(W, 0);
                b.census_free(block);
                b.store(Width::Word, block, Offset::Words(1), free);
                library.resume_at(b, block);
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

    /// Make `chunks`, a root's, the ones the next construction adds to,
    /// in place of a chunk parked there.
    pub(super) fn attach(self, b: &mut Builder, chunks: ValueId) {
        let at = b.address_of(self.head);
        let parked = b.load(Width::Word, at, Offset::Words(0));
        b.when(parked, |b| {
            let block = b.convert(A, parked);
            let free = b.constant(W, 0);
            b.census_free(block);
            b.store(Width::Word, block, Offset::Words(1), free);
        });
        b.store(Width::Word, at, Offset::Words(0), chunks);
    }

    pub(super) fn detach(self, b: &mut Builder) -> ValueId {
        let at = b.address_of(self.head);
        let head = b.load(Width::Word, at, Offset::Words(0));
        let zero = b.constant(W, 0);
        b.store(Width::Word, at, Offset::Words(0), zero);
        head
    }
}

/// Leave the first of `chunks` empty where the next construction starts,
/// if nothing is there, and return the rest. A program that builds a tree
/// and frees it for each input would otherwise free a chunk and request
/// one each time, and the heap searches on from its last block.
fn park_one(b: &mut Builder, head: DataId, chunks: ValueId) -> ValueId {
    let head_at = b.address_of(head);
    let current = b.load(Width::Word, head_at, Offset::Words(0));
    let none = b.constant(W, 0);
    let some = b.compare(Relation::Less, none, chunks);
    let vacant = b.compare(Relation::Equal, current, none);
    let parks = b.binary(Binary::And, some, vacant);
    b.if_(
        parks,
        &[W],
        |b| {
            let block = b.convert(A, chunks);
            let next = b.load(Width::Word, block, NEXT);
            let room = b.constant(W, CAPACITY);
            b.store(Width::Word, block, ROOM, room);
            b.store(Width::Word, block, NEXT, none);
            b.store(Width::Word, head_at, Offset::Words(0), chunks);
            b.yield_(&[next]);
        },
        |b| b.yield_(&[chunks]),
    )[0]
}

#[derive(Clone, Copy)]
struct Bump {
    word: u64,
    payload_offset: u64,
}

fn define_allocate(
    p: &mut Program,
    allocate: FunctionId,
    head: DataId,
    library: &Library,
    bump: Bump,
) {
    let request = library.require(Helper::Allocate);
    if bump.word == 4 {
        define_joined_bump(p, allocate, head, request, bump);
        return;
    }
    let grow = p.declare("region.grow", &[W], &[A]);
    p.mark_cold(grow);
    define_grow(p, grow, head, request, bump);
    p.define(allocate, |b, args| {
        let head_at = b.address_of(head);
        let head = b.load(Width::Word, head_at, Offset::Words(0));
        b.when(head, |b| {
            let block = b.convert(A, head);
            let room = b.load(Width::Word, block, ROOM);
            let short = b.compare(Relation::Less, room, args[0]);
            b.exit_unless(short, |b| reserve(b, block, room, args[0], bump));
        });
        let block = b.call_one(grow, args);
        b.ret(&[block]);
    });
}

// On wasm32 the miss is a call, and keeping the reservation shared also
// saves a function's encoding.
fn define_joined_bump(
    p: &mut Program,
    allocate: FunctionId,
    head: DataId,
    request: FunctionId,
    bump: Bump,
) {
    p.define(allocate, |b, args| {
        let head_at = b.address_of(head);
        let head = b.load(Width::Word, head_at, Offset::Words(0));
        let current = b.convert(A, head);
        let room = b.if_(
            head,
            &[W],
            |b| {
                let room = b.load(Width::Word, current, ROOM);
                b.yield_(&[room]);
            },
            |b| b.yield_(&[head]),
        )[0];
        let short = b.compare(Relation::Less, room, args[0]);
        let chunk = b.if_(
            short,
            &[A, W],
            |b| {
                let block = request_chunk(b, request, bump.word);
                link_chunk(b, block, head_at, head);
                let room = b.constant(W, CAPACITY);
                b.yield_(&[block, room]);
            },
            |b| b.yield_(&[current, room]),
        );
        let left = reserve_room(b, chunk[0], chunk[1], args[0]);
        let prefix = b.constant(W, CHUNK_WORDS * bump.word - bump.payload_offset);
        let offset = b.binary(Binary::Add, prefix, left);
        let result = super::cell::byte_offset(b, chunk[0], offset);
        b.ret(&[result]);
    });
}

fn define_grow(p: &mut Program, grow: FunctionId, head: DataId, request: FunctionId, bump: Bump) {
    p.define(grow, |b, args| {
        let block = request_chunk(b, request, bump.word);
        let head_at = b.address_of(head);
        let previous = b.load(Width::Word, head_at, Offset::Words(0));
        link_chunk(b, block, head_at, previous);
        let room = b.constant(W, CAPACITY);
        reserve(b, block, room, args[0], bump);
    });
}

fn request_chunk(b: &mut Builder, request: FunctionId, word: u64) -> ValueId {
    // The allocator counts a block's first three words itself.
    let bytes = b.constant(W, CAPACITY + (CHUNK_WORDS - 3) * word);
    b.call_one(request, &[bytes])
}

fn link_chunk(b: &mut Builder, block: ValueId, head_at: ValueId, previous: ValueId) {
    b.store(Width::Word, block, NEXT, previous);
    let address = b.convert(W, block);
    b.store(Width::Word, head_at, Offset::Words(0), address);
}

fn reserve_room(b: &mut Builder, block: ValueId, room: ValueId, bytes: ValueId) -> ValueId {
    let left = b.binary(Binary::Sub, room, bytes);
    b.store(Width::Word, block, ROOM, left);
    left
}

fn reserve(b: &mut Builder, block: ValueId, room: ValueId, bytes: ValueId, bump: Bump) {
    let left = reserve_room(b, block, room, bytes);
    let result = super::cell::byte_offset(b, block, left);
    let prefix = b.constant(W, CHUNK_WORDS * bump.word - bump.payload_offset);
    let result = super::cell::byte_offset(b, result, prefix);
    b.ret(&[result]);
}
