//! Prove that sequence buffers have no other owners so legalization can omit
//! runtime uniqueness checks.
//!
//! A loop that rewrites or appends to its buffer can establish uniqueness on
//! entry and reuse it on each iteration. Managed replacements require an
//! exclusive input and still release claims that are not transferred.
//! A replacement can leave fields already stored in its destination alone.
//! Establishing it copies a shared buffer, so a loop does so only for a
//! buffer that a write in place relies on: a loop that only reads its
//! buffer, or reserves room in it, keeps the buffer it was passed.
//!
//! A buffer's count changes only where a value holding it is claimed or
//! given up, which ownership shows as a use of that value. Appending returns
//! a buffer nothing else holds, even where it grows the buffer. So a buffer
//! nothing else holds on entry, carried round only from one append to the
//! next, is one nothing else holds every time round.
//!
//! `calls` follows buffers from one function to another: a buffer that
//! every caller passes unshared needs no test or copy where it is written.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::ownership::{self, OwnedParameters};
use super::{
    Binary, Class, Exit, FunctionId, Op, Program, Range, RegionId, ShapeId, Terminator, ValueId,
};

mod calls;

/// A bounded number no greater than this may be the tag of a case.
const MOST_TAGS: u64 = 255;

#[derive(Default)]
pub(super) struct Unique {
    /// A slot cleared only to take its contents, then filled before
    /// the buffer is observed. Give up its claims but omit the stores.
    /// What the refill keeps was never cleared.
    pub(super) cleared: HashSet<ValueId>,
    /// Each in-place replacement's unchanged leaves, in shape order.
    pub(super) replaced: HashMap<ValueId, Vec<usize>>,
    /// Each replacement's leaves read from the element it replaces, with
    /// nothing written to the buffer since, in shape order: in place or in
    /// a copy, which copies the element too, they hold what they would be
    /// written with.
    pub(super) kept: HashMap<ValueId, Vec<usize>>,
    /// Pushes and appends to a buffer nothing else holds.
    pub(super) grown: HashSet<ValueId>,
    /// Each replacement's leaves holding claims that are read from the
    /// element it replaces, with nothing written to the buffer since, and
    /// with a claim taken for the replacement and held until it: the claim
    /// the element gives up there is the one taken, so neither need be
    /// counted where the replacement is written in place.
    pub(super) kept_claims: HashMap<ValueId, KeptClaims>,
    /// Each loop's buffers made ones nothing else holds on entry.
    pub(super) owned: HashMap<RegionId, Vec<Owned>>,
    /// The parameters whose buffers every caller passes unshared.
    pub(super) unshared: HashSet<ValueId>,
    /// The results, by function and place, whose buffers something else may
    /// hold too.
    pub(super) shared_results: HashSet<(FunctionId, usize)>,
}

pub(super) fn unique(
    source: &Program,
    owned: &OwnedParameters,
    plain: &dyn Fn(ShapeId) -> bool,
) -> Unique {
    // Establish uniqueness with the same copy routine as replacement for that
    // layout, or as appending where the loop appends to the buffer itself.
    let replaced: HashSet<ShapeId> = source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .flat_map(|body| source.walk_within(body))
        .filter_map(|(op, _)| match *op {
            Op::BufferReplace { shape, .. } => Some(shape),
            _ => None,
        })
        .collect();
    let ownable = |shape: ShapeId| plain(shape) && replaced.contains(&shape);
    let mut found = Unique::default();
    let borrows = ownership::Borrows::of(source, owned);
    let mut walks: Vec<Walk<'_>> = source
        .functions
        .iter_enumerated()
        .filter(|(_, function)| function.body().is_some())
        .map(|(id, _)| Walk::of(source, id, owned, &borrows))
        .collect();
    found.shared_results = calls::settle(&mut walks);
    for walk in &walks {
        walk.decide(plain, &ownable, &mut found);
        let unshared = walk
            .params()
            .iter()
            .filter(|param| walk.unshared.contains(param));
        found.unshared.extend(unshared);
    }
    found
}

/// Whether `op` is the empty list in the image, made or known.
fn makes_empty_list(source: &Program, op: Op) -> bool {
    match op {
        Op::BufferEmpty { .. } => true,
        Op::Known(id) => {
            let known = source.known(id);
            known.tag.is_none() && known.count == 0
        }
        _ => false,
    }
}

/// A slot cleared by the replacement `first` for the next one to refill,
/// and the leaves both leave as they were.
struct Cleared {
    first: usize,
    left: Vec<usize>,
}

/// The leaves of a replacement in `buffer`'s elements of `shape` that keep
/// the claim the element held, each with the value read from it.
#[derive(Debug)]
pub(super) struct KeptClaims {
    pub(super) buffer: ValueId,
    pub(super) shape: ShapeId,
    pub(super) leaves: Vec<(usize, ValueId)>,
    /// Where the claim taken for each leaf is.
    pub(super) claims: Vec<Place>,
}

/// An instruction, by its region and its place among that region's.
pub(super) type Place = (RegionId, usize);

/// A loop's buffer made one nothing else holds on entry.
#[derive(Clone, Copy)]
pub(super) struct Owned {
    pub(super) at: Slice,
    pub(super) shape: ShapeId,
    pub(super) by: Rewrite,
}

/// The positions in a loop's state of a buffer, its start and its length.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Slice {
    pub(super) buffer: usize,
    pub(super) start: usize,
    pub(super) len: usize,
}

/// What a loop does to the buffer it owns, which says where a copy puts
/// the elements: at the end of its room for replacing, as a replacement
/// copies, and at the start for appending, as an append does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Rewrite {
    Replacing,
    Appending,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Site {
    position: usize,
    inside: Option<RegionId>,
    path: usize,
}

#[derive(Clone, Copy)]
struct Use {
    site: Site,
    kind: UseKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseKind {
    Borrow,
    Consume,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arm {
    Then,
    Else,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Branch {
    instruction: usize,
    arm: Arm,
}

#[derive(Clone, Copy)]
struct RegionContext {
    within: Option<usize>,
    inside: Option<RegionId>,
    path: usize,
}

#[derive(Clone, Copy)]
enum Def {
    Result(usize, usize),
    Carried(RegionId, usize),
}

type Carried = HashSet<(RegionId, usize)>;

type Fresh = HashMap<ValueId, bool>;

struct Instruction {
    op: Op,
    results: Vec<ValueId>,
    site: Site,
    place: Place,
}

struct Transfer {
    values: Vec<ValueId>,
    site: Site,
}

struct Walk<'a> {
    source: &'a Program,
    function: FunctionId,
    owned: &'a OwnedParameters,
    borrows: &'a ownership::Borrows,
    /// The parameters and call results that are unshared buffers, or the
    /// empty list in the image.
    unshared: HashSet<ValueId>,
    ops: Vec<Instruction>,
    defs: HashMap<ValueId, Def>,
    /// Uses inside a loop cannot move a value defined outside it because later
    /// iterations still need it.
    homes: HashMap<ValueId, Option<RegionId>>,
    uses: HashMap<ValueId, Vec<Use>>,
    paths: Vec<Vec<Branch>>,
    position: usize,
    yields: HashMap<usize, Vec<Transfer>>,
    continues: HashMap<RegionId, Vec<Transfer>>,
    breaks: HashMap<RegionId, Vec<Transfer>>,
    returns: Vec<Transfer>,
    tail_calls: Vec<(FunctionId, Transfer)>,
    loops: HashMap<RegionId, usize>,
}

impl<'a> Walk<'a> {
    fn of(
        source: &'a Program,
        function: FunctionId,
        owned: &'a OwnedParameters,
        borrows: &'a ownership::Borrows,
    ) -> Self {
        let mut walk = Self {
            source,
            function,
            owned,
            borrows,
            unshared: HashSet::default(),
            ops: Vec::new(),
            defs: HashMap::default(),
            homes: HashMap::default(),
            uses: HashMap::default(),
            paths: vec![Vec::new()],
            position: 0,
            yields: HashMap::default(),
            continues: HashMap::default(),
            breaks: HashMap::default(),
            returns: Vec::new(),
            tail_calls: Vec::new(),
            loops: HashMap::default(),
        };
        let homes = walk.params().iter().map(|&param| (param, None));
        walk.homes.extend(homes);
        walk.region(
            walk.body(),
            RegionContext {
                within: None,
                inside: None,
                path: 0,
            },
        );
        walk.assume_unshared();
        walk
    }

    fn body(&self) -> RegionId {
        let function = self.source.function(self.function);
        function
            .body()
            .expect("only a function with a body is walked")
    }

    fn params(&self) -> &'a [ValueId] {
        self.source.values(self.source.region(self.body()).params)
    }

    fn arm(&mut self, path: usize, instruction: usize, arm: Arm) -> usize {
        let mut arms = self.paths[path].clone();
        arms.push(Branch { instruction, arm });
        self.paths.push(arms);
        self.paths.len() - 1
    }

    /// Paths on opposite branches of the same conditional cannot both execute.
    fn exclusive(&self, a: usize, b: usize) -> bool {
        for (x, y) in self.paths[a].iter().zip(&self.paths[b]) {
            if x.instruction != y.instruction {
                return false;
            }
            if x.arm != y.arm {
                return true;
            }
        }
        false
    }

    fn read(&mut self, value: ValueId, site: Site, kind: UseKind) {
        self.uses.entry(value).or_default().push(Use { site, kind });
    }

    fn region(&mut self, region: RegionId, context: RegionContext) {
        let RegionContext { inside, path, .. } = context;
        let ops: Vec<(Op, Vec<ValueId>)> = self
            .source
            .walk(region)
            .map(|(op, results)| (*op, results.to_vec()))
            .collect();
        for (index, (op, results)) in ops.into_iter().enumerate() {
            self.instruction(op, results, (region, index), inside, path);
        }
        self.position += 1;
        let site = Site {
            position: self.position,
            inside,
            path,
        };
        if let Some(terminator) = self.source.region(region).terminator {
            self.leave(terminator, site, context);
        }
    }

    fn instruction(
        &mut self,
        op: Op,
        results: Vec<ValueId>,
        place: Place,
        inside: Option<RegionId>,
        path: usize,
    ) {
        let source = self.source;
        let at = self.ops.len();
        self.position += 1;
        let site = Site {
            position: self.position,
            inside,
            path,
        };
        let mut taken = Vec::new();
        ownership::taken_by(
            source,
            &op,
            &results,
            ownership::Ownership {
                owned: self.owned,
                borrows: self.borrows,
            },
            &mut taken,
        );
        for operand in source.operands(&op) {
            let kind = if matches!(op, Op::Claim { .. }) || taken.contains(&operand) {
                UseKind::Consume
            } else {
                UseKind::Borrow
            };
            self.read(operand, site, kind);
        }
        for (index, &result) in results.iter().enumerate() {
            self.defs.insert(result, Def::Result(at, index));
            self.homes.insert(result, inside);
        }
        self.ops.push(Instruction {
            op,
            results,
            site,
            place,
        });
        self.track_operation(op, at, inside, path);
    }

    fn track_operation(&mut self, op: Op, at: usize, inside: Option<RegionId>, path: usize) {
        let source = self.source;
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for (region, arm) in [(then_region, Arm::Then), (else_region, Arm::Else)] {
                    let path = self.arm(path, at, arm);
                    self.region(
                        region,
                        RegionContext {
                            within: Some(at),
                            inside,
                            path,
                        },
                    );
                }
            }
            Op::Loop { body, .. } => {
                self.loops.insert(body, at);
                let params = source.values(source.region(body).params);
                for (index, &param) in params.iter().enumerate() {
                    self.defs.insert(param, Def::Carried(body, index));
                    self.homes.insert(param, Some(body));
                }
                self.region(
                    body,
                    RegionContext {
                        within: None,
                        inside: Some(body),
                        path,
                    },
                );
            }
            _ => {}
        }
    }

    fn leave(
        &mut self,
        terminator: Terminator,
        site: Site,
        RegionContext { within, inside, .. }: RegionContext,
    ) {
        let leaving = self.source.values(terminator.values).to_vec();
        for &value in &leaving {
            self.read(value, site, UseKind::Consume);
        }
        let exit = Transfer {
            values: leaving,
            site,
        };
        match terminator.exit {
            Exit::Yield => {
                if let Some(at) = within {
                    self.yields.entry(at).or_default().push(exit);
                }
            }
            Exit::Continue => {
                if let Some(body) = inside {
                    self.continues.entry(body).or_default().push(exit);
                }
            }
            Exit::Break => {
                if let Some(body) = inside {
                    self.breaks.entry(body).or_default().push(exit);
                }
            }
            Exit::Return => self.returns.push(exit),
            Exit::TailCall(function) => self.tail_calls.push((function, exit)),
        }
    }

    /// A move must occur in the defining loop, with no other claims or later
    /// reads on a compatible path.
    fn moved(&self, value: ValueId, site: Site) -> bool {
        let Some(uses) = self.uses.get(&value) else {
            return false;
        };
        self.homes.get(&value) == Some(&site.inside)
            && uses
                .iter()
                .filter(|reading| reading.site.position == site.position)
                .count()
                == 1
            && uses.iter().all(|reading| {
                reading.site.position == site.position
                    || self.exclusive(reading.site.path, site.path)
                    || (reading.kind == UseKind::Borrow && reading.site.position < site.position)
            })
    }

    /// Whether what `site` takes as `value` is a buffer nothing else can
    /// see. The empty list in the image counts, since it has no element to
    /// replace and no room, so its first append moves to a new buffer.
    fn passes(&self, value: ValueId, site: Site, carried: &Carried, known: &mut Fresh) -> bool {
        self.is_empty_list(value) || (self.fresh(value, carried, known) && self.moved(value, site))
    }

    /// Cache uniqueness only for one set of assumptions about loop parameters,
    /// so converging paths reuse results safely.
    fn fresh(&self, value: ValueId, carried: &Carried, known: &mut Fresh) -> bool {
        if let Some(&found) = known.get(&value) {
            return found;
        }
        let found = self.is_fresh(value, carried, known);
        known.insert(value, found);
        found
    }

    fn is_fresh(&self, value: ValueId, carried: &Carried, known: &mut Fresh) -> bool {
        if self.unshared.contains(&value) {
            return true;
        }
        match self.defs.get(&value) {
            Some(&Def::Result(at, 0))
                if matches!(
                    self.ops[at].op,
                    Op::BufferReplace { .. }
                        | Op::BufferMove { .. }
                        | Op::BufferReserve { .. }
                        | Op::BufferPush { .. }
                        | Op::BufferAppend { .. }
                ) =>
            {
                true
            }
            Some(&Def::Result(at, index)) => {
                let exits = match self.ops[at].op {
                    Op::If { .. } => self.yields.get(&at),
                    Op::Loop { body, .. } => self.breaks.get(&body),
                    _ => return false,
                };
                exits.is_some_and(|exits| {
                    exits.iter().all(|Transfer { values, site }| {
                        self.passes(values[index], *site, carried, known)
                    })
                })
            }
            Some(&Def::Carried(body, index)) => carried.contains(&(body, index)),
            None => false,
        }
    }

    fn initial(&self, body: RegionId, index: usize) -> (ValueId, Site) {
        let Instruction { op, site, .. } = &self.ops[self.loops[&body]];
        let Op::Loop { initial, .. } = *op else {
            unreachable!("a loop's body belongs to a loop");
        };
        (self.source.values(initial)[index], *site)
    }

    fn shape(&self, buffer: ValueId) -> Option<ShapeId> {
        self.ops
            .iter()
            .find_map(|instruction| match instruction.op {
                Op::BufferField {
                    buffer: read,
                    shape,
                    ..
                } if read == buffer => Some(shape),
                Op::BufferReplace { operands, shape }
                | Op::BufferPush { operands, shape }
                | Op::BufferAppend { operands, shape }
                    if self.source.values(operands)[0] == buffer =>
                {
                    Some(shape)
                }
                _ => None,
            })
    }

    fn decide(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        ownable: &dyn Fn(ShapeId) -> bool,
        found: &mut Unique,
    ) {
        let slices = self.candidates(plain, ownable);
        let mut carried = self.private_loops(plain, &slices);
        // Removing from the set leaves the rest in the order they had, which
        // is the order a loop's buffers are copied in.
        let relied = self.relied_on(plain, &carried);
        carried.retain(|buffer| relied.contains(buffer));
        let mut known = Fresh::default();
        for &(body, index) in &carried {
            let (entered, site) = self.initial(body, index);
            if self.passes(entered, site, &carried, &mut known) {
                continue;
            }
            let param = self.source.values(self.source.region(body).params)[index];
            let by = self.rewrite(param);
            let (at, shape) = slices[&(body, index)];
            found
                .owned
                .entry(body)
                .or_default()
                .push(Owned { at, shape, by });
        }
        // A push finds for itself whether its buffer is shared, so a loop
        // that only pushes is worth no copy on entry: it goes without the
        // test where its buffer comes unshared.
        let carried = self.settled(slices.keys().copied().collect(), |buffer| {
            carried.contains(&buffer)
        });
        self.written_in_place(plain, &carried, &mut Fresh::default(), found);
    }

    fn private_loops(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        slices: &HashMap<(RegionId, usize), (Slice, ShapeId)>,
    ) -> Carried {
        // Never insert an entry copy for a managed table. Its
        // incoming buffer and every back edge must be private.
        self.settled(slices.keys().copied().collect(), |buffer| {
            plain(slices[&buffer].1)
        })
    }

    /// Those of `carried` that are unshared on every iteration, where each
    /// is unshared on entry or `may_copy` says to copy it there.
    fn settled(
        &self,
        mut carried: Carried,
        may_copy: impl Fn((RegionId, usize)) -> bool,
    ) -> Carried {
        // Start by assuming carried buffers are unique. Remove invalid
        // assumptions until the set stabilizes.
        loop {
            let mut known = Fresh::default();
            let kept: Carried = carried
                .iter()
                .copied()
                .filter(|&(body, index)| {
                    let (input, site) = self.initial(body, index);
                    let is_entered_unshared = self.passes(input, site, &carried, &mut known);
                    (is_entered_unshared
                        || (may_copy((body, index)) && self.changes_every_round(body, index)))
                        && self.carries_its_own(body, index, &carried, &mut known)
                })
                .collect();
            if kept == carried {
                return carried;
            }
            carried = kept;
        }
    }

    /// The buffers of `carried` whose uniqueness a write in place relies
    /// on: the buffer of such a write, followed back through the arms of a
    /// conditional and out of a loop, and then the buffer each of these
    /// enters its loop as or continues from. A loop that only reads its
    /// buffer, or passes it to writes that test or copy it themselves,
    /// relies on none, and establishing uniqueness on its entry would copy
    /// a shared buffer for nothing. The result assumes only its own
    /// members, so each of them still carries its own buffer.
    fn relied_on(&self, plain: &dyn Fn(ShapeId) -> bool, carried: &Carried) -> Carried {
        let mut known = Fresh::default();
        let mut pending: Vec<ValueId> = self
            .ops
            .iter()
            .filter(|instruction| !matches!(instruction.op, Op::BufferPush { .. }))
            .filter_map(|instruction| self.in_place(instruction, plain, carried, &mut known))
            .collect();
        let mut seen = HashSet::default();
        let mut relied = Carried::default();
        // Every value reached is unique while `carried` are, so each is a
        // write's result or leads only to buffers of `carried`.
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            match self.defs.get(&value) {
                Some(&Def::Result(at, index)) => {
                    let exits = match self.ops[at].op {
                        Op::If { .. } => self.yields.get(&at),
                        Op::Loop { body, .. } => self.breaks.get(&body),
                        _ => None,
                    };
                    pending.extend(exits.into_iter().flatten().map(|exit| exit.values[index]));
                }
                Some(&Def::Carried(body, index)) => {
                    relied.insert((body, index));
                    // A buffer that may be shared on entry is copied there,
                    // so nothing relies on where it came from.
                    let (entered, site) = self.initial(body, index);
                    if self.passes(entered, site, carried, &mut known) {
                        pending.push(entered);
                    }
                    let rounds = self.continues.get(&body).into_iter().flatten();
                    pending.extend(rounds.map(|round| round.values[index]));
                }
                None => {}
            }
        }
        relied
    }

    /// Each replacement, push and append written in place, its buffer one
    /// nothing else holds.
    fn written_in_place(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        carried: &Carried,
        known: &mut Fresh,
        found: &mut Unique,
    ) {
        for (at, instruction) in self.ops.iter().enumerate() {
            let result = instruction.results.first();
            if let Op::BufferReplace { operands, shape } = instruction.op {
                self.keeps(at, operands, shape, plain, found);
            }
            if self.in_place(instruction, plain, carried, known).is_none() {
                continue;
            }
            let result = *result.expect("a write answers its buffer");
            if matches!(instruction.op, Op::BufferReplace { .. }) {
                let unchanged = found.kept.get(&result).cloned().unwrap_or_default();
                found.replaced.insert(result, unchanged);
            } else {
                found.grown.insert(result);
            }
        }
    }

    /// Note what the replacement `at` leaves as it was, and the claims it
    /// need not take for that.
    fn keeps(
        &self,
        at: usize,
        operands: Range,
        shape: ShapeId,
        plain: &dyn Fn(ShapeId) -> bool,
        found: &mut Unique,
    ) {
        let replaced = self.source.values(operands);
        let (buffer, result) = (replaced[0], self.ops[at].results[0]);
        let unchanged = self.unchanged_fields(at, replaced, &replaced[4..], shape);
        if !unchanged.is_empty() {
            found.kept.insert(result, unchanged);
        }
        if plain(shape) {
            return;
        }
        let kept =
            if let Some(Cleared { first, left }) = self.cleared(at, operands, shape, &found.kept) {
                let kept = self.claims_left(first, at, operands, shape, &left);
                found.cleared.insert(buffer);
                found.replaced.insert(result, left.clone());
                found.kept.insert(result, left);
                kept
            } else {
                self.kept_claims(at, operands, shape)
            };
        let (leaves, claims): (Vec<_>, Vec<_>) = kept.into_iter().unzip();
        if !leaves.is_empty() {
            let kept = KeptClaims {
                buffer,
                shape,
                leaves,
                claims,
            };
            found.kept_claims.insert(result, kept);
        }
    }

    /// Updating a nested list takes the element out, changes a field and
    /// puts the element back. The first replacement returns an exclusive
    /// buffer. Its only use must refill the same slot, so whatever comes
    /// between them, a call or a loop, cannot see what the slot holds, and
    /// every managed field between the writes must be immortal or, by
    /// `kept`, left as it was by both. A field with no claim need only be
    /// put back as it was before the first.
    fn cleared(
        &self,
        at: usize,
        operands: Range,
        shape: ShapeId,
        kept: &HashMap<ValueId, Vec<usize>>,
    ) -> Option<Cleared> {
        let args = self.source.values(operands);
        let buffer = args[0];
        let Def::Result(first, 0) = *self.defs.get(&buffer)? else {
            return None;
        };
        let clear = &self.ops[first];
        let Op::BufferReplace {
            operands,
            shape: old,
        } = clear.op
        else {
            return None;
        };
        let previous = self.source.values(operands);
        if old != shape
            || clear.place.0 != self.ops[at].place.0
            || clear.results[1] != args[1]
            || previous[3] != args[3]
            || self.uses.get(&buffer)?.len() != 1
        {
            return None;
        }
        let mut left = kept.get(&buffer).cloned().unwrap_or_default();
        left.retain(|&leaf| previous[4 + leaf] == args[4 + leaf]);
        let classes = self.source.shaped(shape);
        let put_back = self.unchanged_fields(first, previous, &args[4..], shape);
        left.extend(
            put_back
                .into_iter()
                .filter(|&leaf| !ownership::managed(classes[leaf])),
        );
        left.sort_unstable();
        left.dedup();
        self.empty_claims(&previous[4..], shape, &left)
            .then_some(Cleared { first, left })
    }

    /// Whether each of `leaves` that may hold a claim holds none or is one
    /// of those `left`.
    fn empty_claims(&self, leaves: &[ValueId], shape: ShapeId, left: &[usize]) -> bool {
        leaves
            .iter()
            .zip(self.source.shaped(shape))
            .enumerate()
            .all(|(leaf, (&v, &class))| {
                !ownership::managed(class)
                    || left.contains(&leaf)
                    || matches!(self.definition(v), Some(Op::BufferEmpty { .. }))
            })
    }

    /// The claims taken for the replacement `at` to the leaves `left` in
    /// their slot since before the replacement `first` cleared it: the slot
    /// holds its own claim to each throughout.
    fn claims_left(
        &self,
        first: usize,
        at: usize,
        operands: Range,
        shape: ShapeId,
        left: &[usize],
    ) -> Vec<((usize, ValueId), Place)> {
        let fields = &self.source.values(operands)[4..];
        let classes = self.source.shaped(shape);
        left.iter()
            .filter(|&&leaf| ownership::managed(classes[leaf]))
            .filter(|&&leaf| {
                fields
                    .iter()
                    .filter(|&&field| field == fields[leaf])
                    .count()
                    == 1
            })
            .filter_map(|&leaf| {
                let claim = self.claim_for(fields[leaf], Some(first), at)?;
                Some(((leaf, fields[leaf]), claim))
            })
            .collect()
    }

    /// The buffer of `instruction`, where that is a replacement, a push or
    /// an append written with no count test: its buffer one nothing else
    /// holds that it is the last to use.
    fn in_place(
        &self,
        instruction: &Instruction,
        plain: &dyn Fn(ShapeId) -> bool,
        carried: &Carried,
        known: &mut Fresh,
    ) -> Option<ValueId> {
        let (Op::BufferReplace { operands, shape }
        | Op::BufferPush { operands, shape }
        | Op::BufferAppend { operands, shape }) = instruction.op
        else {
            return None;
        };
        let buffer = self.source.values(operands)[0];
        let alone = self.fresh(buffer, carried, known) && self.moved(buffer, instruction.site);
        (alone && (plain(shape) || matches!(instruction.op, Op::BufferReplace { .. })))
            .then_some(buffer)
    }

    /// Which of `fields` the replacement `at`, given `replaced`, finds in
    /// the element it writes over: those read from there, with nothing
    /// written to the buffer since.
    fn unchanged_fields(
        &self,
        at: usize,
        replaced: &[ValueId],
        fields: &[ValueId],
        shape: ShapeId,
    ) -> Vec<usize> {
        let &[buffer, start, len, index, ..] = replaced else {
            unreachable!("a replacement names a sequence and index");
        };
        let first = self.unwritten_from(at);
        let element = (buffer, start, self.clamped(index, len), shape);
        fields
            .iter()
            .zip(self.source.shaped(shape))
            .enumerate()
            .filter_map(|(leaf, (&value, &class))| {
                let read = self.element_read(value, leaf, element)?;
                let held = self.source.class(value);
                // A list is held alike whatever its elements are.
                let alike = held == class
                    || (ownership::managed(class)
                        && std::mem::discriminant(&held) == std::mem::discriminant(&class));
                (read >= first && read < at && alike).then_some(leaf)
            })
            .collect()
    }

    /// The first instruction with no write to any buffer between it and
    /// the one `at`. Taking and giving up a claim writes no buffer, and a
    /// write in the other arm of a branch around `at` is not between them.
    fn unwritten_from(&self, at: usize) -> usize {
        let path = self.ops[at].site.path;
        self.ops[..at]
            .iter()
            .rposition(|instruction| {
                is_buffer_read_barrier(instruction.op)
                    && !self.exclusive(instruction.site.path, path)
                    && !matches!(instruction.op, Op::Claim { .. } | Op::Release { .. })
            })
            .map_or(0, |previous| previous + 1)
    }

    /// The leaves of the replacement `at` holding claims whose value is
    /// read from the element replaced, with nothing written to the buffer
    /// since, as [`Self::unchanged_fields`] finds, each with the claim
    /// taken for it, where [`Self::claim_for`] finds one.
    fn kept_claims(
        &self,
        at: usize,
        operands: Range,
        shape: ShapeId,
    ) -> Vec<((usize, ValueId), Place)> {
        let &[buffer, start, len, index, ref fields @ ..] = self.source.values(operands) else {
            unreachable!("a replacement names a sequence and index");
        };
        let first = self.unwritten_from(at);
        let element = (buffer, start, self.clamped(index, len), shape);
        fields
            .iter()
            .zip(self.source.shaped(shape))
            .enumerate()
            .filter(|&(_, (_, &class))| ownership::managed(class))
            .filter_map(|(leaf, (&value, &class))| {
                // Clearing a field transfers its old claim to the value
                // read out of it. On the shared path replace_keeping
                // reclaims that value after copying the buffer.
                if matches!(self.definition(value), Some(Op::BufferEmpty { .. })) {
                    return (first..at).rev().find_map(|read| {
                        let &[held] = self.ops[read].results.as_slice() else {
                            return None;
                        };
                        self.element_read(held, leaf, element)?;
                        if !matches!(self.source.class(held), Class::Buffer(_)) {
                            return None;
                        }
                        let claim = self.claim_for(held, None, at)?;
                        Some(((leaf, held), claim))
                    });
                }
                let read = self.element_read(value, leaf, element)?;
                let passed = fields.iter().filter(|&&field| field == value).count();
                let alike = std::mem::discriminant(&self.source.class(value))
                    == std::mem::discriminant(&class);
                let claim = self.claim_for(value, None, at)?;
                (read >= first && alike && passed == 1).then_some(((leaf, value), claim))
            })
            .collect()
    }

    /// The claim to `value` taken for the instruction `at` to take: the
    /// last one before it where every way on from it reaches `at` with the
    /// claim still held, nothing between having taken it or given it up.
    /// The claim the replaced element gives up there is that one. Where
    /// `first` takes a claim too, before `at`, the last one is for that and
    /// the one before it for `at`.
    fn claim_for(&self, value: ValueId, first: Option<usize>, at: usize) -> Option<Place> {
        let taken = self.ops[at].site;
        let mut claims = (0..first.unwrap_or(at)).rev().filter(
            |&at| matches!(self.ops[at].op, Op::Claim { value: claimed } if claimed == value),
        );
        let passed = match first {
            Some(first) => vec![
                self.ops[first].site.position,
                self.ops[claims.next()?].site.position,
            ],
            None => vec![],
        };
        let claim = claims.next()?;
        let claimed = self.ops[claim].site;
        let held = (claimed.inside, claimed.path) == (taken.inside, taken.path)
            && !self.ops[claim + 1..at].iter().any(|instruction| {
                matches!(instruction.op, Op::Release { value: given } if given == value)
            })
            && self.uses.get(&value)?.iter().all(|reading| {
                reading.kind == UseKind::Borrow
                    || reading.site.position <= claimed.position
                    || reading.site.position >= taken.position
                    || passed.contains(&reading.site.position)
            });
        held.then_some(self.ops[claim].place)
    }

    /// Where `value` is read, where that is leaf `leaf` of the element at
    /// `position` of the sequence from `start` of `buffer`, of `shape`.
    fn element_read(
        &self,
        value: ValueId,
        leaf: usize,
        (buffer, start, position, shape): (ValueId, ValueId, ValueId, ShapeId),
    ) -> Option<usize> {
        let Def::Result(read, 0) = *self.defs.get(&value)? else {
            return None;
        };
        let Op::BufferField {
            buffer: from,
            start: at,
            index: field,
            shape: read_shape,
        } = self.ops[read].op
        else {
            return None;
        };
        (from == buffer
            && read_shape == shape
            && usize::try_from(field) == Ok(leaf)
            && self.is_element_position(at, start, position))
        .then_some(read)
    }

    fn definition(&self, value: ValueId) -> Option<Op> {
        match *self.defs.get(&value)? {
            Def::Result(at, 0) => Some(self.ops[at].op),
            _ => None,
        }
    }

    /// The index a replacement at `index` writes: where `index` is the
    /// least of `len` and another value, as an update clamps it, that
    /// other value, since a replacement is only ever within the sequence.
    fn clamped(&self, index: ValueId, len: ValueId) -> ValueId {
        let Some(Op::If {
            then_region,
            else_region,
            ..
        }) = self.definition(index)
        else {
            return index;
        };
        match (
            self.source.yielded(then_region),
            self.source.yielded(else_region),
        ) {
            (Some(&[a]), Some(&[b])) if a == len => b,
            (Some(&[a]), Some(&[b])) if b == len => a,
            _ => index,
        }
    }

    fn is_element_position(&self, position: ValueId, start: ValueId, index: ValueId) -> bool {
        let is_zero = |value| self.source.constant_value(value) == Some(0);
        // A constant index is written afresh wherever it is read.
        let same = |a: ValueId, b: ValueId| {
            a == b
                || matches!(
                    (self.definition(a), self.definition(b)),
                    (Some(Op::Constant { value: a }), Some(Op::Constant { value: b })) if a == b
                )
        };
        (position == start && is_zero(index))
            || (position == index && is_zero(start))
            || (self.source.class(position) == Class::Word
                && matches!(self.definition(position),
                    Some(Op::Binary { op: Binary::Add, left, right })
                    if (same(left, start) && same(right, index))
                        || (same(right, start) && same(left, index))))
    }

    fn candidates(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        ownable: &dyn Fn(ShapeId) -> bool,
    ) -> HashMap<(RegionId, usize), (Slice, ShapeId)> {
        let source = self.source;
        let mut slices = HashMap::default();
        for (body, index) in self.loop_buffers() {
            let params = source.values(source.region(body).params);
            let param = params[index];
            let grows = || {
                self.writes(param, |op| {
                    matches!(op, Op::BufferPush { .. } | Op::BufferAppend { .. })
                })
            };
            let owns = |shape: ShapeId| {
                ownable(shape)
                    || if plain(shape) {
                        grows()
                    } else {
                        self.writes(param, |op| matches!(op, Op::BufferReplace { .. }))
                    }
            };
            if let Some(slice) = self.slice(params, index)
                && let Some(shape) = self.shape(param).filter(|&shape| owns(shape))
                && self.is_always_a_slice(body, slice)
            {
                slices.insert((body, index), (slice, shape));
            }
        }
        slices
    }

    /// The buffers each loop carries with a claim. One it borrows has none
    /// for the loop to take, so it is never unshared.
    fn loop_buffers(&self) -> impl Iterator<Item = (RegionId, usize)> + '_ {
        self.loops.keys().flat_map(|&body| {
            let params = self.source.values(self.source.region(body).params);
            params
                .iter()
                .zip(self.borrows.of_loop(body))
                .enumerate()
                .filter(|&(_, (&param, is_borrowed))| {
                    !is_borrowed && matches!(self.source.class(param), Class::Buffer(_))
                })
                .map(move |(index, _)| (body, index))
        })
    }

    /// Where `params` hold the start and length of the buffer at `index`.
    /// A list carried whole holds them in the two places after its buffer,
    /// but one carried inside a `Result` holds them before it; a write to
    /// the buffer names them, and where none names one, it is in its place
    /// in a list carried whole.
    fn slice(&self, params: &[ValueId], index: usize) -> Option<Slice> {
        let buffer = params[index];
        let position = |value: ValueId| params.iter().position(|&param| param == value);
        let mut named: [Option<usize>; 2] = [None, None];
        for operands in self
            .ops
            .iter()
            .filter_map(|instruction| match instruction.op {
                Op::BufferPush { operands, .. }
                | Op::BufferAppend { operands, .. }
                | Op::BufferReplace { operands, .. } => {
                    let operands = self.source.values(operands);
                    (operands[0] == buffer).then_some([operands[1], operands[2]])
                }
                _ => None,
            })
        {
            for (known, operand) in named.iter_mut().zip(operands) {
                let Some(at) = position(operand) else {
                    continue;
                };
                if known.replace(at).is_some_and(|before| before != at) {
                    return None;
                }
            }
        }
        let start = named[0].unwrap_or(index + 1);
        let slice = Slice {
            buffer: index,
            start,
            len: named[1].unwrap_or(start + 1),
        };
        let word = |at: usize| {
            at != index
                && params.get(at).is_some_and(|&param| {
                    self.source
                        .class(param)
                        .fits(Class::Word, self.source.word())
                })
        };
        (slice.start != slice.len && word(slice.start) && word(slice.len)).then_some(slice)
    }

    /// Whether the words at `slice` are its list's start and length however
    /// the loop is entered. A loop over a type with several cases keeps their
    /// fields in the same places, so one case can hold a number where another
    /// holds where its list starts. Copying the buffer on entry would then
    /// read a list that is not there, and write zero over the number.
    fn is_always_a_slice(&self, body: RegionId, slice: Slice) -> bool {
        let params = self.source.values(self.source.region(body).params);
        let [buffer, start, len] = [slice.buffer, slice.start, slice.len].map(|at| params[at]);
        let reads: Vec<Site> = self
            .ops
            .iter()
            .filter(|instruction| self.reads_slice(instruction.op, buffer, start))
            .map(|instruction| instruction.site)
            .collect();
        // Handing on the list whole does not read where it starts.
        let whole: HashSet<usize> = self.positions(buffer).collect();
        let mut starts = self.uses.get(&start).into_iter().flatten();
        starts.all(|used| {
            whole.contains(&used.site.position)
                || reads
                    .iter()
                    .any(|read| !self.exclusive(read.path, used.site.path))
        }) && self.ops.iter().all(|instruction| {
            !self.tells_cases_apart(instruction.op, body, [start, len])
                || reads
                    .iter()
                    .any(|&read| self.always_before(read, instruction.site))
        })
    }

    /// Whether whatever reaches `then` has gone past `first`.
    fn always_before(&self, first: Site, then: Site) -> bool {
        first.position < then.position && self.paths[then.path].starts_with(&self.paths[first.path])
    }

    fn positions(&self, value: ValueId) -> impl Iterator<Item = usize> + '_ {
        let uses = self.uses.get(&value).into_iter().flatten();
        uses.map(|used| used.site.position)
    }

    /// Whether `op` reads or writes the elements of `buffer`, or is a loop that
    /// does so from `start`.
    fn reads_slice(&self, op: Op, buffer: ValueId, start: ValueId) -> bool {
        let operands: Vec<_> = self.source.operands(&op).collect();
        if let Op::Loop { body, .. } = op {
            let place = |value| operands.iter().position(|&operand| operand == value);
            let (Some(at), Some(from)) = (place(buffer), place(start)) else {
                return false;
            };
            let params = self.source.values(self.source.region(body).params);
            return self
                .slice(params, at)
                .is_some_and(|slice| slice.start == from && self.is_always_a_slice(body, slice));
        }
        operands.first() == Some(&buffer) && operands.len() > 1
    }

    /// Whether `op` is a branch that tests a tag that the loop of `body`
    /// carries: a number as small as one, other than a word of `slice`, that
    /// no round counts with.
    fn tells_cases_apart(&self, op: Op, body: RegionId, slice: [ValueId; 2]) -> bool {
        let Op::If { condition, .. } = op else {
            return false;
        };
        let tested = match self.definition(condition) {
            Some(Op::Compare { left, right, .. }) => vec![left, right],
            Some(Op::Convert { value, .. }) => vec![value],
            _ => vec![condition],
        };
        tested.into_iter().any(|value| {
            let Some(&Def::Carried(of, index)) = self.defs.get(&value) else {
                return false;
            };
            of == body
                && !slice.contains(&value)
                && matches!(self.source.class(value), Class::Bounded(bounds)
                    if bounds.high.is_some_and(|high| high <= MOST_TAGS))
                && !self.counts_with(body, index)
        })
    }

    /// Whether a round of the loop of `body` passes on what it has worked out
    /// for the parameter at `index`.
    fn counts_with(&self, body: RegionId, index: usize) -> bool {
        let mut rounds = self.continues.get(&body).into_iter().flatten();
        rounds.any(|round| {
            matches!(
                self.definition(round.values[index]),
                Some(Op::Binary { .. })
            )
        })
    }

    fn rewrite(&self, buffer: ValueId) -> Rewrite {
        let appends = self.writes(buffer, |op| matches!(op, Op::BufferAppend { .. }));
        let replaces = self.writes(buffer, |op| matches!(op, Op::BufferReplace { .. }));
        if appends && !replaces {
            Rewrite::Appending
        } else {
            Rewrite::Replacing
        }
    }

    /// Whether an instruction `kind` says of writes `buffer`.
    fn writes(&self, buffer: ValueId, kind: impl Fn(Op) -> bool) -> bool {
        self.ops.iter().any(|instruction| match instruction.op {
            op @ (Op::BufferPush { operands, .. }
            | Op::BufferAppend { operands, .. }
            | Op::BufferReplace { operands, .. }) => {
                kind(op) && self.source.values(operands)[0] == buffer
            }
            _ => false,
        })
    }

    fn is_empty_list(&self, value: ValueId) -> bool {
        matches!(self.defs.get(&value), Some(&Def::Result(at, 0))
            if makes_empty_list(self.source, self.ops[at].op))
    }

    /// Whether no iteration passes on the buffer as it came. A loop that
    /// may never write its buffer is not worth a copy on entry.
    fn changes_every_round(&self, body: RegionId, index: usize) -> bool {
        let param = self.source.values(self.source.region(body).params)[index];
        let mut rounds = self.continues.get(&body).into_iter().flatten();
        rounds.all(|round| round.values[index] != param)
    }

    fn carries_its_own(
        &self,
        body: RegionId,
        index: usize,
        carried: &Carried,
        known: &mut Fresh,
    ) -> bool {
        let mut rounds = self.continues.get(&body).into_iter().flatten();
        rounds.all(|Transfer { values, site }| self.passes(values[index], *site, carried, known))
    }
}

const fn is_buffer_read_barrier(op: Op) -> bool {
    // The walk visits both arms, so a write in either is a barrier past the
    // branch. A loop is a barrier even before its first instruction, which
    // can run again.
    !matches!(
        op,
        Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::AddressOf(_)
            | Op::Known(_)
            | Op::BufferEmpty { .. }
            | Op::CellTag { .. }
            | Op::CellField { .. }
            | Op::BufferAt { .. }
            | Op::BufferField { .. }
            | Op::BufferDifference { .. }
            | Op::Keep { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Load { .. }
            | Op::Shift { .. }
            | Op::Convert { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::SwapBytes { .. }
            | Op::Truncate { .. }
            | Op::If { .. }
    )
}

#[cfg(test)]
#[path = "uniqueness_tests.rs"]
mod tests;
