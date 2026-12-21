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

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::ownership;
use super::{Binary, Class, Exit, Op, Program, Range, RegionId, ShapeId, ValueId};

#[derive(Default)]
struct Delay {
    releases: Vec<Place>,
    retain: Vec<RegionId>,
}

#[derive(Default)]
pub(super) struct Unique {
    /// Fields handed directly from a private table to a loop parameter.
    /// Their stale bytes are overwritten without releasing another claim.
    pub(super) taken: HashMap<ValueId, Vec<usize>>,
    pub(super) cancelled: HashSet<Place>,
    pub(super) delayed: HashMap<RegionId, Vec<ValueId>>,
    /// Nested lists whose duplicate references can be removed at loop entry.
    pub(super) detached: HashMap<RegionId, Vec<Detached>>,
    /// A slot cleared only to take its contents, then filled before
    /// the buffer is observed. Give up its claims but omit the stores.
    pub(super) cleared: HashSet<ValueId>,
    /// Each in-place replacement's unchanged leaves, in shape order.
    pub(super) replaced: HashMap<ValueId, Vec<usize>>,
    /// Each replacement's leaves read from the element it replaces, with
    /// nothing written to the buffer since, in shape order: in place or in
    /// a copy, which copies the element too, they hold what they would be
    /// written with.
    pub(super) kept: HashMap<ValueId, Vec<usize>>,
    /// Appends to a buffer nothing else holds.
    pub(super) appended: HashSet<ValueId>,
    /// Each replacement's leaves holding claims that are read from the
    /// element it replaces, with nothing written to the buffer since, and
    /// with a claim taken for the replacement and held until it: the claim
    /// the element gives up there is the one taken, so neither need be
    /// counted where the replacement is written in place.
    pub(super) kept_claims: HashMap<ValueId, KeptClaims>,
    /// Each loop's buffers made ones nothing else holds on entry.
    pub(super) owned: HashMap<RegionId, Vec<Owned>>,
}

/// A field of a private table also carried separately by a loop.
/// The table's copy is dead on entry and would force the nested
/// list to copy every time the loop writes to it.
pub(super) struct Detached {
    pub buffer: ValueId,
    pub start: ValueId,
    pub index: ValueId,
    pub shape: ShapeId,
    pub field: usize,
    pub inner: ShapeId,
    pub value: ValueId,
}

pub(super) fn unique(
    source: &Program,
    owned: &[Vec<bool>],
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
    let empty = always_empty(source);
    for function in source.functions() {
        if let Some(body) = function.body() {
            let mut walk = Walk::new(source, owned, &borrows, &empty);
            walk.region(
                body,
                RegionContext {
                    within: None,
                    inside: None,
                    path: 0,
                },
            );
            walk.decide(plain, &ownable, &mut found);
        }
    }
    found
}

/// The parameters every call passes the empty list in the image, which
/// has no room, so its first append makes a buffer nothing else holds.
fn always_empty(source: &Program) -> HashSet<ValueId> {
    let bodies = || source.functions().iter().filter_map(super::Function::body);
    let empties: HashSet<ValueId> = bodies()
        .flat_map(|body| source.walk_within(body))
        .filter(|(op, _)| makes_empty_list(source, **op))
        .flat_map(|(_, results)| results.iter().copied())
        .collect();
    let mut passed: Vec<Option<Vec<bool>>> = vec![None; source.functions().len()];
    for (op, _) in bodies().flat_map(|body| source.walk_within(body)) {
        let Op::Call { function, args, .. } = *op else {
            continue;
        };
        let args = source.values(args);
        let each = passed[function.index()].get_or_insert_with(|| vec![true; args.len()]);
        for (empty, arg) in each.iter_mut().zip(args) {
            *empty &= empties.contains(arg);
        }
    }
    source
        .functions()
        .iter()
        .zip(passed)
        .filter_map(|(function, passed)| Some((function.body()?, passed?)))
        .flat_map(|(body, passed)| {
            let params = source.values(source.region(body).params);
            params
                .iter()
                .zip(passed)
                .filter(|&(_, empty)| empty)
                .map(|(&param, _)| param)
                .collect::<Vec<_>>()
        })
        .collect()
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

#[derive(Clone, Copy)]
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
    owned: &'a [Vec<bool>],
    borrows: &'a ownership::Borrows,
    /// The parameters every caller passes the empty list.
    empty: &'a HashSet<ValueId>,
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
    loops: HashMap<RegionId, usize>,
}

impl<'a> Walk<'a> {
    fn new(
        source: &'a Program,
        owned: &'a [Vec<bool>],
        borrows: &'a ownership::Borrows,
        empty: &'a HashSet<ValueId>,
    ) -> Self {
        Self {
            source,
            owned,
            borrows,
            empty,
            ops: Vec::new(),
            defs: HashMap::default(),
            homes: HashMap::default(),
            uses: HashMap::default(),
            paths: vec![Vec::new()],
            position: 0,
            yields: HashMap::default(),
            continues: HashMap::default(),
            breaks: HashMap::default(),
            loops: HashMap::default(),
        }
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
        terminator: super::Terminator,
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
            Exit::Return | Exit::TailCall(_) => {}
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
                        self.fresh(values[index], carried, known)
                            && self.moved(values[index], *site)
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
                Op::BufferReplace { operands, shape } | Op::BufferAppend { operands, shape }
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
        // Start by assuming carried buffers are unique. Remove invalid
        // assumptions until the set stabilizes.
        let slices = self.candidates(plain, ownable);
        let mut carried: Carried = slices.keys().copied().collect();
        loop {
            let mut known = Fresh::default();
            let kept: Carried = carried
                .iter()
                .copied()
                .filter(|&(body, index)| {
                    let (_, shape) = slices[&(body, index)];
                    let (input, site) = self.initial(body, index);
                    // Never insert an entry copy for a managed table. Its
                    // incoming buffer and every back edge must be private.
                    let private = !plain(shape);
                    (!private || self.fresh(input, &carried, &mut known) && self.moved(input, site))
                        && self.carries_its_own(body, index, &carried, &mut known, private)
                })
                .collect();
            if kept == carried {
                break;
            }
            carried = kept;
        }
        // Removing from the set leaves the rest in the order they had, which
        // is the order a loop's buffers are copied in.
        let relied = self.relied_on(plain, &carried);
        carried.retain(|buffer| relied.contains(buffer));
        let mut known = Fresh::default();
        for &(body, index) in &carried {
            let (entered, site) = self.initial(body, index);
            if self.fresh(entered, &carried, &mut known) && self.moved(entered, site) {
                continue;
            }
            let param = self.source.values(self.source.region(body).params)[index];
            let by = self.rewrite(param);
            // An empty list in the image has no room, so its first append
            // makes the buffer one nothing else holds.
            if by == Rewrite::Appending && self.is_empty_list(entered) {
                continue;
            }
            let (at, shape) = slices[&(body, index)];
            found
                .owned
                .entry(body)
                .or_default()
                .push(Owned { at, shape, by });
        }
        self.written_in_place(plain, &carried, &mut known, found);
        for (&body, &at) in &self.loops {
            let Op::Loop { initial, .. } = self.ops[at].op else {
                unreachable!()
            };
            let args = self.source.values(initial);
            for (slot, &buffer) in args.iter().enumerate() {
                if !matches!(self.source.class(buffer), Class::Buffer(_)) {
                    continue;
                }
                if let Some(mut fields) = self.detach(body, at, args, slot, buffer)
                    && !fields.is_empty()
                {
                    let table = self.source.values(self.source.region(body).params)[slot];
                    let (arm, pos) = self.ops[at].place;
                    // An extra claim delayed to this loop's entry would
                    // immediately be released by detach. Pass the table's
                    // claim instead. Leaving stale bytes is safe only if
                    // no replacement can copy them or visit their claims.
                    if self
                        .source
                        .walk(arm)
                        .take(pos)
                        .all(|(op, _)| matches!(op, Op::Constant { .. }))
                        && let Some(delayed) = found.delayed.get_mut(&arm)
                        && self.uses[&table].iter().all(|usage| {
                            let Ok(i) = self
                                .ops
                                .binary_search_by_key(&usage.site.position, |op| op.site.position)
                            else {
                                return true; // Unchanged continue, checked by detach.
                            };
                            !matches!(self.ops[i].op, Op::BufferReplace { .. })
                                || found.replaced.contains_key(&self.ops[i].results[0])
                        })
                    {
                        fields.retain(|field| {
                            let Some(i) = delayed.iter().position(|&v| v == field.value) else {
                                return true;
                            };
                            delayed.remove(i);
                            found.taken.entry(table).or_default().push(field.field);
                            false
                        });
                    }
                    if !fields.is_empty() {
                        found.detached.entry(body).or_default().extend(fields);
                    }
                }
            }
        }
    }

    // The outer replacement produced a private buffer. Require a move
    // into this loop and a separate owned loop input for the same list
    // that was written into the table. Only do the work for lists the
    // loop actually grows.
    fn detach(
        &self,
        body: RegionId,
        at: usize,
        args: &[ValueId],
        slot: usize,
        buffer: ValueId,
    ) -> Option<Vec<Detached>> {
        let Def::Result(write, 0) = *self.defs.get(&buffer)? else {
            return None;
        };
        let Op::BufferReplace { operands, shape } = self.ops[write].op else {
            return None;
        };
        if !self.moved(buffer, self.ops[at].site) || self.borrows.of_loop(body).nth(slot)? {
            return None;
        }
        if self.uses.get(&buffer)?.iter().any(|u| {
            u.site != self.ops[at].site && !self.exclusive(u.site.path, self.ops[at].site.path)
        }) {
            return None;
        }
        let start = self.ops[write].results[1];
        let fields = self.source.values(operands);
        let index = fields[3];
        let pos = |v| args.iter().position(|&x| x == v);
        let (front, key) = (pos(start)?, pos(index)?);
        let params = self.source.values(self.source.region(body).params);
        let table = params[slot];
        let mut candidates = vec![];
        for (field, &value) in fields[4..].iter().enumerate() {
            if !matches!(self.source.class(value), Class::Buffer(_)) {
                continue;
            }
            let Some(child) = pos(value) else { continue };
            if self.borrows.of_loop(body).nth(child)? {
                continue;
            }
            let nested = params[child];
            let Some(inner) = self.uses.get(&nested)?.iter().find_map(|usage| {
                let op = self.operation(usage.site)?;
                match op {
                    Op::BufferAppend { operands, shape } | Op::BufferPush { operands, shape }
                        if self.source.values(operands)[0] == nested =>
                    {
                        Some(shape)
                    }
                    _ => None,
                }
            }) else {
                continue;
            };
            candidates.push(Detached {
                buffer,
                start,
                index,
                shape,
                field,
                inner,
                value,
            });
        }
        if candidates.is_empty() {
            return None;
        }
        // Every use must read other fields, overwrite the same slot, or
        // carry the table and its position unchanged to the next round.
        for usage in self.uses.get(&table)? {
            if usage.site.inside != Some(body) {
                return None;
            }
            match self.operation(usage.site) {
                Some(Op::BufferField {
                    buffer,
                    index,
                    shape: read,
                    ..
                }) if buffer == table && read == shape => {
                    candidates.retain(|f| usize::try_from(index) != Ok(f.field));
                }
                Some(Op::BufferReplace {
                    operands,
                    shape: written,
                }) if written == shape => {
                    let values = self.source.values(operands);
                    if values[0] != table
                        || values[1] != params[front]
                        || values[3] != params[key]
                        || values[4..].contains(&table)
                    {
                        return None;
                    }
                }
                None => {
                    let round = self
                        .continues
                        .get(&body)?
                        .iter()
                        .find(|t| t.site == usage.site)?;
                    if [slot, front, key]
                        .iter()
                        .any(|&i| round.values[i] != params[i])
                        || round.values.iter().filter(|&&v| v == table).count() != 1
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(candidates)
    }

    /// Terminators have positions in the walk but no instruction.
    fn operation(&self, site: Site) -> Option<Op> {
        let at = self
            .ops
            .binary_search_by_key(&site.position, |op| op.site.position)
            .ok()?;
        Some(self.ops[at].op)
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
                    if self.fresh(entered, carried, &mut known) && self.moved(entered, site) {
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

    /// Each replacement and append written in place, its buffer one
    /// nothing else holds.
    fn written_in_place(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        carried: &Carried,
        known: &mut Fresh,
        found: &mut Unique,
    ) {
        for (at, instruction) in self.ops.iter().enumerate() {
            let Instruction { op, results, .. } = instruction;
            let (Op::BufferReplace { operands, shape } | Op::BufferAppend { operands, shape }) =
                *op
            else {
                continue;
            };
            let buffer = self.source.values(operands)[0];
            if matches!(op, Op::BufferReplace { .. }) {
                let kept = self.unchanged_fields(at, operands, shape);
                if !kept.is_empty() {
                    found.kept.insert(results[0], kept);
                }
            }
            if !plain(shape) && matches!(op, Op::BufferReplace { .. }) {
                if let Some(clear) = self.cleared(at, operands, shape) {
                    found.cleared.insert(clear);
                    found.replaced.insert(results[0], vec![]);
                }
                let (leaves, claims): (Vec<_>, Vec<_>) =
                    self.kept_claims(at, operands, shape).into_iter().unzip();
                if !leaves.is_empty() {
                    for &(field, value) in &leaves {
                        if matches!(self.source.class(value), Class::Buffer(_))
                            && self.source.values(operands)[4 + field] == value
                        {
                            self.delay_claim(at, value, results[0], found);
                        }
                    }
                    let kept = KeptClaims {
                        buffer,
                        shape,
                        leaves,
                        claims,
                    };
                    found.kept_claims.insert(results[0], kept);
                }
            }
            if self.in_place(instruction, plain, carried, known).is_some() {
                if matches!(op, Op::BufferAppend { .. }) {
                    found.appended.insert(results[0]);
                } else {
                    let unchanged = found.kept.get(&results[0]).cloned().unwrap_or_default();
                    found.replaced.insert(results[0], unchanged);
                }
            }
        }
    }

    // A field written back unchanged keeps the child alive. When it was
    // claimed twice, delay the extra claim until a branch actually needs
    // its own copy. Stop at the first operation that could change ownership.
    fn delay_claim(&self, at: usize, value: ValueId, result: ValueId, found: &mut Unique) {
        let Some(&Def::Result(read, 0)) = self.defs.get(&value) else {
            return;
        };
        let Some(last) = self.ops[read + 1..at]
            .iter()
            .rposition(|i| matches!(i.op, Op::Claim {value:v} if v == value))
        else {
            return;
        };
        let Some(extra) = self.claim_for(value, read, read + 1 + last) else {
            return;
        };
        let (region, pos) = self.ops[at].place;
        let mut plan = Delay::default();
        self.follow_claim(region, pos + 1, value, result, &mut plan);
        if plan.releases.is_empty() || plan.retain.len() > 2 || plan.retain.contains(&region) {
            return;
        }
        found.cancelled.insert(extra);
        found.cancelled.extend(plan.releases);
        for arm in plan.retain {
            found.delayed.entry(arm).or_default().push(value);
        }
    }

    fn follow_claim(
        &self,
        region: RegionId,
        start: usize,
        value: ValueId,
        table: ValueId,
        plan: &mut Delay,
    ) {
        for (pos, (op, _)) in self.source.walk(region).enumerate().skip(start) {
            match *op {
                Op::Release { value: v } if v == value => {
                    plan.releases.push((region, pos));
                    return;
                }
                Op::Release { value: v } if v != table => {}
                Op::Binary { .. }
                | Op::Compare { .. }
                | Op::Convert { .. }
                | Op::Constant { .. } => {}
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    for arm in [then_region, else_region] {
                        self.follow_claim(arm, 0, value, table, plan);
                    }
                    return;
                }
                _ => break,
            }
        }
        plan.retain.push(region);
    }

    /// Updating a nested list takes the element out, appends to a
    /// field and puts the element back. The first replacement returns
    /// an exclusive buffer. Its only use must refill the same slot,
    /// and every managed field between the writes must be immortal.
    fn cleared(&self, at: usize, operands: Range, shape: ShapeId) -> Option<ValueId> {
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
            || !self.ops[first + 1..at].iter().all(|i| {
                matches!(
                    i.op,
                    Op::BufferAppend { .. }
                        | Op::Constant { .. }
                        | Op::Binary {
                            op: Binary::Add,
                            ..
                        }
                )
            })
        {
            return None;
        }
        previous[4..]
            .iter()
            .zip(self.source.shaped(shape))
            .all(|(&v, &class)| {
                !ownership::managed(class)
                    || matches!(self.definition(v), Some(Op::BufferEmpty { .. }))
            })
            .then_some(buffer)
    }

    /// The buffer of `instruction`, where that is a replacement or an
    /// append written with no count test: its
    /// buffer one nothing else holds that it is the last to use.
    fn in_place(
        &self,
        instruction: &Instruction,
        plain: &dyn Fn(ShapeId) -> bool,
        carried: &Carried,
        known: &mut Fresh,
    ) -> Option<ValueId> {
        let (Op::BufferReplace { operands, shape } | Op::BufferAppend { operands, shape }) =
            instruction.op
        else {
            return None;
        };
        let buffer = self.source.values(operands)[0];
        let alone = self.fresh(buffer, carried, known) && self.moved(buffer, instruction.site);
        (alone && (plain(shape) || matches!(instruction.op, Op::BufferReplace { .. })))
            .then_some(buffer)
    }

    fn unchanged_fields(&self, at: usize, operands: Range, shape: ShapeId) -> Vec<usize> {
        let &[buffer, start, len, index, ref fields @ ..] = self.source.values(operands) else {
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
    /// the one `at`. Taking and giving up a claim writes no buffer.
    fn unwritten_from(&self, at: usize) -> usize {
        self.ops[..at]
            .iter()
            .rposition(|instruction| {
                is_buffer_read_barrier(instruction.op)
                    && !self.exclusive(instruction.site.path, self.ops[at].site.path)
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
                        let claim = self.claim_for(held, read, at)?;
                        Some(((leaf, held), claim))
                    });
                }
                let read = self.element_read(value, leaf, element)?;
                let passed = fields.iter().filter(|&&field| field == value).count();
                let alike = std::mem::discriminant(&self.source.class(value))
                    == std::mem::discriminant(&class);
                let claim = self.claim_for(value, read, at)?;
                (read >= first && alike && passed == 1).then_some(((leaf, value), claim))
            })
            .collect()
    }

    /// The claim to `value` taken for the instruction `at` to take: the
    /// last one after `read` where every way on from it reaches `at` with
    /// the claim still held, nothing between having taken it or given it
    /// up. The claim the replaced element gives up there is that one.
    fn claim_for(&self, value: ValueId, read: usize, at: usize) -> Option<Place> {
        let taken = self.ops[at].site;
        let claim = read
            + 1
            + self.ops[read + 1..at].iter().rposition(|instruction| {
                matches!(instruction.op, Op::Claim { value: claimed } if claimed == value)
            })?;
        let claimed = self.ops[claim].site;
        let held = (claimed.inside, claimed.path) == (taken.inside, taken.path)
            && !self.ops[claim + 1..at].iter().any(|instruction| {
                matches!(instruction.op, Op::Release { value: given } if given == value)
            })
            && self.uses.get(&value)?.iter().all(|reading| {
                reading.kind == UseKind::Borrow
                    || reading.site.position <= claimed.position
                    || reading.site.position >= taken.position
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
        let is_zero = |value| self.definition(value) == Some(Op::Constant { value: 0 });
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
        for &body in self.loops.keys() {
            let params = source.values(source.region(body).params);
            // Making a buffer one nothing else holds takes its claim, which a
            // loop borrowing it does not have.
            let borrowed: Vec<bool> = self.borrows.of_loop(body).take(params.len()).collect();
            for (index, &param) in params.iter().enumerate() {
                if borrowed[index] {
                    continue;
                }
                let appends = || self.writes(param, |op| matches!(op, Op::BufferAppend { .. }));
                let owns = |shape: ShapeId| {
                    ownable(shape)
                        || if plain(shape) {
                            appends()
                        } else {
                            self.writes(param, |op| matches!(op, Op::BufferReplace { .. }))
                        }
                };
                if let Some(slice) = self.slice(params, index)
                    && let Some(shape) = self.shape(param).filter(|&shape| owns(shape))
                {
                    slices.insert((body, index), (slice, shape));
                }
            }
        }
        slices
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
                Op::BufferAppend { operands, .. } | Op::BufferReplace { operands, .. } => {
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
            op @ (Op::BufferAppend { operands, .. } | Op::BufferReplace { operands, .. }) => {
                kind(op) && self.source.values(operands)[0] == buffer
            }
            _ => false,
        })
    }

    fn is_empty_list(&self, value: ValueId) -> bool {
        self.empty.contains(&value)
            || matches!(self.defs.get(&value), Some(&Def::Result(at, 0))
                if makes_empty_list(self.source, self.ops[at].op))
    }

    // An optional append can pass its list straight through. Starting
    // empty needs no entry copy, even if the loop never writes. On the
    // unchanged edge require the same exclusive transfer as on a write.
    fn carries_its_own(
        &self,
        body: RegionId,
        index: usize,
        carried: &Carried,
        known: &mut Fresh,
        private: bool,
    ) -> bool {
        let param = self.source.values(self.source.region(body).params)[index];
        self.continues.get(&body).is_none_or(|rounds| {
            rounds.iter().all(|Transfer { values, site }| {
                (private
                    || values[index] != param
                    || (self.is_empty_list(self.initial(body, index).0)
                        && self.rewrite(param) == Rewrite::Appending))
                    && self.fresh(values[index], carried, known)
                    && self.moved(values[index], *site)
            })
        })
    }
}

const fn is_buffer_read_barrier(op: Op) -> bool {
    // The walk visits both arms. Only a compatible path can write. A loop
    // is a barrier even before its first instruction, which can run again.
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
            | Op::Truncate { .. }
            | Op::If { .. }
    )
}

#[cfg(test)]
#[path = "uniqueness_tests.rs"]
mod tests;
