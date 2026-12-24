//! Plans simultaneous transfers between locations.
//!
//! Enter at [`plan`]. A plan preserves each source as it was before any
//! destination was written. It breaks cycles through one temporary that the
//! caller provides. Moves stay symbolic: the later allocated lowering chooses
//! how a stack-to-stack move expands and its scratch register.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{FrameSlot, Register};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place<R> {
    Register(R),
    Frame(FrameSlot),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CopySource<R> {
    Place(Place<R>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Copy<R> {
    source: CopySource<R>,
    destination: Place<R>,
}

impl<R: Register> Copy<R> {
    pub const fn between(source: Place<R>, destination: Place<R>) -> Self {
        Self {
            source: CopySource::Place(source),
            destination,
        }
    }

    /// The key differs for every copy, so a repeated copy is found without a
    /// search.
    #[must_use]
    pub fn key(self) -> CopyKey {
        let CopySource::Place(source) = self.source;
        CopyKey {
            source: key(source),
            destination: key(self.destination),
        }
    }

    /// A copy from a slot to itself needs no register, so it is not in memory.
    #[must_use]
    pub const fn is_in_memory(self) -> bool {
        match (self.source, self.destination) {
            (CopySource::Place(Place::Frame(from)), Place::Frame(to)) => {
                from.number() != to.number()
            }
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CopyKey {
    source: u64,
    destination: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Move<R> {
    source: CopySource<R>,
    destination: Place<R>,
    origin: Option<CopyId>,
}

impl<R: Register> Move<R> {
    #[must_use]
    pub(crate) fn with_frame_slots(self, rename: impl Fn(FrameSlot) -> FrameSlot) -> Self {
        let renamed = |place| match place {
            Place::Frame(slot) => Place::Frame(rename(slot)),
            Place::Register(_) => place,
        };
        let CopySource::Place(source) = self.source;
        Self {
            source: CopySource::Place(renamed(source)),
            destination: renamed(self.destination),
            origin: self.origin,
        }
    }

    pub const fn source(self) -> CopySource<R> {
        self.source
    }

    pub const fn destination(self) -> Place<R> {
        self.destination
    }

    pub const fn requirements(self) -> MoveRequirements {
        let (instructions, memory_reads, memory_writes, scratch_gprs) =
            match (self.source, self.destination) {
                (CopySource::Place(Place::Register(_)), Place::Register(_)) => (1, 0, 0, 0),
                (CopySource::Place(Place::Frame(_)), Place::Register(_)) => (1, 1, 0, 0),
                (CopySource::Place(Place::Register(_)), Place::Frame(_)) => (1, 0, 1, 0),
                (CopySource::Place(Place::Frame(_)), Place::Frame(_)) => (2, 1, 1, 1),
            };
        MoveRequirements {
            instructions,
            memory_reads,
            memory_writes,
            scratch_gprs,
        }
    }
}

/// Every scratch GPR is clobbered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoveRequirements {
    pub instructions: u8,
    pub memory_reads: u8,
    pub memory_writes: u8,
    pub scratch_gprs: u8,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TransitionCost {
    pub instructions: u32,
    pub memory_accesses: u32,
}

impl TransitionCost {
    fn add(self, requirements: MoveRequirements) -> Option<Self> {
        Some(Self {
            instructions: self
                .instructions
                .checked_add(u32::from(requirements.instructions))?,
            memory_accesses: self.memory_accesses.checked_add(
                u32::from(requirements.memory_reads) + u32::from(requirements.memory_writes),
            )?,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PlanError<R> {
    TooManyCopies,
    DuplicateDestination(Place<R>),
    TemporaryRequired,
    TemporaryInUse(Place<R>),
    CostOverflow,
}

#[derive(Debug, PartialEq, Eq)]
pub struct MovePlan<R> {
    moves: Vec<Move<R>>,
    cost: TransitionCost,
}

impl<R> MovePlan<R> {
    #[must_use]
    pub fn empty() -> Self {
        Self {
            moves: Vec::new(),
            cost: TransitionCost::default(),
        }
    }

    #[must_use]
    pub fn moves(&self) -> &[Move<R>] {
        &self.moves
    }

    pub(crate) fn into_moves(self) -> Vec<Move<R>> {
        self.moves
    }

    #[must_use]
    pub const fn cost(&self) -> TransitionCost {
        self.cost
    }
}

#[derive(Clone, Copy)]
struct Pending<R> {
    source: CopySource<R>,
    destination: Place<R>,
    origin: CopyId,
}

/// A `temporary` that is passed in must be reserved for this transition.
///
/// # Errors
///
/// Returns an error for a duplicate destination or a missing or used temporary.
pub fn plan<R: Register>(
    copies: &[Copy<R>],
    temporary: Option<Place<R>>,
) -> Result<MovePlan<R>, PlanError<R>> {
    validate(copies)?;
    if copies.len() <= MAX_SEARCHED_COPIES {
        return plan_small(copies, temporary);
    }
    let mut planning = Planning::of(copies)?;
    let mut checked_temporary = false;
    while let Some(&first) = planning.remaining.first() {
        if let Some(at) = planning.ready.pop_first() {
            planning.emit(at);
            continue;
        }
        let temporary = temporary.ok_or(PlanError::TemporaryRequired)?;
        if !checked_temporary {
            if copies.iter().any(|copy| {
                copy.destination == temporary || copy.source == CopySource::Place(temporary)
            }) {
                return Err(PlanError::TemporaryInUse(temporary));
            }
            checked_temporary = true;
        }
        planning.save(first, temporary);
    }

    let mut cost = TransitionCost::default();
    for movement in &planning.moves {
        cost = cost
            .add(movement.requirements())
            .ok_or(PlanError::CostOverflow)?;
    }
    Ok(MovePlan {
        moves: planning.moves,
        cost,
    })
}

/// An instruction or an edge usually needs only a few copies. For so few,
/// searching is faster than indexing them. Both methods produce the same plan.
const MAX_SEARCHED_COPIES: usize = 16;

#[expect(
    clippy::too_many_lines,
    reason = "cycle breaking and ready-move ordering are one small planning algorithm"
)]
fn plan_small<R: Register>(
    copies: &[Copy<R>],
    temporary: Option<Place<R>>,
) -> Result<MovePlan<R>, PlanError<R>> {
    let mut pending = Vec::with_capacity(copies.len());
    for (at, copy) in copies.iter().copied().enumerate() {
        if copy.source == CopySource::Place(copy.destination) {
            continue;
        }
        pending.push(Pending {
            source: copy.source,
            destination: copy.destination,
            origin: CopyId(u32::try_from(at).map_err(|_| PlanError::TooManyCopies)?),
        });
    }

    if pending.is_empty() {
        return Ok(MovePlan::empty());
    }
    let mut moves = Vec::with_capacity(pending.len().saturating_add(1));
    while !pending.is_empty() {
        if let Some(ready) = pending.iter().position(|copy| {
            !pending
                .iter()
                .any(|other| other.source == CopySource::Place(copy.destination))
        }) {
            let copy = pending.remove(ready);
            moves.push(Move {
                source: copy.source,
                destination: copy.destination,
                origin: Some(copy.origin),
            });
            continue;
        }

        let temporary = temporary.ok_or(PlanError::TemporaryRequired)?;
        if copies.iter().any(|copy| {
            copy.destination == temporary || copy.source == CopySource::Place(temporary)
        }) {
            return Err(PlanError::TemporaryInUse(temporary));
        }
        let saved = pending[0].destination;
        moves.push(Move {
            source: CopySource::Place(saved),
            destination: temporary,
            origin: None,
        });
        for copy in &mut pending {
            if copy.source == CopySource::Place(saved) {
                copy.source = CopySource::Place(temporary);
            }
        }
    }

    let mut cost = TransitionCost::default();
    for movement in &moves {
        cost = cost
            .add(movement.requirements())
            .ok_or(PlanError::CostOverflow)?;
    }
    Ok(MovePlan { moves, cost })
}

/// The maps are keyed by place.
struct Planning<R> {
    pending: Vec<Pending<R>>,
    reader_counts: HashMap<u64, usize>,
    readers: HashMap<u64, Vec<usize>>,
    writer: HashMap<u64, usize>,
    ready: BTreeSet<usize>,
    remaining: BTreeSet<usize>,
    moves: Vec<Move<R>>,
}

impl<R: Register> Planning<R> {
    fn of(copies: &[Copy<R>]) -> Result<Self, PlanError<R>> {
        let mut pending: Vec<Pending<R>> = Vec::with_capacity(copies.len());
        for (at, copy) in copies.iter().copied().enumerate() {
            if copy.source == CopySource::Place(copy.destination) {
                continue;
            }
            pending.push(Pending {
                source: copy.source,
                destination: copy.destination,
                origin: CopyId(u32::try_from(at).map_err(|_| PlanError::TooManyCopies)?),
            });
        }
        let mut reader_counts: HashMap<u64, usize> = HashMap::default();
        let mut readers: HashMap<u64, Vec<usize>> = HashMap::default();
        let mut writer: HashMap<u64, usize> = HashMap::default();
        for (at, copy) in pending.iter().enumerate() {
            let CopySource::Place(source) = copy.source;
            *reader_counts.entry(key(source)).or_insert(0) += 1;
            readers.entry(key(source)).or_default().push(at);
            writer.insert(key(copy.destination), at);
        }
        let ready = (0..pending.len())
            .filter(|&at| {
                reader_counts
                    .get(&key(pending[at].destination))
                    .copied()
                    .unwrap_or(0)
                    == 0
            })
            .collect();
        let remaining = (0..pending.len()).collect();
        let moves = Vec::with_capacity(pending.len().saturating_add(1));
        Ok(Self {
            pending,
            reader_counts,
            readers,
            writer,
            ready,
            remaining,
            moves,
        })
    }

    fn emit(&mut self, at: usize) {
        self.remaining.remove(&at);
        let copy = self.pending[at];
        self.moves.push(Move {
            source: copy.source,
            destination: copy.destination,
            origin: Some(copy.origin),
        });
        let CopySource::Place(source) = copy.source;
        let count = self.reader_counts.entry(key(source)).or_insert(1);
        *count -= 1;
        if *count == 0
            && let Some(&writer) = self.writer.get(&key(source))
            && self.remaining.contains(&writer)
        {
            self.ready.insert(writer);
        }
    }

    fn save(&mut self, first: usize, temporary: Place<R>) {
        let saved = self.pending[first].destination;
        self.moves.push(Move {
            source: CopySource::Place(saved),
            destination: temporary,
            origin: None,
        });
        let redirected = self.readers.remove(&key(saved)).unwrap_or_default();
        let mut redirections = 0;
        for &at in &redirected {
            if self.remaining.contains(&at) && self.pending[at].source == CopySource::Place(saved) {
                self.pending[at].source = CopySource::Place(temporary);
                redirections += 1;
            }
        }
        *self.reader_counts.entry(key(temporary)).or_insert(0) += redirections;
        self.readers
            .entry(key(temporary))
            .or_default()
            .extend(redirected);
        self.reader_counts.insert(key(saved), 0);
        self.ready.insert(first);
    }
}

/// Returns the place where a cycle among `copies` is broken.
pub fn temporary<R: Register>(copies: &[Copy<R>], register: Option<R>) -> Place<R> {
    match register {
        Some(reg) if !copies.iter().any(|copy| copy.is_in_memory()) => Place::Register(reg),
        _ => Place::Frame(FrameSlot::at(0)),
    }
}

/// Tells copies apart as they are requested.
#[derive(Debug, Default)]
pub struct Distinct {
    numbered: Option<HashSet<CopyKey>>,
}

impl Distinct {
    /// `copies` must be the list that `copy` is about to join.
    pub fn new_copy<R: Register>(&mut self, copies: &[Copy<R>], copy: Copy<R>) -> bool {
        if self.numbered.is_none() && copies.len() < MAX_SEARCHED_COPIES {
            return !copies.contains(&copy);
        }
        self.numbered
            .get_or_insert_with(|| copies.iter().map(|earlier| earlier.key()).collect())
            .insert(copy.key())
    }
}

/// The result is different for every register and slot.
fn key<R: Register>(place: Place<R>) -> u64 {
    match place {
        Place::Register(reg) => u64::from(reg.number()),
        Place::Frame(slot) => (1 << 32) | u64::from(slot.number()),
    }
}

fn validate<R: Register>(copies: &[Copy<R>]) -> Result<(), PlanError<R>> {
    if copies.len() > usize::try_from(u32::MAX).expect("u32 fits usize") {
        return Err(PlanError::TooManyCopies);
    }
    if copies.len() <= MAX_SEARCHED_COPIES {
        for (at, copy) in copies.iter().enumerate() {
            if copies[..at]
                .iter()
                .any(|earlier| earlier.destination == copy.destination)
            {
                return Err(PlanError::DuplicateDestination(copy.destination));
            }
        }
        return Ok(());
    }
    let mut written = HashSet::with_capacity_and_hasher(copies.len(), rustc_hash::FxBuildHasher);
    for copy in copies {
        if !written.insert(key(copy.destination)) {
            return Err(PlanError::DuplicateDestination(copy.destination));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Reg {
        Rax,
        Rcx,
        Rdx,
        Rsi,
        Rdi,
    }

    impl Register for Reg {
        #[expect(clippy::as_conversions, reason = "a fieldless discriminant")]
        fn number(self) -> u8 {
            self as u8
        }
    }

    type Place = super::Place<Reg>;

    const RAX: Place = Place::Register(Reg::Rax);
    const RCX: Place = Place::Register(Reg::Rcx);
    const RDX: Place = Place::Register(Reg::Rdx);
    const RSI: Place = Place::Register(Reg::Rsi);

    fn frame(at: u32) -> Place {
        Place::Frame(FrameSlot::at(at))
    }

    #[test]
    fn orders_chain_before_overwriting_sources() {
        let plan = plan(&[Copy::between(RAX, RCX), Copy::between(RCX, RDX)], None).unwrap();
        assert_eq!(
            plan.moves(),
            &[
                Move {
                    source: CopySource::Place(RCX),
                    destination: RDX,
                    origin: Some(CopyId(1)),
                },
                Move {
                    source: CopySource::Place(RAX),
                    destination: RCX,
                    origin: Some(CopyId(0)),
                },
            ]
        );
    }

    #[test]
    fn cycle_saves_one_location_keeping_origins() {
        let temporary = frame(0);
        let plan = plan(
            &[Copy::between(RAX, RCX), Copy::between(RCX, RAX)],
            Some(temporary),
        )
        .unwrap();
        assert_eq!(
            plan.moves(),
            &[
                Move {
                    source: CopySource::Place(RCX),
                    destination: temporary,
                    origin: None,
                },
                Move {
                    source: CopySource::Place(RAX),
                    destination: RCX,
                    origin: Some(CopyId(0)),
                },
                Move {
                    source: CopySource::Place(temporary),
                    destination: RAX,
                    origin: Some(CopyId(1)),
                },
            ]
        );
    }

    #[test]
    fn self_copy_needs_no_move() {
        let plan = plan(&[Copy::between(RAX, RAX)], None).unwrap();
        assert!(plan.moves().is_empty());
        assert_eq!(plan.cost(), TransitionCost::default());
    }

    #[test]
    fn memory_to_memory_move_cost() {
        let plan = plan(&[Copy::between(frame(0), frame(1))], None).unwrap();
        let requirements = plan.moves()[0].requirements();
        assert_eq!(requirements.instructions, 2);
        assert_eq!(requirements.memory_reads, 1);
        assert_eq!(requirements.memory_writes, 1);
        assert_eq!(requirements.scratch_gprs, 1);
        assert_eq!(
            plan.cost(),
            TransitionCost {
                instructions: 2,
                memory_accesses: 2,
            }
        );
    }

    #[test]
    fn fixed_register_destinations_are_ordinary_copies() {
        let plan = plan(
            &[
                Copy::between(frame(0), Place::Register(Reg::Rdi)),
                Copy::between(frame(1), RSI),
            ],
            None,
        )
        .unwrap();
        assert_eq!(plan.moves().len(), 2);
        assert_eq!(plan.cost().instructions, 2);
        assert_eq!(plan.cost().memory_accesses, 2);
    }

    #[test]
    fn breaks_cycle_in_copy_register_when_unused() {
        let swap = [Copy::between(RAX, RCX), Copy::between(RCX, RAX)];
        assert_eq!(temporary(&swap, Some(Reg::Rdi)), Place::Register(Reg::Rdi));
        let through = [Copy::between(RAX, RCX), Copy::between(frame(1), frame(2))];
        assert_eq!(temporary(&through, Some(Reg::Rdi)), frame(0));
        assert_eq!(temporary(&swap, None), frame(0));
        // A copy from a slot to itself does not use the register.
        let staying = [
            Copy::between(RAX, RCX),
            Copy::between(RCX, RAX),
            Copy::between(frame(3), frame(3)),
        ];
        assert_eq!(
            temporary(&staying, Some(Reg::Rdi)),
            Place::Register(Reg::Rdi)
        );
    }

    #[test]
    fn rejects_malformed_copy_sets() {
        assert_eq!(
            plan(&[Copy::between(RAX, RDX), Copy::between(RCX, RDX)], None,),
            Err(PlanError::DuplicateDestination(RDX))
        );
        let cycle = [Copy::between(RAX, RCX), Copy::between(RCX, RAX)];
        assert_eq!(plan(&cycle, None), Err(PlanError::TemporaryRequired));
        assert_eq!(plan(&cycle, Some(RAX)), Err(PlanError::TemporaryInUse(RAX)));
    }

    fn copies_between_slots(pairs: &[(u32, u32)]) -> Vec<Copy<Reg>> {
        pairs
            .iter()
            .map(|&(from, to)| Copy::between(frame(from), frame(to)))
            .collect()
    }

    #[test]
    fn indexed_plan_matches_searched_plan() {
        let mut pairs: Vec<(u32, u32)> = (1..=100).map(|at| (at, at % 100 + 1)).collect();
        pairs.extend((201..300).map(|at| (at, at + 1)));
        pairs.extend([(400, 401), (401, 400)]);
        let copies = copies_between_slots(&pairs);
        assert!(copies.len() > MAX_SEARCHED_COPIES);
        let temporary = Some(RAX);
        let indexed = plan(&copies, temporary).unwrap();
        let looked = plan_small(&copies, temporary).unwrap();
        assert_eq!(indexed, looked);
        assert_eq!(indexed.moves().len(), copies.len() + 2);
    }
}
