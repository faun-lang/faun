//! Plans simultaneous transfers between locations.
//!
//! A plan preserves each source as it was before any destination was
//! written. It removes aliases, orders acyclic moves backwards through their
//! dependencies, and breaks cycles through one temporary that the caller
//! provides. Moves stay symbolic. The expansion of a stack-to-stack move and
//! its scratch register are declared here, but the later allocated lowering
//! chooses them.

use std::collections::{BTreeSet, HashMap, HashSet};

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

    /// Returns a number for this copy that is different for every copy.
    ///
    /// The number lets a copy that was already requested be found without
    /// searching through the other copies.
    #[must_use]
    pub fn key(self) -> CopyKey {
        let CopySource::Place(source) = self.source;
        CopyKey {
            source: key(source),
            destination: key(self.destination),
        }
    }

    /// Returns whether this copy goes from memory to memory through a
    /// register.
    ///
    /// A copy from a slot to itself is not a copy, and needs no register.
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

/// A number for a copy, made of the numbers of its source and destination.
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

/// The resources needed to expand one symbolic move.
///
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
    pub fn moves(&self) -> &[Move<R>] {
        &self.moves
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

/// Plans simultaneous copies, using `temporary` only when a cycle requires it.
///
/// A temporary that is passed in must be reserved for this transition.
/// Callers without cycles may pass `None`. A cycle then reports
/// [`PlanError::TemporaryRequired`]. Inputs are borrowed, and no state
/// changes on failure.
///
/// Each copy is deferred until no pending copy still reads its destination.
/// Among the copies that are ready, the one given first goes first. A cycle
/// is broken at the first copy that is still pending. For each place, the
/// number of pending copies that read it is counted. The copies that write
/// each place, and the copies that read it, are indexed. So planning takes
/// time close to linear in the number of copies, however many there are. An
/// instruction that reads thousands of values, as a list literal of records
/// does, is planned almost instantly.
///
/// # Errors
///
/// Returns an error if two copies write the same place, or if a cycle needs
/// a temporary that is missing or already in use.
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
        // Every remaining destination is still needed as a source. Save one
        // before overwriting it and redirect all readers to the saved value.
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

/// The largest number of copies that are planned by searching through the
/// other copies for each one.
///
/// An instruction or an edge usually needs only a few copies. For so few,
/// searching is faster than counting and indexing them. Both methods produce
/// the same plan.
const MAX_SEARCHED_COPIES: usize = 16;

/// Does the same as [`plan`] for a few copies, by searching the copies still
/// pending to find each one that is ready.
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

        // Every remaining destination is still needed as a source. Save one
        // before overwriting it and redirect all readers to the saved value.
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

/// The state of a plan while it is being created.
///
/// It stores the copies still to go, by their position in the input. It
/// counts how many of them read each place. It records which of them read
/// each place, and which one writes it. It also stores the moves planned so
/// far.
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
        let mut reader_counts: HashMap<u64, usize> = HashMap::new();
        let mut readers: HashMap<u64, Vec<usize>> = HashMap::new();
        let mut writer: HashMap<u64, usize> = HashMap::new();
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

    /// Makes the copy at `at`.
    ///
    /// Its source then has one fewer copy reading it. When no copy reads the
    /// source any more, the copy that writes the source may go.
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

    /// Breaks a cycle at the copy at `first`.
    ///
    /// The value that this copy overwrites is saved in `temporary`, and its
    /// readers read it from there. The copy may then go.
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
///
/// `register` is the register that copies from memory to memory pass
/// through. The place is `register` when none of those copies needs it.
/// Otherwise it is slot zero.
pub fn temporary<R: Register>(copies: &[Copy<R>], register: Option<R>) -> Place<R> {
    match register {
        Some(reg) if !copies.iter().any(|copy| copy.is_in_memory()) => Place::Register(reg),
        _ => Place::Frame(FrameSlot::at(0)),
    }
}

/// A tracker that tells copies apart as they are requested.
///
/// While few copies have been requested, a new copy is searched for among
/// them. Once there are many, copies are looked up by number.
#[derive(Debug, Default)]
pub struct Distinct {
    numbered: Option<HashSet<CopyKey>>,
}

impl Distinct {
    /// Returns whether `copy` is not in `copies`, which it is about to join.
    pub fn new_copy<R: Register>(&mut self, copies: &[Copy<R>], copy: Copy<R>) -> bool {
        if self.numbered.is_none() && copies.len() < MAX_SEARCHED_COPIES {
            return !copies.contains(&copy);
        }
        self.numbered
            .get_or_insert_with(|| copies.iter().map(|earlier| earlier.key()).collect())
            .insert(copy.key())
    }
}

/// Returns a number for `place` that is different for every register and
/// slot.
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
    let mut written = HashSet::with_capacity(copies.len());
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

    /// Four registers of a test machine that no other code needs.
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
    fn a_chain_is_ordered_before_its_sources_are_overwritten() {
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
    fn a_cycle_saves_one_location_and_retains_copy_identity() {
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
    fn aliases_need_no_move() {
        let plan = plan(&[Copy::between(RAX, RAX)], None).unwrap();
        assert!(plan.moves().is_empty());
        assert_eq!(plan.cost(), TransitionCost::default());
    }

    #[test]
    fn stack_moves_declare_expansion_scratch_and_transition_cost() {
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
    fn a_cycle_is_broken_in_the_copying_register_unless_memory_needs_it() {
        let swap = [Copy::between(RAX, RCX), Copy::between(RCX, RAX)];
        assert_eq!(temporary(&swap, Some(Reg::Rdi)), Place::Register(Reg::Rdi));
        let through = [Copy::between(RAX, RCX), Copy::between(frame(1), frame(2))];
        assert_eq!(temporary(&through, Some(Reg::Rdi)), frame(0));
        assert_eq!(temporary(&swap, None), frame(0));
        // A value that stays in its own slot is not a copy through the
        // register.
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
    fn malformed_copy_sets_are_rejected_before_planning() {
        assert_eq!(
            plan(&[Copy::between(RAX, RDX), Copy::between(RCX, RDX)], None,),
            Err(PlanError::DuplicateDestination(RDX))
        );
        let cycle = [Copy::between(RAX, RCX), Copy::between(RCX, RAX)];
        assert_eq!(plan(&cycle, None), Err(PlanError::TemporaryRequired));
        assert_eq!(plan(&cycle, Some(RAX)), Err(PlanError::TemporaryInUse(RAX)));
    }

    /// Returns copies among frame slots.
    ///
    /// Each `(from, to)` pair is a copy from slot `from` to slot `to`.
    fn among_slots(pairs: &[(u32, u32)]) -> Vec<Copy<Reg>> {
        pairs
            .iter()
            .map(|&(from, to)| Copy::between(frame(from), frame(to)))
            .collect()
    }

    /// Checks that many copies, planned by counting and indexing them, get
    /// the same plan as searching the other copies for each one gives.
    ///
    /// In that plan, the first ready copy goes first, and a cycle is broken
    /// at the first copy still pending. The copies here are a rotation of a
    /// hundred slots, a chain of a hundred, and a swap.
    #[test]
    fn many_copies_plan_as_few_do() {
        let mut pairs: Vec<(u32, u32)> = (1..=100).map(|at| (at, at % 100 + 1)).collect();
        pairs.extend((201..300).map(|at| (at, at + 1)));
        pairs.extend([(400, 401), (401, 400)]);
        let copies = among_slots(&pairs);
        assert!(copies.len() > MAX_SEARCHED_COPIES);
        let temporary = Some(RAX);
        let indexed = plan(&copies, temporary).unwrap();
        let looked = plan_small(&copies, temporary).unwrap();
        assert_eq!(indexed, looked);
        assert_eq!(indexed.moves().len(), copies.len() + 2);
    }
}
