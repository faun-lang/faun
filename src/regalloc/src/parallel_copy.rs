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

/// One of the transfers to plan, all made at once, or one of a plan's, made
/// in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Move<R> {
    pub source: Place<R>,
    pub destination: Place<R>,
}

impl<R: Register> Move<R> {
    #[must_use]
    pub const fn between(source: Place<R>, destination: Place<R>) -> Self {
        Self {
            source,
            destination,
        }
    }

    /// The key differs for every move, so a repeated one is found without a
    /// search.
    fn key(self) -> [u64; 2] {
        [key(self.source), key(self.destination)]
    }

    /// A move from a slot to itself needs no register, so it is not in memory.
    const fn is_in_memory(self) -> bool {
        match (self.source, self.destination) {
            (Place::Frame(from), Place::Frame(to)) => from.number() != to.number(),
            _ => false,
        }
    }

    #[must_use]
    pub(crate) fn with_frame_slots(self, rename: impl Fn(FrameSlot) -> FrameSlot) -> Self {
        let renamed = |place| match place {
            Place::Frame(slot) => Place::Frame(rename(slot)),
            Place::Register(_) => place,
        };
        Self {
            source: renamed(self.source),
            destination: renamed(self.destination),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PlanError<R> {
    DuplicateDestination(Place<R>),
    TemporaryRequired,
    TemporaryInUse(Place<R>),
}

impl<R: Register> From<PlanError<R>> for String {
    fn from(error: PlanError<R>) -> Self {
        format!("copies cannot be planned: {error:?}")
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct MovePlan<R> {
    moves: Vec<Move<R>>,
}

impl<R> MovePlan<R> {
    #[must_use]
    pub const fn empty() -> Self {
        Self { moves: Vec::new() }
    }

    #[must_use]
    pub fn moves(&self) -> &[Move<R>] {
        &self.moves
    }

    pub(crate) fn into_moves(self) -> Vec<Move<R>> {
        self.moves
    }
}

/// A `temporary` that is passed in must be reserved for this transition.
///
/// # Errors
///
/// Returns an error for a duplicate destination or a missing or used temporary.
pub fn plan<R: Register>(
    copies: &[Move<R>],
    temporary: Option<Place<R>>,
) -> Result<MovePlan<R>, PlanError<R>> {
    validate(copies)?;
    let moves = if copies.len() <= MAX_SEARCHED_COPIES {
        plan_searching(copies, temporary)?
    } else {
        plan_indexed(copies, temporary)?
    };
    Ok(MovePlan { moves })
}

/// An instruction or an edge usually needs only a few copies. For so few,
/// searching is faster than indexing them. Both methods produce the same plan.
const MAX_SEARCHED_COPIES: usize = 16;

fn plan_searching<R: Register>(
    copies: &[Move<R>],
    temporary: Option<Place<R>>,
) -> Result<Vec<Move<R>>, PlanError<R>> {
    let mut pending = moving(copies);
    let mut moves = Vec::with_capacity(pending.len().saturating_add(1));
    while let Some(&first) = pending.first() {
        let is_read = |place| pending.iter().any(|copy| copy.source == place);
        if let Some(ready) = (pending.iter()).position(|copy| !is_read(copy.destination)) {
            moves.push(pending.remove(ready));
            continue;
        }
        let temporary = unused(temporary, copies)?;
        let saved = first.destination;
        moves.push(Move::between(saved, temporary));
        for copy in &mut pending {
            if copy.source == saved {
                copy.source = temporary;
            }
        }
    }
    Ok(moves)
}

fn plan_indexed<R: Register>(
    copies: &[Move<R>],
    temporary: Option<Place<R>>,
) -> Result<Vec<Move<R>>, PlanError<R>> {
    let mut planning = Planning::of(copies);
    let mut checked = None;
    while let Some(&first) = planning.remaining.first() {
        if let Some(at) = planning.ready.pop_first() {
            planning.emit(at);
            continue;
        }
        let temporary = match checked {
            Some(temporary) => temporary,
            None => *checked.insert(unused(temporary, copies)?),
        };
        planning.save(first, temporary);
    }
    Ok(planning.moves)
}

/// Those of `copies` that change a place.
fn moving<R: Register>(copies: &[Move<R>]) -> Vec<Move<R>> {
    (copies.iter().copied())
        .filter(|copy| copy.source != copy.destination)
        .collect()
}

/// `temporary`, where there is one and no copy reads or writes it.
fn unused<R: Register>(
    temporary: Option<Place<R>>,
    copies: &[Move<R>],
) -> Result<Place<R>, PlanError<R>> {
    let temporary = temporary.ok_or(PlanError::TemporaryRequired)?;
    if (copies.iter()).any(|copy| copy.destination == temporary || copy.source == temporary) {
        return Err(PlanError::TemporaryInUse(temporary));
    }
    Ok(temporary)
}

/// The maps are keyed by place.
struct Planning<R> {
    pending: Vec<Move<R>>,
    reader_counts: HashMap<u64, usize>,
    readers: HashMap<u64, Vec<usize>>,
    writer: HashMap<u64, usize>,
    ready: BTreeSet<usize>,
    remaining: BTreeSet<usize>,
    moves: Vec<Move<R>>,
}

impl<R: Register> Planning<R> {
    fn of(copies: &[Move<R>]) -> Self {
        let pending = moving(copies);
        let mut reader_counts: HashMap<u64, usize> = HashMap::default();
        let mut readers: HashMap<u64, Vec<usize>> = HashMap::default();
        let mut writer: HashMap<u64, usize> = HashMap::default();
        for (at, copy) in pending.iter().enumerate() {
            *reader_counts.entry(key(copy.source)).or_insert(0) += 1;
            readers.entry(key(copy.source)).or_default().push(at);
            writer.insert(key(copy.destination), at);
        }
        let ready = (0..pending.len())
            .filter(|&at| !reader_counts.contains_key(&key(pending[at].destination)))
            .collect();
        Self {
            reader_counts,
            readers,
            writer,
            ready,
            remaining: (0..pending.len()).collect(),
            moves: Vec::with_capacity(pending.len().saturating_add(1)),
            pending,
        }
    }

    fn emit(&mut self, at: usize) {
        self.remaining.remove(&at);
        let copy = self.pending[at];
        self.moves.push(copy);
        let source = key(copy.source);
        let count = self.reader_counts.entry(source).or_insert(1);
        *count -= 1;
        if *count == 0
            && let Some(&writer) = self.writer.get(&source)
            && self.remaining.contains(&writer)
        {
            self.ready.insert(writer);
        }
    }

    fn save(&mut self, first: usize, temporary: Place<R>) {
        let saved = self.pending[first].destination;
        self.moves.push(Move::between(saved, temporary));
        let redirected = self.readers.remove(&key(saved)).unwrap_or_default();
        let mut redirections = 0;
        for &at in &redirected {
            if self.remaining.contains(&at) && self.pending[at].source == saved {
                self.pending[at].source = temporary;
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
pub fn temporary<R: Register>(copies: &[Move<R>], register: Option<R>) -> Place<R> {
    match register {
        Some(reg) if !copies.iter().any(|copy| copy.is_in_memory()) => Place::Register(reg),
        _ => Place::Frame(FrameSlot::at(0)),
    }
}

/// Tells copies apart as they are requested.
#[derive(Debug, Default)]
pub struct Distinct {
    numbered: Option<HashSet<[u64; 2]>>,
}

impl Distinct {
    /// `copies` must be the list that `copy` is about to join.
    pub fn new_copy<R: Register>(&mut self, copies: &[Move<R>], copy: Move<R>) -> bool {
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

fn validate<R: Register>(copies: &[Move<R>]) -> Result<(), PlanError<R>> {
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
        let plan = plan(&[Move::between(RAX, RCX), Move::between(RCX, RDX)], None).unwrap();
        assert_eq!(
            plan.moves(),
            &[Move::between(RCX, RDX), Move::between(RAX, RCX),]
        );
    }

    #[test]
    fn cycle_saves_one_location_in_the_temporary() {
        let temporary = frame(0);
        let plan = plan(
            &[Move::between(RAX, RCX), Move::between(RCX, RAX)],
            Some(temporary),
        )
        .unwrap();
        assert_eq!(
            plan.moves(),
            &[
                Move::between(RCX, temporary),
                Move::between(RAX, RCX),
                Move::between(temporary, RAX),
            ]
        );
    }

    #[test]
    fn self_copy_needs_no_move() {
        let plan = plan(&[Move::between(RAX, RAX)], None).unwrap();
        assert!(plan.moves().is_empty());
    }

    #[test]
    fn fixed_register_destinations_are_ordinary_copies() {
        let plan = plan(
            &[
                Move::between(frame(0), Place::Register(Reg::Rdi)),
                Move::between(frame(1), RSI),
            ],
            None,
        )
        .unwrap();
        assert_eq!(plan.moves().len(), 2);
    }

    #[test]
    fn breaks_cycle_in_copy_register_when_unused() {
        let swap = [Move::between(RAX, RCX), Move::between(RCX, RAX)];
        assert_eq!(temporary(&swap, Some(Reg::Rdi)), Place::Register(Reg::Rdi));
        let through = [Move::between(RAX, RCX), Move::between(frame(1), frame(2))];
        assert_eq!(temporary(&through, Some(Reg::Rdi)), frame(0));
        assert_eq!(temporary(&swap, None), frame(0));
        // A copy from a slot to itself does not use the register.
        let staying = [
            Move::between(RAX, RCX),
            Move::between(RCX, RAX),
            Move::between(frame(3), frame(3)),
        ];
        assert_eq!(
            temporary(&staying, Some(Reg::Rdi)),
            Place::Register(Reg::Rdi)
        );
    }

    #[test]
    fn rejects_malformed_copy_sets() {
        assert_eq!(
            plan(&[Move::between(RAX, RDX), Move::between(RCX, RDX)], None,),
            Err(PlanError::DuplicateDestination(RDX))
        );
        let cycle = [Move::between(RAX, RCX), Move::between(RCX, RAX)];
        assert_eq!(plan(&cycle, None), Err(PlanError::TemporaryRequired));
        assert_eq!(plan(&cycle, Some(RAX)), Err(PlanError::TemporaryInUse(RAX)));
    }

    fn copies_between_slots(pairs: &[(u32, u32)]) -> Vec<Move<Reg>> {
        pairs
            .iter()
            .map(|&(from, to)| Move::between(frame(from), frame(to)))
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
        let looked = plan_searching(&copies, temporary).unwrap();
        assert_eq!(indexed.moves(), looked);
        assert_eq!(indexed.moves().len(), copies.len() + 2);
    }
}
