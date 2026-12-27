//! A release waits past the arithmetic on what was read from the memory it
//! gives up.
//!
//! A call to `nat.release` placed right after the last read of an address
//! comes before the arithmetic on what was read. It waits past each
//! instruction just after it that adds, subtracts or combines bitwise a
//! value read through that address and read nowhere after, and over the
//! arithmetic between them that reads nothing from that address. That value is
//! then not kept across the call, only the result in its place, and the
//! instruction may read the memory where it lies, as the 6502 does with
//! `adc (pointer),y`.

use rustc_hash::FxHashMap as HashMap;

use super::liveness::{Liveness, Readings};
use super::ownership::Addresses;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Op, Program, RegionId, Terminator, ValueId};

/// `source` with each release moved past the arithmetic it can wait past,
/// if any can.
#[must_use]
pub(crate) fn late_releases(source: &Program) -> Option<Program> {
    let readings = Readings::of(source, &Addresses::of(source));
    let uses = source.use_counts();
    let mut waits = HashMap::default();
    for region in source.regions.ids() {
        waits_in(source, region, (&readings, &uses), &mut waits);
    }
    if waits.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Late {
            waits,
            held: None,
            until: None,
            uses,
        },
    ))
}

/// Note in `waits` each release in `region` that waits: the first result
/// after it, with what it releases and the last result it waits past.
fn waits_in(
    source: &Program,
    region: RegionId,
    (readings, uses): (&Readings, &[usize]),
    waits: &mut HashMap<ValueId, (ValueId, ValueId)>,
) {
    let steps: Vec<(&Op, &[ValueId])> = source.walk(region).collect();
    let mut live = None;
    for (at, &(op, _)) in steps.iter().enumerate() {
        let Some(address) = released(source, op) else {
            continue;
        };
        let live = live.get_or_insert_with(|| readings.liveness(source, region));
        let (mut first, mut last) = (None, None);
        for (past, &(op, results)) in steps.iter().enumerate().skip(at + 1) {
            // A constant is written where it is read, and what nothing
            // reads is pruned.
            if matches!(op, Op::Constant { .. })
                || (!results.is_empty() && results.iter().all(|&value| uses[value.index()] == 0))
            {
                continue;
            }
            match waits_past(source, op, past, live, address, &steps) {
                Wait::Past => last = results.first().copied(),
                Wait::Over => {}
                Wait::No => break,
            }
            first = first.or_else(|| results.first().copied());
        }
        if let (Some(first), Some(last)) = (first, last) {
            waits.insert(first, (address, last));
        }
    }
}

/// The address `op` releases, if it is a call to `nat.release`.
fn released(source: &Program, op: &Op) -> Option<ValueId> {
    let Op::Call { function, args, .. } = *op else {
        return None;
    };
    let [address] = source.values(args) else {
        return None;
    };
    (source.name(source.function(function).name) == "nat.release").then_some(*address)
}

/// How a release waits at an instruction after it.
enum Wait {
    /// It waits past the instruction, which reads a value read through the
    /// address for the last time.
    Past,
    /// The instruction reads nothing from the address and touches no
    /// memory, so the release can wait past it for one after it.
    Over,
    /// It is written before the instruction.
    No,
}

/// How a release of `address` waits at `op`, at `at` of `steps`.
fn waits_past(
    source: &Program,
    op: &Op,
    at: usize,
    live: &Liveness<'_>,
    address: ValueId,
    steps: &[(&Op, &[ValueId])],
) -> Wait {
    let read_through = |value: ValueId| {
        steps.iter().any(|&(op, results)| {
            results.contains(&value)
                && matches!(*op, Op::Load { address: from, .. } if from == address)
        })
    };
    let reads = source.operands(op).any(read_through);
    match *op {
        Op::Binary {
            op: binary,
            left,
            right,
        } if subtracts_or_combines(source, binary, left, right) => {
            if source
                .operands(op)
                .any(|value| read_through(value) && live.dead(value, Some(at)))
            {
                Wait::Past
            } else if reads {
                Wait::No
            } else {
                Wait::Over
            }
        }
        Op::Binary { .. } | Op::Convert { .. } if !reads => Wait::Over,
        _ => Wait::No,
    }
}

/// Whether `binary` adds, subtracts or combines bitwise, a difference that
/// cannot fall below zero included.
fn subtracts_or_combines(source: &Program, binary: Binary, left: ValueId, right: ValueId) -> bool {
    match binary {
        Binary::Add | Binary::Sub | Binary::And | Binary::Or | Binary::Xor => true,
        Binary::Monus => {
            let (left, right) = (source.class(left).facts(), source.class(right).facts());
            left.zip(right)
                .is_some_and(|(left, right)| right.high.is_some_and(|most| most <= left.low))
        }
        _ => false,
    }
}

/// Rewrites a region's releases where they wait.
struct Late {
    /// For the first result after a release that waits, what it releases
    /// and the last result it waits past.
    waits: HashMap<ValueId, (ValueId, ValueId)>,
    /// A release not yet written, until the instruction after it says
    /// whether it waits.
    held: Option<Op>,
    /// The result after which the held release is written.
    until: Option<ValueId>,
    /// How many times the source reads each value.
    uses: Vec<usize>,
}

impl Late {
    fn write_held(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder) {
        if let Some(op) = self.held.take() {
            rebuild.copy(b, op, &[], self);
        }
        self.until = None;
    }
}

impl Pass for Late {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Some(until) = self.until {
            rebuild.copy(b, op, results, self);
            if results.contains(&until) {
                self.write_held(rebuild, b);
            }
            return true;
        }
        if self.held.is_some() {
            // A constant is written where it is read, and what nothing
            // reads is pruned, so the release still waits to see what
            // comes after them.
            if matches!(op, Op::Constant { .. })
                || (!results.is_empty()
                    && results.iter().all(|&value| self.uses[value.index()] == 0))
            {
                return false;
            }
            match results.first().and_then(|first| self.waits.get(first)) {
                Some(&(_, last)) => {
                    self.until = Some(last);
                    rebuild.copy(b, op, results, self);
                    if results.contains(&last) {
                        self.write_held(rebuild, b);
                    }
                    return true;
                }
                None => self.write_held(rebuild, b),
            }
        }
        if released(rebuild.source(), &op).is_some() {
            self.held = Some(op);
            return true;
        }
        false
    }

    fn region(&mut self, _id: RegionId) {
        debug_assert!(self.held.is_none(), "a release is written before a branch");
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _terminator: Terminator) -> bool {
        self.write_held(rebuild, b);
        false
    }
}
