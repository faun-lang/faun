//! Moves the step of a counter after the last read of its old value.
//!
//! ```text
//! next = at + by              store(base + at, 0)
//! store(base + at, 0)   =>    next = at + by
//! again(next)                 again(next)
//! ```
//!
//! On the left, both numbers are in use during the store. Each needs a
//! register, and one is copied to the other for the next round. On the right,
//! the step can reuse the register of the old value.
//!
//! A sum or a difference moves after the last read of an operand that its
//! region defines. Nothing may read the step before then, and its other operand
//! must stay in use that long anyway. If the last read is a comparison, the
//! step goes after the branch on it, so that the two stay together.

use super::local_values::LocalValues;
use super::{Binary, Op, Program, RegionId, ValueId};

pub(crate) fn late_steps(mut program: Program) -> Program {
    let mut reads = Reads::new(&program);
    let mut standing = vec![0; program.regions.len()];
    let mut regions = Vec::new();
    let mut schedule = Schedule::default();
    for i in 0..program.functions().len() {
        let Some(body) = program.functions()[i].body() else {
            continue;
        };
        if !program.every(body).any(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add | Binary::Sub,
                    ..
                }
            )
        }) {
            continue;
        }
        reads.clear();
        regions.clear();
        reads.visit(&program, body, &mut standing, &mut regions);
        // An inner load can mark an outer value as an address. Keep the
        // region order of the legalized program when following those uses.
        regions.sort_unstable();
        for &region in &regions {
            reads.follow(&program, region);
            schedule.apply(&mut program, &reads, region);
        }
    }
    program
}

/// A move never crosses a region boundary. Keep just the moved instructions
/// and a copy of the affected stretch, reusing both for the next region.
#[derive(Default)]
struct Schedule {
    moves: Vec<(usize, usize)>,
    saved: Vec<(Op, super::Range, bool)>,
}

impl Schedule {
    fn apply(&mut self, program: &mut Program, reads: &Reads, region: RegionId) {
        self.moves.clear();
        for at in program.region(region).ops.range() {
            if let Some(until) = reads.waits_until(program, region, at) {
                self.moves.push((at, until));
            }
        }
        let Some(&(start, _)) = self.moves.first() else {
            return;
        };
        let end = self.moves.iter().map(|&(_, until)| until).max().unwrap();
        self.saved.clear();
        self.saved
            .extend((start..=end).map(|at| (program.ops[at], program.results[at], false)));
        for &(from, _) in &self.moves {
            self.saved[from - start].2 = true;
        }
        self.moves.sort_unstable_by_key(|&(from, to)| (to, from));
        let mut next = start;
        let mut write = |at: usize| {
            let (op, results, _) = self.saved[at - start];
            program.ops[next] = op;
            program.results[next] = results;
            next += 1;
        };
        let mut moves = self.moves.iter().peekable();
        for at in start..=end {
            if !self.saved[at - start].2 {
                write(at);
            }
            while let Some(&(from, _)) = moves.next_if(|&&(_, until)| until == at) {
                write(from);
            }
        }
    }
}

type Reads = LocalValues<Use>;

struct Use {
    home: RegionId,
    first: usize,
    last: usize,
    constant: bool,
    address: bool,
}

impl Reads {
    fn define(&mut self, value: ValueId, home: RegionId, constant: bool) {
        self.insert(
            value,
            Use {
                home,
                first: usize::MAX,
                last: 0,
                constant,
                address: false,
            },
        );
    }

    /// `standing` has the current position in each region around `id`.
    fn visit(
        &mut self,
        program: &Program,
        id: RegionId,
        standing: &mut [usize],
        regions: &mut Vec<RegionId>,
    ) {
        regions.push(id);
        let region = program.region(id);
        for &param in program.values(region.params) {
            self.define(param, id, false);
        }
        for at in region.ops.range() {
            standing[id.index()] = at;
            let op = &program.ops[at];
            for value in program.operands(op) {
                self.read(value, standing);
            }
            for inner in op.regions() {
                self.visit(program, inner, standing, regions);
            }
            for &result in program.values(program.results[at]) {
                self.define(result, id, matches!(op, Op::Constant { .. }));
            }
        }
        standing[id.index()] = region.ops.range().end;
        if let Some(exit) = region.terminator {
            for &value in program.values(exit.values) {
                self.read(value, standing);
            }
        }
    }

    fn read(&mut self, value: ValueId, standing: &[usize]) {
        let home = self[value].home;
        let at = standing[home.index()];
        let first = &mut self[value].first;
        *first = at.min(*first);
        let last = &mut self[value].last;
        *last = at.max(*last);
    }

    /// Extends the last read of each value to that of its conversion, and to
    /// that of an address computed from it. A target reads `base + at` as one
    /// operand, so `at` stays in use until then.
    fn follow(&mut self, program: &Program, region: RegionId) {
        for at in program.region(region).ops.range().rev() {
            let op = &program.ops[at];
            if let Op::Load { address, .. } | Op::Store { address, .. } = *op {
                self[address].address = true;
            }
            let [result] = *program.values(program.results[at]) else {
                continue;
            };
            let addresses = self[result].address;
            let holds = match op {
                Op::Convert { .. } => true,
                Op::Binary {
                    op: Binary::Add, ..
                }
                | Op::Shift { .. } => addresses,
                _ => false,
            };
            if !holds {
                continue;
            }
            for value in program.operands(op) {
                self[value].address |= addresses;
                if self[value].home == region {
                    let last = self[result].last;
                    self[value].last = last.max(self[value].last);
                }
            }
        }
    }

    /// Returns the position that the step at `at` moves behind, if it moves.
    fn waits_until(&self, program: &Program, region: RegionId, at: usize) -> Option<usize> {
        let Some((step @ (Binary::Add | Binary::Sub), [left, right])) = program.ops[at].binary()
        else {
            return None;
        };
        let &[result] = program.values(program.results[at]) else {
            return None;
        };
        let end = program.region(region).ops.range().end;
        let last_read = |value: ValueId| {
            let here = self[value].home == region && !self[value].constant;
            here.then(|| self[value].last)
                .filter(|last| (at + 1..end).contains(last))
        };
        let held = |value: ValueId, until: usize| {
            self[value].home != region || self[value].constant || self[value].last >= until
        };
        let until = match (last_read(left), last_read(right)) {
            (Some(left), Some(right)) => left.min(right),
            (Some(until), None) if held(right, until) => until,
            (None, Some(until)) if step == Binary::Add && held(left, until) => until,
            _ => return None,
        };
        let until = match (program.ops[until], program.values(program.results[until])) {
            (Op::Compare { .. }, &[answer]) => self[answer].first,
            _ => until,
        };
        (until < end && self[result].first > until).then_some(until)
    }
}
