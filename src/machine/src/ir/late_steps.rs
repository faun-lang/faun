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

use super::{Binary, Op, Program, RegionId, ValueId};

pub(crate) fn late_steps(mut program: Program) -> Program {
    let mut reads = Reads::of(&program);
    let mut after = vec![Vec::new(); program.ops.len()];
    let mut moved = vec![false; program.ops.len()];
    for region in program.regions.ids() {
        reads.follow(&program, region);
        for at in program.region(region).ops.range() {
            if let Some(until) = reads.waits_until(&program, region, at) {
                after[until].push(at);
                moved[at] = true;
            }
        }
    }
    if !moved.contains(&true) {
        return program;
    }
    let mut order = Vec::with_capacity(moved.len());
    for (at, steps) in after.into_iter().enumerate() {
        if !moved[at] {
            order.push(at);
        }
        order.extend(steps);
    }
    program.ops = order.iter().map(|&at| program.ops[at]).collect();
    program.results = order.iter().map(|&at| program.results[at]).collect();
    program
}

/// The first and last read of each value, as positions in the region that
/// defines it.
///
/// A read inside a branch or a loop counts at the position of that branch or
/// loop. A read by the region's exit counts after its last instruction.
struct Reads {
    home: Vec<Option<RegionId>>,
    first: Vec<usize>,
    last: Vec<usize>,
    constant: Vec<bool>,
    /// Whether each value, or a sum with it, is used as an address.
    addresses: Vec<bool>,
}

impl Reads {
    fn of(program: &Program) -> Self {
        let values = program.values_count();
        let mut reads = Self {
            home: vec![None; values],
            first: vec![usize::MAX; values],
            last: vec![0; values],
            constant: vec![false; values],
            addresses: vec![false; values],
        };
        let mut standing = vec![0; program.regions.len()];
        for body in program.bodies() {
            reads.visit(program, body, &mut standing);
        }
        reads
    }

    /// `standing` has the current position in each region around `id`.
    fn visit(&mut self, program: &Program, id: RegionId, standing: &mut [usize]) {
        let region = program.region(id);
        for &param in program.values(region.params) {
            self.home[param.index()] = Some(id);
        }
        for at in region.ops.range() {
            standing[id.index()] = at;
            let op = &program.ops[at];
            for value in program.operands(op) {
                self.read(value, standing);
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.visit(program, then_region, standing);
                    self.visit(program, else_region, standing);
                }
                Op::Loop { body, .. } => self.visit(program, body, standing),
                _ => {}
            }
            for &result in program.values(program.results[at]) {
                self.home[result.index()] = Some(id);
                self.constant[result.index()] = matches!(op, Op::Constant { .. });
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
        let home = self.home[value.index()].expect("a value written before it is read");
        let at = standing[home.index()];
        let first = &mut self.first[value.index()];
        *first = at.min(*first);
        let last = &mut self.last[value.index()];
        *last = at.max(*last);
    }

    /// Extends the last read of each value to that of its conversion, and to
    /// that of an address computed from it. A target reads `base + at` as one
    /// operand, so `at` stays in use until then.
    fn follow(&mut self, program: &Program, region: RegionId) {
        for at in program.region(region).ops.range().rev() {
            let op = &program.ops[at];
            if let Op::Load { address, .. } | Op::Store { address, .. } = *op {
                self.addresses[address.index()] = true;
            }
            let [result] = *program.values(program.results[at]) else {
                continue;
            };
            let addresses = self.addresses[result.index()];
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
                self.addresses[value.index()] |= addresses;
                if self.home[value.index()] == Some(region) {
                    let last = self.last[result.index()];
                    self.last[value.index()] = last.max(self.last[value.index()]);
                }
            }
        }
    }

    /// Returns the position that the step at `at` moves behind, if it moves.
    fn waits_until(&self, program: &Program, region: RegionId, at: usize) -> Option<usize> {
        let Op::Binary {
            op: step @ (Binary::Add | Binary::Sub),
            left,
            right,
        } = program.ops[at]
        else {
            return None;
        };
        let &[result] = program.values(program.results[at]) else {
            return None;
        };
        let end = program.region(region).ops.range().end;
        let last_read = |value: ValueId| {
            let here = self.home[value.index()] == Some(region) && !self.constant[value.index()];
            here.then(|| self.last[value.index()])
                .filter(|last| (at + 1..end).contains(last))
        };
        let held = |value: ValueId, until: usize| {
            self.home[value.index()] != Some(region)
                || self.constant[value.index()]
                || self.last[value.index()] >= until
        };
        let until = match (last_read(left), last_read(right)) {
            (Some(left), Some(right)) => left.min(right),
            (Some(until), None) if held(right, until) => until,
            (None, Some(until)) if step == Binary::Add && held(left, until) => until,
            _ => return None,
        };
        let until = match (program.ops[until], program.values(program.results[until])) {
            (Op::Compare { .. }, &[answer]) => self.first[answer.index()],
            _ => until,
        };
        (until < end && self.first[result.index()] > until).then_some(until)
    }
}
