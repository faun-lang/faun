//! What one more step of a program costs in calls of the runtime's routines
//! and in bytes stored, counted by the reference interpreter.
//!
//! The program reads standard input and takes a step for each byte of it.
//! It is run on 100 bytes and on 200, so every cost is of 100 steps, and
//! what the program does once, however much, costs nothing.

use super::{Called, Package, run_counting_calls};

pub(crate) const STEPS: u64 = 100;

pub(crate) struct StepCost {
    few: Called,
    many: Called,
}

impl StepCost {
    /// `body` is the program but for its `main!`, and defines
    /// `app : {stdin: List(U8), *} -> Str`.
    pub(crate) fn of(body: &str) -> Self {
        let package = Package::new(
            "step-cost",
            &format!("{body}\n\nmain!(host) -> host.run_stdin!(app)\n"),
        );
        let run = |steps: usize| {
            let called = run_counting_calls(&package.entry(), &vec![0; steps]);
            assert_eq!(called.status, 0, "{}", called.written);
            called
        };
        Self {
            few: run(100),
            many: run(200),
        }
    }

    /// Requests for a block in 100 steps: a cell, a buffer or a natural too
    /// large for a word. A short buffer of numbers asks `seq.small` first,
    /// and counts twice where that has no free slot, as a cell sharing its
    /// size's word asks `nat.cell` first, and counts twice where no block
    /// of its size is free. Runs and buffer extents are allocator backing.
    pub(crate) fn allocations(&self) -> u64 {
        let count = |called: &Called| {
            called.calls_to("nat.allocate")
                + called.calls_to("seq.small")
                + called.calls_to("nat.cell")
                + called.calls_to("cell.take")
                + called.calls_to("buffer.allocate")
                - called.calls_to("cell.run")
                - called.calls_to("buffer.extent")
        };
        count(&self.many).saturating_sub(count(&self.few))
    }

    /// Calls in 100 steps of every function named `name`, or `name.` and
    /// more.
    pub(crate) fn calls_to(&self, name: &str) -> u64 {
        self.many
            .calls_to(name)
            .saturating_sub(self.few.calls_to(name))
    }

    /// Block copies run in 100 steps.
    pub(crate) const fn copies(&self) -> u64 {
        self.many.copies - self.few.copies
    }

    pub(crate) const fn stored_bytes(&self) -> u64 {
        self.many.stored_bytes - self.few.stored_bytes
    }

    /// What the longer run printed.
    pub(crate) fn printed(&self) -> &str {
        self.many.written.trim()
    }
}

impl std::fmt::Debug for StepCost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let calls: Vec<(&String, u64)> = self
            .many
            .calls
            .iter()
            .map(|(name, &many)| {
                (
                    name,
                    many.saturating_sub(self.few.calls.get(name).copied().unwrap_or(0)),
                )
            })
            .filter(|&(_, calls)| calls > 0)
            .collect();
        write!(
            f,
            "{} bytes stored, {} copies, calls {calls:?}",
            self.stored_bytes(),
            self.copies()
        )
    }
}
