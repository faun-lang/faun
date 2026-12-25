//! Measures what one more step of a program costs, in calls to the runtime's
//! routines and in bytes stored. The reference interpreter counts them.
//!
//! The program reads standard input and takes one step for each byte. It is run
//! on 100 bytes and on 200 bytes, and a cost is the difference between the two
//! runs. So every cost is for 100 steps, and work that the program does only
//! once isn't included.

use super::{Called, Package};

pub(crate) const STEPS: u64 = 100;

pub(crate) struct StepCost {
    few: Called,
    many: Called,
}

impl StepCost {
    /// `body` is the program without its `main!`. It defines
    /// `app : {stdin: List(U8), *} -> Str`.
    pub(crate) fn of(body: &str) -> Self {
        let package = Package::new(
            "step-cost",
            &format!("{body}\n\nmain!(host) -> host.run_stdin!(app)\n"),
        );
        let program = package.compile();
        let run = |steps: usize| {
            let called = program.count_calls(&vec![0; steps]);
            assert_eq!(called.status, 0, "{}", called.written);
            called
        };
        Self {
            few: run(100),
            many: run(200),
        }
    }

    /// Returns how many blocks are requested in 100 steps, for cells, buffers
    /// and naturals too large for a word.
    ///
    /// A short buffer of numbers asks `seq.small` first. If that has no free
    /// slot, it calls `nat.allocate`, so the buffer counts twice. A cell with
    /// data in the same word as its size asks `nat.cell`, which never calls
    /// `nat.allocate`, so it counts once. A run of cells is a block that no
    /// cell asks for, so it isn't counted.
    pub(crate) fn allocations(&self) -> u64 {
        self.calls_to("nat.allocate")
            + self.calls_to("seq.small")
            + self.calls_to("nat.cell")
            + self.calls_to("cell.take")
            - self.calls_to("cell.run")
    }

    /// Returns the calls in 100 steps to every function named `name`, or whose
    /// name starts with `name.` and continues.
    pub(crate) fn calls_to(&self, name: &str) -> u64 {
        self.many
            .calls_to(name)
            .saturating_sub(self.few.calls_to(name))
    }

    pub(crate) const fn copies(&self) -> u64 {
        self.many.copies - self.few.copies
    }

    pub(crate) const fn stored_bytes(&self) -> u64 {
        self.many.stored_bytes - self.few.stored_bytes
    }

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
