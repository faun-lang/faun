//! Shared folding policy for evaluation and bounded traversal of constants.

use std::fmt;

/// Values longer than this many bytes are shared rather than copied.
pub(crate) const SHARED_ABOVE: usize = 64;

/// How many bytes a folded value may hold beyond the values and code it
/// was worked out from.
const FOLDED_GROWTH: usize = 256;

/// Whether a value of `value` bytes, worked out from values of `given`
/// bytes by code of about `code` bytes, is too large to fold. One such as
/// a table built by a loop would make the program larger than the code
/// that computes it, so it is left to be computed. The code is measured only
/// for a value too large without it.
pub(crate) fn outgrows(value: usize, given: usize, code: impl FnOnce() -> usize) -> bool {
    let grown = value.saturating_sub(given.saturating_add(FOLDED_GROWTH));
    grown > 0 && grown > code()
}

/// What passing on a shared value costs, however long it is: about what
/// copying a number does, so that the limits allow about as much
/// evaluation of short values as when every value was copied.
const SHARED_COST: u64 = 16;

/// Resource limits for one folding pass, not language integer limits.
/// Work counts visits, copied bytes and conservative bigint word operations.
/// A long value passed on, or a long list's rest, is shared rather than
/// copied, and costs no more than a short one; `max_bytes` bounds every
/// value held, shared or copied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FoldLimits {
    /// What a whole pass may spend.
    pub(crate) work: u64,
    /// What one definition may spend of it on what gives no value, so that
    /// a costly answer declined in one leaves the rest something to fold
    /// with. What gives a value is spent by the pass alone.
    pub(crate) work_per_function: u64,
    pub(crate) max_bytes: usize,
    pub(crate) max_depth: usize,
}

impl Default for FoldLimits {
    fn default() -> Self {
        Self {
            work: 8_000_000,
            work_per_function: 1_000_000,
            max_bytes: 8192,
            max_depth: 128,
        }
    }
}

/// Why a bounded operation stopped. Refusal is not an invalid constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitExceeded {
    Work,
    Depth,
    ValueSize,
}

impl fmt::Display for LimitExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "constant evaluation limit exceeded: {self:?}")
    }
}
impl std::error::Error for LimitExceeded {}

#[derive(Debug)]
pub(crate) struct Budget {
    /// What is left to the definition at hand, never more than to the pass.
    pub(super) remaining: u64,
    /// What is left to the whole pass.
    pass: u64,
    limits: FoldLimits,
    depth: usize,
}

impl Budget {
    #[must_use]
    pub(crate) const fn new(limits: FoldLimits) -> Self {
        Self {
            remaining: limits.work,
            pass: limits.work,
            limits,
            depth: 0,
        }
    }

    /// A budget nothing exhausts, for revisiting what was already built
    /// within one.
    #[must_use]
    pub(crate) const fn unlimited() -> Self {
        Self::new(FoldLimits {
            work: u64::MAX,
            work_per_function: u64::MAX,
            max_bytes: usize::MAX,
            max_depth: usize::MAX,
        })
    }

    /// Start on a definition, with its own allowance of what is left.
    pub(super) fn begin_definition(&mut self) {
        self.remaining = self.limits.work_per_function.min(self.pass);
    }

    /// Evaluate, and give the definition back what a value took, which the
    /// pass has spent. A definition that folds much then has as much left to
    /// fold with as one that folds nothing.
    pub(super) fn evaluate<T, E>(
        &mut self,
        evaluate: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        let before = self.remaining;
        let result = evaluate(self);
        if result.is_ok() {
            self.remaining = before.min(self.pass);
        }
        result
    }

    pub(super) fn spend(&mut self, work: u64) -> Result<(), LimitExceeded> {
        let spent = work.min(self.remaining);
        self.remaining -= spent;
        self.pass -= spent;
        if spent < work {
            return Err(LimitExceeded::Work);
        }
        Ok(())
    }

    pub(super) fn bytes(&mut self, size: usize) -> Result<(), LimitExceeded> {
        if size > self.limits.max_bytes {
            return Err(LimitExceeded::ValueSize);
        }
        self.spend(u64::try_from(size).map_err(|_| LimitExceeded::ValueSize)?)
    }

    /// Pass on a value of `size` bytes without copying it. Its encoding is
    /// shared, so it costs its length only up to [`SHARED_COST`]. A value
    /// too large to copy is still too large to hold.
    pub(super) fn share(&mut self, size: usize) -> Result<(), LimitExceeded> {
        if size > self.limits.max_bytes {
            return Err(LimitExceeded::ValueSize);
        }
        self.spend(u64::try_from(size).map_or(SHARED_COST, |size| size.min(SHARED_COST)))
    }

    /// Expression visits and encoded-field scans share the same depth limit.
    /// Restore depth even when a nested operation declines to evaluate.
    pub(super) fn descend<T, E: From<LimitExceeded>>(
        &mut self,
        visit: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        self.spend(1)?;
        if self.depth >= self.limits.max_depth {
            return Err(LimitExceeded::Depth.into());
        }
        self.depth += 1;
        let result = visit(self);
        self.depth -= 1;
        result
    }
}
