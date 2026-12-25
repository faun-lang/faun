//! Limits on the work that folding constants may do.

use std::fmt;

/// Longer values are shared instead of copied, in bytes.
pub(crate) const SHARED_ABOVE: usize = 64;

/// How many bytes a folded value may have beyond the values and code that it
/// was computed from.
const FOLDED_GROWTH: usize = 256;

/// The most elements of a folded table, which is enough for one per byte.
const TABLE_LENGTH: u64 = 256;

/// The most bytes that a folded table may have per element, which is enough for
/// any 64-bit number.
const TABLE_ELEMENT: usize = 10;

/// Returns whether a value of `value` bytes is too large to fold. It was
/// computed from values of `given` bytes by code of about `code` bytes, and it
/// has `elements` elements if it is a list.
///
/// A long list built by a loop would make the program larger than the code that
/// builds it, so that code is kept. A table that is read by a byte is small
/// enough, and later passes can use what it contains.
pub(crate) fn outgrows(value: usize, elements: Option<u64>, given: usize, code: usize) -> bool {
    let table = elements
        .filter(|&elements| elements <= TABLE_LENGTH)
        .and_then(|elements| usize::try_from(elements).ok())
        .map_or(0, |elements| elements * TABLE_ELEMENT);
    value
        > given
            .saturating_add(code)
            .saturating_add(FOLDED_GROWTH.max(table))
}

/// The cost of passing on a shared value of any length. It is close to the cost
/// of copying a number, so the limits allow about as much evaluation of short
/// values as they would if every value were copied.
const SHARED_COST: u64 = 16;

/// Limits for one folding pass. They don't limit the numbers of the language.
///
/// `work` counts visited expressions, copied bytes and an upper estimate of the
/// word operations on big numbers. A long value that is passed on is shared, so
/// it costs no more than a short one. `max_bytes` limits every value, shared or
/// copied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FoldLimits {
    /// The work that the whole pass may do.
    pub(crate) work: u64,
    /// The work that one definition may spend on calls that don't fold, so that
    /// an expensive one leaves work for other definitions. Work that produces a
    /// value only counts against the whole pass.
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

/// The limit that stopped an evaluation. The constant itself may still be
/// valid.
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
    /// The work left for the current definition. Never more than `pass`.
    pub(super) remaining: u64,
    /// The work left for the whole pass.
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

    /// Returns a budget that is never exceeded, for reading values that were
    /// already built within a budget.
    #[must_use]
    pub(crate) const fn unlimited() -> Self {
        Self::new(FoldLimits {
            work: u64::MAX,
            work_per_function: u64::MAX,
            max_bytes: usize::MAX,
            max_depth: usize::MAX,
        })
    }

    /// Sets the allowance of the next definition.
    pub(super) fn begin_definition(&mut self) {
        self.remaining = self.limits.work_per_function.min(self.pass);
    }

    /// Runs `evaluate`. If it returns a value, the definition gets back the
    /// work it took, but the pass doesn't. A definition with many calls that
    /// fold can therefore fold all of them.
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

    /// Charges for passing on a value of `size` bytes without copying it. The
    /// cost is at most [`SHARED_COST`], but a value above the size limit is
    /// still rejected.
    pub(super) fn share(&mut self, size: usize) -> Result<(), LimitExceeded> {
        if size > self.limits.max_bytes {
            return Err(LimitExceeded::ValueSize);
        }
        self.spend(u64::try_from(size).map_or(SHARED_COST, |size| size.min(SHARED_COST)))
    }

    /// Runs `visit` one level deeper. Visits of expressions and scans of
    /// encoded fields share one depth limit.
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
