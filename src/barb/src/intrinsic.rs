//! Functions that the compiler adds to a program, and that machine IR implements.

use super::{Definition, FnId, Program};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// `as_length(n)` returns `n`, or stops the program if a list can't have that
    /// many elements.
    ///
    /// `List.range(n).map(f).sum()` runs without building a list, but it still has
    /// to fail for an `n` that is too large.
    AsLength,
    /// `too_long()` stops the program because a list would have too many elements.
    /// It never returns.
    TooLong,
}

impl Intrinsic {
    const ALL: [Self; 2] = [Self::AsLength, Self::TooLong];

    /// The name that a program declares the function with.
    #[must_use]
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::AsLength => "faun.as_length",
            Self::TooLong => "faun.too_long",
        }
    }
}

impl Program {
    /// The intrinsic that `id` is, if it is one.
    #[must_use]
    pub fn intrinsic(&self, id: FnId) -> Option<Intrinsic> {
        let Definition::External { symbol, .. } = self.function(id).definition else {
            return None;
        };
        let name = self.name(symbol);
        (Intrinsic::ALL.into_iter()).find(|intrinsic| intrinsic.symbol() == name)
    }
}
