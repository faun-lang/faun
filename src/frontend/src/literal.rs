//! The literals that [`faun_syntax`] decodes, with their sign and notation.

use serde::{Deserialize, Serialize};

pub use faun_syntax::literal::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Sign {
    Nonnegative,
    Negative,
}

impl Sign {
    #[must_use]
    pub const fn is_negative(self) -> bool {
        matches!(self, Self::Negative)
    }
}

impl From<bool> for Sign {
    fn from(negative: bool) -> Self {
        if negative {
            Self::Negative
        } else {
            Self::Nonnegative
        }
    }
}

/// The way the source writes a number, which error messages repeat.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Notation {
    Numeric,
    Character,
}

impl From<bool> for Notation {
    fn from(character: bool) -> Self {
        if character {
            Self::Character
        } else {
            Self::Numeric
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Bound {
    pub magnitude: num_bigint::BigUint,
    pub sign: Sign,
    pub notation: Notation,
}

pub(crate) use Bound as IntegerLiteral;
