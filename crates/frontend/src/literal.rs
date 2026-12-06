//! Literal decoding, from [`faun_syntax`].

use serde::{Deserialize, Serialize};

pub use faun_syntax::literal::*;

/// Whether a numeral has a minus sign.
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

/// How the source spells an integer magnitude.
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

/// An integer literal's magnitude, sign and spelling.
pub(crate) struct IntegerLiteral {
    pub(crate) magnitude: num_bigint::BigUint,
    pub(crate) sign: Sign,
    pub(crate) notation: Notation,
}
