//! The patterns that the search compares.
//!
//! Patterns that match the same values are read into the same form where
//! possible. `5` and `5..5` become the same numbers, `[]` and `Nil` the same
//! list, and `(_, x)` becomes a wildcard.

use num_bigint::{BigInt, BigUint};

use super::numbers::Numbers;
use crate::Symbol;
use crate::blessed::PreludeIds;
use crate::hir::Bound;
use crate::literal::Sign;
use crate::typed as t;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Pattern {
    Wild,
    Numbers(Numbers),
    Text(Vec<u8>),
    /// A declared type's constructor, or a tag of a row.
    Variant(Symbol, Vec<Self>),
    Tuple(Vec<Self>),
    /// An omitted field matches any value.
    Record(Vec<(Symbol, Self)>),
    /// `[a, b]`
    List(Vec<Self>),
    /// `[a, *_, b]`, as the patterns before `*_` and those after it.
    Open(Vec<Self>, Vec<Self>),
}

/// Whether all the patterns are wildcards.
pub(super) fn match_everything(patterns: &[Pattern]) -> bool {
    patterns.iter().all(|pattern| *pattern == Pattern::Wild)
}

impl Pattern {
    /// Returns 2 for `[_, *_, _]`, which matches every list of two or more
    /// elements. Returns `None` for a pattern that tests anything else.
    pub(super) fn least_length(&self) -> Option<usize> {
        match self {
            Self::Open(first, last) if match_everything(first) && match_everything(last) => {
                Some(first.len() + last.len())
            }
            _ => None,
        }
    }

    /// Reads a pattern without alternatives. [`t::Pattern::rows`] separates
    /// them.
    pub(super) fn read(pattern: &t::Pattern, prelude: &PreludeIds) -> Self {
        match pattern {
            t::Pattern::Wild | t::Pattern::Bind(_) => Self::Wild,
            t::Pattern::As(_, pattern) => Self::read(pattern, prelude),
            t::Pattern::Or(_) => unreachable!("each alternative is a row of its own"),
            t::Pattern::Constructor(name, fields) => {
                Self::constructor(*name, Self::read_all(fields, prelude), prelude)
            }
            t::Pattern::Tag(label, fields) => {
                Self::Variant(*label, Self::read_all(fields, prelude))
            }
            t::Pattern::Number {
                magnitude, sign, ..
            } => Self::Numbers(Numbers::only(signed(magnitude, *sign))),
            t::Pattern::Range(first, last) => Self::Numbers(Numbers {
                first: first.as_ref().map(number),
                last: last.as_ref().map(number),
            }),
            t::Pattern::String(bytes) => Self::Text(bytes.clone()),
            t::Pattern::List(first, rest) => {
                let first = Self::read_all(first, prelude);
                let rest = rest
                    .as_ref()
                    .map_or_else(|| Self::List(Vec::new()), |rest| Self::read(rest, prelude));
                Self::around(first, rest, Vec::new())
            }
            t::Pattern::Ending(front, last) => {
                let last = Self::read_all(last, prelude);
                Self::around(Vec::new(), Self::read(front, prelude), last)
            }
            t::Pattern::Record(fields, _) => Self::record(
                fields
                    .iter()
                    .map(|(name, field)| (*name, Self::read(field, prelude)))
                    .collect(),
            ),
            t::Pattern::Tuple(members) => Self::tuple(Self::read_all(members, prelude)),
        }
    }

    pub(super) fn read_all(patterns: &[t::Pattern], prelude: &PreludeIds) -> Vec<Self> {
        patterns
            .iter()
            .map(|pattern| Self::read(pattern, prelude))
            .collect()
    }

    fn constructor(name: Symbol, mut fields: Vec<Self>, prelude: &PreludeIds) -> Self {
        if name == prelude.list_nil {
            return Self::List(fields);
        }
        if name == prelude.list_cons {
            let rest = fields.pop().expect("`Cons` has a rest");
            return Self::around(fields, rest, Vec::new());
        }
        Self::Variant(name, fields)
    }

    /// Returns a wildcard if every field is one.
    pub(super) fn record(fields: Vec<(Symbol, Self)>) -> Self {
        if fields.iter().all(|(_, field)| *field == Self::Wild) {
            return Self::Wild;
        }
        Self::Record(fields)
    }

    /// Returns a wildcard if every member is one.
    pub(super) fn tuple(members: Vec<Self>) -> Self {
        if match_everything(&members) {
            return Self::Wild;
        }
        Self::Tuple(members)
    }

    /// The list pattern `[first, *middle, last]`.
    fn around(mut first: Vec<Self>, middle: Self, mut last: Vec<Self>) -> Self {
        match middle {
            Self::Wild if first.is_empty() && last.is_empty() => Self::Wild,
            Self::Wild => Self::Open(first, last),
            Self::List(elements) => {
                first.extend(elements);
                first.append(&mut last);
                Self::List(first)
            }
            Self::Open(more, mut end) => {
                first.extend(more);
                end.append(&mut last);
                Self::Open(first, end)
            }
            _ => unreachable!("the rest of a list is matched as a list"),
        }
    }
}

fn number(bound: &Bound) -> BigInt {
    signed(&bound.magnitude, bound.sign)
}

fn signed(magnitude: &BigUint, sign: Sign) -> BigInt {
    let number = BigInt::from(magnitude.clone());
    if sign.is_negative() { -number } else { number }
}
