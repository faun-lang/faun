use std::fmt::{self, Display, Formatter};

/// A property of a function, an operation, a value or a type.
///
/// The storage tag of a function describes its costliest copy. A tag of a
/// parameter or a result is true of every copy.
///
/// Tags are printed in the order of these variants, so that a reader finds each
/// one in the same place.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tag {
    // How a function or an operation uses storage. It has one of these, listed
    // from the cheapest to the costliest.
    NoAllocation,
    InPlace,
    InPlaceIfUnshared,
    Allocates,
    Copies,
    AllocationUnknown,
    MayGrow,
    CallsHost,
    Inlined,
    NoCode,
    // How a parameter or a result is held.
    ByValue,
    Borrowed,
    Owned,
    NotPassed,
    Unknown,
    Unshared,
    /// Shares storage with the parameter of this name.
    Shares(Box<str>),
    // How a type is kept.
    Cell,
    SharedBuffer,
    Bytes(u64),
}

/// How to colour a tag for a reader who is looking for costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tone {
    Good,
    Cost,
    Neutral,
    /// Describes the compiler's work rather than the program's.
    Muted,
}

impl Tag {
    #[must_use]
    pub const fn tone(&self) -> Tone {
        match self {
            Self::NoAllocation | Self::InPlace | Self::Borrowed | Self::Unshared => Tone::Good,
            Self::Allocates | Self::Copies | Self::MayGrow => Tone::Cost,
            Self::Inlined | Self::NoCode => Tone::Muted,
            _ => Tone::Neutral,
        }
    }

    /// Explains the tag in the words of the table in `docs/memory.md`.
    #[must_use]
    pub const fn meaning(&self) -> &'static str {
        match self {
            Self::NoAllocation => {
                "It takes no storage from the heap, apart from numbers too large for a word."
            }
            Self::InPlace => "It writes to storage that nothing else holds.",
            Self::InPlaceIfUnshared => {
                "It writes to storage it was given, or to a copy if something else holds that."
            }
            Self::Allocates => "It takes new storage from the heap when it runs.",
            Self::Copies => "It copies elements of a list to a new one, whoever holds the old one.",
            Self::AllocationUnknown => "Something near it uses storage, and may be part of it.",
            Self::MayGrow => "Its list moves to a larger buffer when out of room.",
            Self::CallsHost => "It calls the host, which may use memory of its own.",
            Self::Inlined => "It has no function of its own: its body is in its callers.",
            Self::NoCode => "No code is known to be left of it: unused, or worked out in advance.",
            Self::ByValue => "It is held directly, with no storage of its own.",
            Self::Borrowed => "It is only read: the caller keeps it, and nothing is counted.",
            Self::Owned => "It is taken over: a caller that still needs it shares it.",
            Self::NotPassed => "No copy takes it: it is a function, constant, empty or never read.",
            Self::Unknown => "The compiled copies pass it in different ways.",
            Self::Unshared => "Nothing else holds the list, in any call the program makes.",
            Self::Shares(_) => "It is part of that parameter's list, not a copy.",
            Self::Cell => "Each value is in a cell of its own, held by reference.",
            Self::SharedBuffer => "Elements are in a buffer that several lists can share.",
            Self::Bytes(_) => {
                "One value takes this many: for a cell, the largest with its header; \
                 for a list, not its elements."
            }
        }
    }

    /// Returns one of each tag, in the order they are printed.
    pub fn every() -> impl Iterator<Item = Self> {
        [
            Self::NoAllocation,
            Self::InPlace,
            Self::InPlaceIfUnshared,
            Self::Allocates,
            Self::Copies,
            Self::AllocationUnknown,
            Self::MayGrow,
            Self::CallsHost,
            Self::Inlined,
            Self::NoCode,
            Self::ByValue,
            Self::Borrowed,
            Self::Owned,
            Self::NotPassed,
            Self::Unknown,
            Self::Unshared,
            Self::Shares("NAME".into()),
            Self::Cell,
            Self::SharedBuffer,
            Self::Bytes(24),
        ]
        .into_iter()
    }
}

impl Display for Tag {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Self::NoCode => "no code",
            Self::Inlined => "inlined",
            Self::AllocationUnknown => "allocation unknown",
            Self::Unknown => "unknown",
            Self::NoAllocation => "no allocation",
            Self::Allocates => "allocates",
            Self::InPlace => "in place",
            Self::InPlaceIfUnshared => "in place if unshared",
            Self::Copies => "copies",
            Self::MayGrow => "may grow",
            Self::CallsHost => "calls host",
            Self::ByValue => "by value",
            Self::Borrowed => "borrowed",
            Self::Owned => "owned",
            Self::NotPassed => "not passed",
            Self::Unshared => "unshared",
            Self::Shares(name) => return write!(out, "shares {name}"),
            Self::Cell => "cell",
            Self::SharedBuffer => "shared buffer",
            Self::Bytes(1) => "1 byte",
            Self::Bytes(count) => return write!(out, "{count} bytes"),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Tag;

    #[test]
    fn the_guide_lists_every_tag_with_its_meaning() {
        let guide = include_str!("../../../../docs/memory.md");
        let rows = Tag::every().map(|tag| match tag {
            Tag::Bytes(_) => format!("| `N bytes` | {} |", tag.meaning()),
            _ => format!("| `{tag}` | {} |", tag.meaning()),
        });
        let rows = rows.collect::<Vec<_>>().join("\n");
        assert!(guide.contains(&rows), "docs/memory.md should have:\n{rows}");
    }

    #[test]
    fn every_tag_is_listed_in_the_order_it_is_printed() {
        assert!(Tag::every().is_sorted());
    }
}
