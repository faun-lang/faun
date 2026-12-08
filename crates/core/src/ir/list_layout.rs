//! How each list whose elements are sequences of plain elements is laid
//! out, and why, as `faun emit` reports it.
//!
//! Such a list could be one block of its elements' elements and a buffer
//! of offsets, unless something replaces an element of it. Nothing is laid
//! out so yet: the report says what would be.

use std::fmt;

/// A list type, by its name in Barb, and the layout it would get.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ListLayout {
    pub(crate) list: String,
    pub(crate) choice: ListChoice,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ListChoice {
    /// Nothing replaces an element of the list.
    Dense,
    /// `caller` replaces an element through `through`.
    PerElement { caller: String, through: String },
    /// The optimizer made the type after the program's replaces were found.
    Unexamined,
}

impl fmt::Display for ListLayout {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = &self.list;
        match &self.choice {
            ListChoice::Dense => write!(
                f,
                "{list} would be a block and offsets: nothing replaces an element of it"
            ),
            ListChoice::PerElement { caller, through } => write!(
                f,
                "{list} keeps a buffer per element: {caller} replaces one through {through}"
            ),
            ListChoice::Unexamined => write!(
                f,
                "{list} keeps a buffer per element: it was made after the program's replaces were found"
            ),
        }
    }
}
