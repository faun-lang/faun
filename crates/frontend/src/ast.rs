//! The syntax a module is read into, from [`faun_syntax`], and the module
//! as the frontend holds it: with the source it was read from.

pub use faun_syntax::ast::*;

use super::source::SourceId;
use faun_diagnostics::diagnostic::Message;
use serde::{Deserialize, Serialize};

/// A parsed source file, before name resolution or type checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    pub source: SourceId,
    /// Not written into a snapshot, which holds checked modules, whose
    /// syntax is dropped.
    #[serde(skip)]
    pub items: Vec<Item>,
    /// The expressions and patterns its items hold, each kind in one vector.
    #[serde(skip)]
    pub tree: Tree,
    /// Reported once the names and types are right, since most follow from
    /// one that is wrong.
    #[serde(skip)]
    pub discarded: Vec<DiscardedValue>,
}

/// A line of a block whose value nothing reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscardedValue {
    pub span: Span,
    pub message: Message,
}
