//! The syntax tree from [`faun_syntax`], and a parsed module with the source
//! that it came from.

pub use faun_syntax::ast::*;

use super::source::SourceId;
use faun_diagnostics::diagnostic::Message;
use serde::{Deserialize, Serialize};

/// A parsed source file, before name resolution or type checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    pub source: SourceId,
    /// Left out of a snapshot, which holds checked modules that no longer need
    /// their syntax.
    #[serde(skip)]
    pub items: Vec<Item>,
    /// The expressions and patterns its items hold, each kind in one vector.
    #[serde(skip)]
    pub tree: Tree,
    /// Reported once the names and types are right, because most of these
    /// errors follow from another one.
    #[serde(skip)]
    pub discarded: Vec<DiscardedValue>,
}

/// A line of a block whose value nothing reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscardedValue {
    pub span: Span,
    pub message: Message,
}
