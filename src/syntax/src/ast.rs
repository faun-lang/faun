//! The syntax tree of a module, as written.
//!
//! Names and literals store byte ranges into the source, so the parser does
//! not allocate a string for every name. Resolution replaces these ranges
//! with interned symbols.
//!
//! Expressions and patterns are not allocated one by one. A module's
//! [`Tree`] stores one vector for each kind of node, and nodes refer to each
//! other by index ([`ExprId`], [`PatternId`]) or by a [`Run`] of one vector.
//! A node is then a small value that is copied freely.

use super::code::index;
pub use faun_diagnostics::Span;

mod children;
mod expressions;
mod items;
mod lines;
mod patterns;
mod tree;
mod types;

pub use expressions::*;
pub use items::*;
pub use patterns::*;
pub use tree::*;
pub use types::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Name(pub Span);

impl Name {
    /// An effect's name ends with `!`.
    #[must_use]
    pub fn is_effect(self, source: &str) -> bool {
        self.0.end > self.0.start && source.as_bytes()[index(self.0.end) - 1] == b'!'
    }

    /// The names of types and constructors are capitalised.
    #[must_use]
    pub fn is_capitalised(self, source: &str) -> bool {
        source
            .as_bytes()
            .get(index(self.0.start))
            .is_some_and(u8::is_ascii_uppercase)
            && self.0.end > self.0.start
    }

    /// Returns this name's spelling.
    ///
    /// # Panics
    ///
    /// Panics if the name did not come from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        self.0.text(source)
    }
}

/// A parsed source file, before name resolution or type checking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub items: Vec<Item>,
    pub tree: Tree,
}
