//! The syntax tree of a file.
//!
//! A name or a number is stored as its place in the source, so parsing copies
//! no text. A [`Tree`] has one vector for each kind of node. A node refers to
//! another by its index, such as an [`ExprId`], and to several by a [`Run`]:
//! `f(x, y)` is the id of `f` and the run of `x` and `y`. So nodes are small
//! and can be copied.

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
    /// Whether this is a name such as `print!`.
    #[must_use]
    pub fn is_effect(self, source: &str) -> bool {
        self.0.end > self.0.start && source.as_bytes()[index(self.0.end) - 1] == b'!'
    }

    /// Whether this is the name of a type or a tag, such as `Nat`.
    #[must_use]
    pub fn is_capitalised(self, source: &str) -> bool {
        source
            .as_bytes()
            .get(index(self.0.start))
            .is_some_and(u8::is_ascii_uppercase)
            && self.0.end > self.0.start
    }

    /// # Panics
    ///
    /// Can panic if the name isn't from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        self.0.text(source)
    }
}

/// A parsed file, whose names and types aren't checked yet.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub items: Vec<Item>,
    pub tree: Tree,
}
