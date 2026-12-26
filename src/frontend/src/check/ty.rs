//! The types that checking works on, each stored once.
//!
//! A [`Ty`] is two words. It is either a variable, stored in place, or a
//! reference to the only copy of a type made of other types, as a [`Symbol`]
//! refers to its name. Two types are equal if they are the same copy, and a
//! type is hashed by the number it got when it was created. Every expression in
//! a program has a type, and the ten thousand numerals of a table all share one
//! `Int`.
//!
//! Each copy records whether it contains a flexible variable, which inference
//! may replace with another type. A type without one is already resolved.
//!
//! [`Ty::intern`] creates each copy and keeps it for the rest of the process.
//! Concrete types are kept in the same way ([`crate::specialize`]). A
//! compilation has few types compared with its expressions, and compilations in
//! one process share most of them.

use crate::ast::Arrow;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{LazyLock, Mutex};

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};

mod snapshot;

use crate::Symbol;

/// A type. [`Ty::view`] returns its structure.
#[derive(Clone, Copy)]
pub struct Ty(Repr);

#[derive(Clone, Copy)]
enum Repr {
    Var(u32),
    Rigid(u32),
    Interned(&'static Node),
}

struct Node {
    /// The position of this type in the order that types were created.
    number: u32,
    /// Whether the type contains a flexible variable, which inference may
    /// replace.
    flexible: bool,
    /// Whether the type contains any variable, flexible or rigid.
    variables: bool,
    size: u32,
    kind: Kind,
}

/// The structure of a type that isn't a variable.
#[derive(PartialEq, Eq, Hash)]
enum Kind {
    Named(Symbol, Box<[Ty]>),
    Function(Box<[Ty]>, Arrow, Ty),
    Variants(Box<[(Symbol, Box<[Ty]>)]>, Option<Ty>),
    Record(Box<[(Symbol, Ty)]>, Option<Ty>),
    Tuple(Box<[Ty]>),
}

/// A tag row's tags, each with its fields.
pub(super) type TagList = &'static [(Symbol, Box<[Ty]>)];

/// The structure of a type, as [`Ty::view`] returns it.
#[derive(Clone, Copy, Debug)]
pub enum View {
    /// A variable that inference may replace.
    Var(u32),
    /// A variable named in a signature, which only the caller chooses.
    Rigid(u32),
    Named(Symbol, &'static [Ty]),
    Function(&'static [Ty], Ty),
    /// A tag row. An open row has a tail for the tags it doesn't list. The tail
    /// is a variable, which unification may extend, or it is rigid for a
    /// written `*`, which only the caller chooses.
    Variants(TagList, Option<Ty>),
    /// A record's fields. An open record has a tail for the other fields that a
    /// caller's record has.
    Record(&'static [(Symbol, Ty)], Option<Ty>),
    /// A tuple of two or more members.
    Tuple(&'static [Ty]),
}

/// A type variable in a scheme or a substitution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TypeVariable {
    pub index: u32,
    pub rigid: bool,
}

impl TypeVariable {
    #[must_use]
    pub(crate) const fn to_type(self) -> Ty {
        if self.rigid {
            Ty::rigid(self.index)
        } else {
            Ty::var(self.index)
        }
    }
}

static INTERNED_TYPES: LazyLock<Mutex<HashMap<&'static Kind, &'static Node>>> =
    LazyLock::new(|| Mutex::new(HashMap::default()));

impl Ty {
    #[must_use]
    pub const fn var(index: u32) -> Self {
        Self(Repr::Var(index))
    }

    #[must_use]
    pub const fn rigid(index: u32) -> Self {
        Self(Repr::Rigid(index))
    }

    #[must_use]
    pub fn named(name: Symbol, arguments: Vec<Self>) -> Self {
        Self::intern(Kind::Named(name, arguments.into()))
    }

    #[must_use]
    pub fn function(parameters: Vec<Self>, arrow: Arrow, result: Self) -> Self {
        Self::intern(Kind::Function(parameters.into(), arrow, result))
    }

    /// Returns the arrow of a function type, and `Arrow::Pure` for any other
    /// type.
    ///
    /// Inference doesn't compare arrows, because a pure function can be passed
    /// where an effect is accepted. `second_class` checks the arrow where a
    /// function is passed.
    #[must_use]
    pub const fn arrow(self) -> Arrow {
        match self.0 {
            Repr::Interned(Node {
                kind: Kind::Function(_, arrow, _),
                ..
            }) => *arrow,
            _ => Arrow::Pure,
        }
    }

    #[must_use]
    pub fn variants(tags: Vec<(Symbol, Vec<Self>)>, tail: Option<Self>) -> Self {
        let tags = tags
            .into_iter()
            .map(|(name, fields)| (name, fields.into_boxed_slice()))
            .collect();
        Self::intern(Kind::Variants(tags, tail))
    }

    /// Creates a record type. The fields are sorted by their symbols, so
    /// records whose fields are written in different orders have the same type.
    #[must_use]
    pub fn record(fields: Vec<(Symbol, Self)>, tail: Option<Self>) -> Self {
        let mut fields = fields.into_boxed_slice();
        if !fields.is_sorted_by_key(|(name, _)| *name) {
            fields.sort_by_key(|(name, _)| *name);
        }
        Self::intern(Kind::Record(fields, tail))
    }

    #[must_use]
    pub fn tuple(members: Vec<Self>) -> Self {
        Self::intern(Kind::Tuple(members.into()))
    }

    /// Returns the type made of `kind`, and creates it if it doesn't exist.
    fn intern(kind: Kind) -> Self {
        let mut interned = INTERNED_TYPES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(&node) = interned.get(&kind) {
            return Self(Repr::Interned(node));
        }
        let parts = kind.parts();
        let flexible = parts.iter().any(|part| part.flexible());
        let variables = parts.iter().any(|part| part.has_variables());
        let size = parts
            .iter()
            .fold(1, |size: u32, part| size.saturating_add(part.size()));
        let number = u32::try_from(interned.len()).expect("fewer than 4G types");
        let node: &'static Node = Box::leak(Box::new(Node {
            number,
            flexible,
            variables,
            size,
            kind,
        }));
        interned.insert(&node.kind, node);
        drop(interned);
        Self(Repr::Interned(node))
    }

    #[must_use]
    pub fn view(self) -> View {
        match self.0 {
            Repr::Var(index) => View::Var(index),
            Repr::Rigid(index) => View::Rigid(index),
            Repr::Interned(node) => match &node.kind {
                Kind::Named(name, arguments) => View::Named(*name, arguments),
                Kind::Function(parameters, _, result) => View::Function(parameters, *result),
                Kind::Variants(tags, tail) => View::Variants(tags, *tail),
                Kind::Record(fields, tail) => View::Record(fields, *tail),
                Kind::Tuple(members) => View::Tuple(members),
            },
        }
    }

    pub(crate) fn name(self) -> Option<Symbol> {
        match self.view() {
            View::Named(name, _) => Some(name),
            _ => None,
        }
    }

    pub(crate) fn as_function(self) -> Option<(&'static [Self], Self)> {
        match self.view() {
            View::Function(parameters, result) => Some((parameters, result)),
            _ => None,
        }
    }

    #[must_use]
    pub const fn as_variable(self) -> Option<TypeVariable> {
        match self.0 {
            Repr::Var(index) => Some(TypeVariable {
                index,
                rigid: false,
            }),
            Repr::Rigid(index) => Some(TypeVariable { index, rigid: true }),
            Repr::Interned(_) => None,
        }
    }

    /// Returns whether the type contains a flexible variable, which inference
    /// may replace. A type without one is already resolved.
    #[must_use]
    pub const fn flexible(self) -> bool {
        match self.0 {
            Repr::Var(_) => true,
            Repr::Rigid(_) => false,
            Repr::Interned(node) => node.flexible,
        }
    }

    /// Returns whether the type contains any variable, flexible or rigid.
    #[must_use]
    pub const fn has_variables(self) -> bool {
        match self.0 {
            Repr::Var(_) | Repr::Rigid(_) => true,
            Repr::Interned(node) => node.variables,
        }
    }

    /// Returns the number of types that this type is made of, including itself.
    pub(super) const fn size(self) -> u32 {
        match self.0 {
            Repr::Var(_) | Repr::Rigid(_) => 1,
            Repr::Interned(node) => node.size,
        }
    }

    /// The types directly inside this one, in order.
    #[must_use]
    pub fn parts(self) -> Vec<Self> {
        match self.0 {
            Repr::Var(_) | Repr::Rigid(_) => Vec::new(),
            Repr::Interned(node) => node.kind.parts(),
        }
    }
}

impl Kind {
    fn parts(&self) -> Vec<Ty> {
        match self {
            Self::Named(_, parts) | Self::Tuple(parts) => parts.to_vec(),
            Self::Function(parameters, _, result) => {
                parameters.iter().copied().chain([*result]).collect()
            }
            Self::Variants(tags, tail) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .chain(*tail)
                .collect(),
            Self::Record(fields, tail) => fields
                .iter()
                .map(|(_, field)| *field)
                .chain(*tail)
                .collect(),
        }
    }
}

impl From<&Self> for Ty {
    fn from(ty: &Self) -> Self {
        *ty
    }
}

impl PartialEq for Ty {
    fn eq(&self, other: &Self) -> bool {
        match (self.0, other.0) {
            (Repr::Var(a), Repr::Var(b)) | (Repr::Rigid(a), Repr::Rigid(b)) => a == b,
            (Repr::Interned(a), Repr::Interned(b)) => std::ptr::eq(a, b),
            _ => false,
        }
    }
}

impl Eq for Ty {}

impl Hash for Ty {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let (kind, number) = match self.0 {
            Repr::Var(index) => (0, index),
            Repr::Rigid(index) => (1, index),
            Repr::Interned(node) => (2, node.number),
        };
        state.write_u64(kind << 32 | u64::from(number));
    }
}

impl fmt::Debug for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.view().fmt(f)
    }
}
