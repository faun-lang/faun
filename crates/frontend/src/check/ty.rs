//! Types as checking holds them, each held once.
//!
//! A [`Ty`] is a variable, flexible or rigid, held in place, or a handle to
//! the one copy of a type made of other types, the way a [`Symbol`] is to
//! its name: copying one copies two words, two are equal when they are
//! the same copy, and hashing one hashes the number it was given when
//! first made. Every expression a program writes has a type, and the ten
//! thousand numerals of a table share the one `Int` rather than each
//! holding its own.
//!
//! Each copy knows whether it holds a flexible variable, which a binding
//! could make another type: one that holds none is resolved already, so
//! resolving it is answering it. Each is made once, by [`Ty::intern`], and
//! kept for the rest of the process, as a concrete type is
//! ([`crate::specialize`]): a compilation's types are few beside its
//! expressions, and compilations in one process share most of them.

use crate::ast::Arrow;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{LazyLock, Mutex};

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::Symbol;

/// A type: a variable, or a handle to what [`Ty::view`] reads.
#[derive(Clone, Copy)]
pub struct Ty(Repr);

#[derive(Clone, Copy)]
enum Repr {
    Var(u32),
    Rigid(u32),
    Interned(&'static Node),
}

struct Node {
    /// Which this is of the types made so far, in the order they were.
    number: u32,
    /// Whether a flexible variable is in it, which a binding may replace.
    flexible: bool,
    /// Whether any variable is in it, flexible or rigid.
    variables: bool,
    kind: Kind,
}

/// What a type other than a variable is made of.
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

/// What a type is, as read through [`Ty::view`].
#[derive(Clone, Copy, Debug)]
pub enum View {
    /// A variable inference may bind.
    Var(u32),
    /// A variable a signature names, which only its caller chooses.
    Rigid(u32),
    Named(Symbol, &'static [Ty]),
    Function(&'static [Ty], Ty),
    /// A tag row: the tags it holds, and where it is open, a tail standing
    /// for the rest. A tail is a variable, which unification may widen, or
    /// rigid: a signed definition's own result row, which its body may not
    /// widen and each caller may.
    Variants(TagList, Option<Ty>),
    /// A record's fields, and where it is open, a tail standing for the
    /// fields a caller's record has besides.
    Record(&'static [(Symbol, Ty)], Option<Ty>),
    /// A positional product of two or more.
    Tuple(&'static [Ty]),
}

/// A variable of a type as a scheme or a substitution names it.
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

/// Every type made, by what it is made of.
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

    /// Which arrow a function's type has. Inference does not compare it: a
    /// pure function goes where an effect may, so `second_class` checks it
    /// where functions are passed.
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

    /// A record of `fields`, held in the order of their symbols, so that
    /// two records written in two orders are one type.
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

    /// The type made of `kind`: the one already made, or a new one.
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
        let number = u32::try_from(interned.len()).expect("fewer than 4G types");
        let node: &'static Node = Box::leak(Box::new(Node {
            number,
            flexible,
            variables,
            kind,
        }));
        interned.insert(&node.kind, node);
        drop(interned);
        Self(Repr::Interned(node))
    }

    /// What this type is.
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

    /// The variable this is, where it is one.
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

    /// Whether a flexible variable is in it, which a binding may replace:
    /// one with none is resolved already.
    #[must_use]
    pub const fn flexible(self) -> bool {
        match self.0 {
            Repr::Var(_) => true,
            Repr::Rigid(_) => false,
            Repr::Interned(node) => node.flexible,
        }
    }

    /// Whether any variable is in it, flexible or rigid.
    #[must_use]
    pub const fn has_variables(self) -> bool {
        match self.0 {
            Repr::Var(_) | Repr::Rigid(_) => true,
            Repr::Interned(node) => node.variables,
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
    /// The types directly inside this one, in order.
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

/// A type as a snapshot writes it: its whole structure, which reading it
/// back makes again, or finds made.
#[derive(Serialize, Deserialize)]
enum Wire {
    Var(u32),
    Rigid(u32),
    Named(Symbol, Vec<Ty>),
    Function(Vec<Ty>, Arrow, Ty),
    Variants(Vec<(Symbol, Vec<Ty>)>, Option<Ty>),
    Record(Vec<(Symbol, Ty)>, Option<Ty>),
    Tuple(Vec<Ty>),
}

impl Serialize for Ty {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let wire = match self.view() {
            View::Var(index) => Wire::Var(index),
            View::Rigid(index) => Wire::Rigid(index),
            View::Named(name, arguments) => Wire::Named(name, arguments.to_vec()),
            View::Function(parameters, result) => {
                Wire::Function(parameters.to_vec(), self.arrow(), result)
            }
            View::Variants(tags, tail) => Wire::Variants(
                tags.iter()
                    .map(|(name, fields)| (*name, fields.to_vec()))
                    .collect(),
                tail,
            ),
            View::Record(fields, tail) => Wire::Record(fields.to_vec(), tail),
            View::Tuple(members) => Wire::Tuple(members.to_vec()),
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Ty {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(match Wire::deserialize(deserializer)? {
            Wire::Var(index) => Self::var(index),
            Wire::Rigid(index) => Self::rigid(index),
            Wire::Named(name, arguments) => Self::named(name, arguments),
            Wire::Function(parameters, arrow, result) => Self::function(parameters, arrow, result),
            Wire::Variants(tags, tail) => Self::variants(tags, tail),
            Wire::Record(fields, tail) => Self::record(fields, tail),
            Wire::Tuple(members) => Self::tuple(members),
        })
    }
}
