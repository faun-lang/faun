//! Concrete types, each stored once.
//!
//! A [`Type`] is a pointer to the only copy of its structure. Copying a type
//! copies the pointer. Two types are equal if their pointers are, and the hash
//! of a type is the hash of its number. Specialization stores a type in every
//! expression and in the key of every function, so these operations have to be
//! cheap.
//!
//! [`Type::new`] makes each structure and keeps it for the rest of the process.
//! A compilation has few types, and the compilations in one process share most
//! of them.

use crate::ast::Arrow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{LazyLock, Mutex};

use rustc_hash::FxHashMap as HashMap;

use super::Signature;
use crate::Symbol;
use crate::check::Ty;

/// A concrete type. [`Type::kind`] gives its structure.
#[derive(Clone, Copy)]
pub(crate) struct Type(&'static Node);

struct Node {
    /// The number of types that were made before this one.
    number: u32,
    size: u32,
    kind: TypeKind,
}

/// The structure of a concrete type.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum TypeKind {
    Named(Symbol, Vec<Type>),
    Function(Signature),
    /// A closed tag row, with its tags sorted by name
    /// ([`Symbols::order`](crate::Symbols)).
    ///
    /// A row therefore has one type however it is written, and a tag's number
    /// depends only on the row. The empty row is the type without values.
    Variants(Vec<(Symbol, Vec<Type>)>),
    /// A closed record, with its fields sorted by name. It is built, compared,
    /// hashed and shown in that order.
    Record(Vec<(Symbol, Type)>),
    /// A tuple of two or more members.
    Tuple(Vec<Type>),
}

/// The types made so far, by their structure.
static TYPES: LazyLock<Mutex<HashMap<&'static TypeKind, Type>>> =
    LazyLock::new(|| Mutex::new(HashMap::default()));

impl Type {
    /// Converts this type to the form that the checker uses.
    pub(crate) fn to_checked(self) -> Ty {
        let all = |types: &[Self]| types.iter().map(|ty| ty.to_checked()).collect();
        match self.kind() {
            TypeKind::Named(name, arguments) => Ty::named(*name, all(arguments)),
            TypeKind::Function(signature) => Ty::function(
                all(&signature.parameters),
                Arrow::Pure,
                signature.result.to_checked(),
            ),
            TypeKind::Variants(tags) => Ty::variants(
                tags.iter()
                    .map(|(tag, fields)| (*tag, all(fields)))
                    .collect(),
                None,
            ),
            TypeKind::Record(fields) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, ty.to_checked()))
                    .collect(),
                None,
            ),
            TypeKind::Tuple(members) => Ty::tuple(all(members)),
        }
    }

    /// The type with the structure `kind`. It is made if it doesn't exist yet.
    pub(crate) fn new(kind: TypeKind) -> Self {
        let mut types = TYPES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(&ty) = types.get(&kind) {
            return ty;
        }
        let number = u32::try_from(types.len()).expect("fewer than 4G types");
        let size = kind
            .parts()
            .iter()
            .fold(1, |size: u32, part| size.saturating_add(part.size()));
        let node: &'static Node = Box::leak(Box::new(Node { number, size, kind }));
        let ty = Self(node);
        types.insert(&node.kind, ty);
        ty
    }

    pub(crate) const fn kind(self) -> &'static TypeKind {
        &self.0.kind
    }

    /// The number of types in the whole structure, including this one.
    pub(super) const fn size(self) -> u32 {
        self.0.size
    }

    pub(crate) fn named(name: Symbol, arguments: Vec<Self>) -> Self {
        Self::new(TypeKind::Named(name, arguments))
    }

    pub(crate) fn function(signature: Signature) -> Self {
        Self::new(TypeKind::Function(signature))
    }

    pub(crate) fn tuple(members: Vec<Self>) -> Self {
        Self::new(TypeKind::Tuple(members))
    }
}

impl TypeKind {
    /// The types directly inside this one, in order.
    pub(super) fn parts(&self) -> Vec<Type> {
        match self {
            Self::Named(_, parts) | Self::Tuple(parts) => parts.clone(),
            Self::Function(signature) => signature
                .parameters
                .iter()
                .copied()
                .chain([signature.result])
                .collect(),
            Self::Variants(tags) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .collect(),
            Self::Record(fields) => fields.iter().map(|(_, field)| *field).collect(),
        }
    }
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Type {}

impl Hash for Type {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.number.hash(state);
    }
}

/// Types are ordered by structure. Their numbers depend on the order in which
/// they were made, which can differ between two compilations.
impl Ord for Type {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            Ordering::Equal
        } else {
            self.kind().cmp(other.kind())
        }
    }
}

impl PartialOrd for Type {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.kind().fmt(f)
    }
}
