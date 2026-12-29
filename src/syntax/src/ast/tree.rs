//! The vectors that store the nodes of a file, and the indices into them.

use super::{
    Arm, Constraint, ConstructorDecl, Dependency, Export, Exposure, Expr, Field, Guarded,
    HeaderField, MethodItem, Name, Pattern, PatternField, Span, Statement, StringPart, Type,
    TypeField,
};
use crate::code::index;
use std::marker::PhantomData;
use std::ops::Index;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ExprId(u32);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PatternId(u32);

/// Several nodes that follow each other in a vector of a [`Tree`], such as the
/// arguments of a call.
pub struct Run<T> {
    start: u32,
    end: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Run<T> {
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            start: 0,
            end: 0,
            of: PhantomData,
        }
    }

    #[must_use]
    pub fn len(self) -> usize {
        index(self.end - self.start)
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }
}

impl<T> Clone for Run<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Run<T> {}

impl<T> PartialEq for Run<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.start, self.end) == (other.start, other.end)
    }
}

impl<T> Eq for Run<T> {}

impl<T> Default for Run<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> std::fmt::Debug for Run<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tree {
    exprs: Vec<Expr>,
    patterns: Vec<Pattern>,
    expr_runs: Vec<ExprId>,
    pattern_runs: Vec<PatternId>,
    names: Vec<Name>,
    texts: Vec<Span>,
    parts: Vec<StringPart>,
    fields: Vec<Field>,
    pattern_fields: Vec<PatternField>,
    arms: Vec<Arm>,
    guarded: Vec<Guarded>,
    statements: Vec<Statement>,
    types: Vec<Type>,
    type_runs: Vec<TypeId>,
    constructors: Vec<ConstructorDecl>,
    type_fields: Vec<TypeField>,
    constraints: Vec<Constraint>,
    methods: Vec<MethodItem>,
    header_fields: Vec<HeaderField>,
    dependencies: Vec<Dependency>,
    exposures: Vec<Exposure>,
    exports: Vec<Export>,
}

/// A node that a [`Run`] can contain.
pub trait Pooled: Copy + Sized {
    #[doc(hidden)]
    fn pool(tree: &Tree) -> &Vec<Self>;
    #[doc(hidden)]
    fn pool_mut(tree: &mut Tree) -> &mut Vec<Self>;
}

macro_rules! pooled {
    ($($ty:ty => $field:ident),* $(,)?) => {$(
        impl Pooled for $ty {
            fn pool(tree: &Tree) -> &Vec<Self> {
                &tree.$field
            }
            fn pool_mut(tree: &mut Tree) -> &mut Vec<Self> {
                &mut tree.$field
            }
        }
    )*
        impl Tree {
            pub(crate) fn clear(&mut self) {
                self.exprs.clear();
                self.patterns.clear();
                self.types.clear();
                $(self.$field.clear();)*
            }
        }
    };
}

pooled! {
    ExprId => expr_runs,
    PatternId => pattern_runs,
    Name => names,
    Span => texts,
    StringPart => parts,
    Field => fields,
    PatternField => pattern_fields,
    Arm => arms,
    Guarded => guarded,
    Statement => statements,
    TypeId => type_runs,
    ConstructorDecl => constructors,
    TypeField => type_fields,
    Constraint => constraints,
    MethodItem => methods,
    HeaderField => header_fields,
    Dependency => dependencies,
    Exposure => exposures,
    Export => exports,
}

fn place(len: usize) -> u32 {
    u32::try_from(len).expect("an AST node count must fit in a u32")
}

impl Index<ExprId> for Tree {
    type Output = Expr;
    fn index(&self, id: ExprId) -> &Expr {
        &self.exprs[index(id.0)]
    }
}

impl Index<TypeId> for Tree {
    type Output = Type;
    fn index(&self, id: TypeId) -> &Type {
        &self.types[index(id.0)]
    }
}

impl Index<PatternId> for Tree {
    type Output = Pattern;
    fn index(&self, id: PatternId) -> &Pattern {
        &self.patterns[index(id.0)]
    }
}

impl Tree {
    /// The source range and number of parameters of each lambda. A section
    /// such as `.append(x)` has one.
    ///
    /// The record of a builder, `f.{a: x, b: y}`, counts as one that takes the
    /// fields combined so far and the last one.
    pub fn lambdas(&self) -> impl Iterator<Item = (Span, usize)> + '_ {
        self.exprs.iter().filter_map(|e| match e.kind {
            super::ExprKind::Lambda(params, _) => Some((e.span, params.len())),
            super::ExprKind::Section(_) => Some((e.span, 1)),
            super::ExprKind::Build { record, .. } => Some((self[record].span, 2)),
            _ => None,
        })
    }

    /// Estimate common node counts from the token count, including punctuation.
    pub(crate) fn for_tokens(count: usize) -> Self {
        Self {
            exprs: Vec::with_capacity(count / 2),
            expr_runs: Vec::with_capacity(count / 4),
            patterns: Vec::with_capacity(count / 5),
            pattern_runs: Vec::with_capacity(count / 5),
            statements: Vec::with_capacity(count / 32),
            types: Vec::with_capacity(count / 16),
            ..Self::default()
        }
    }

    #[inline]
    pub(crate) fn add(&mut self, expr: Expr) -> ExprId {
        let id = ExprId(place(self.exprs.len()));
        self.exprs.push(expr);
        id
    }

    pub(crate) fn add_type(&mut self, ty: Type) -> TypeId {
        let id = TypeId(place(self.types.len()));
        self.types.push(ty);
        id
    }

    pub(crate) fn add_pattern(&mut self, pattern: Pattern) -> PatternId {
        let id = PatternId(place(self.patterns.len()));
        self.patterns.push(pattern);
        id
    }

    pub(crate) fn run<T: Pooled>(&mut self, items: &[T]) -> Run<T> {
        let pool = T::pool_mut(self);
        let start = place(pool.len());
        pool.extend_from_slice(items);
        Run {
            start,
            end: place(pool.len()),
            of: PhantomData,
        }
    }

    /// Returns a run of `count` empty nodes, to fill with [`Self::set`].
    pub(crate) fn reserve<T: Pooled + Default>(&mut self, count: usize) -> Run<T> {
        let pool = T::pool_mut(self);
        let start = place(pool.len());
        pool.resize(pool.len() + count, T::default());
        Run {
            start,
            end: place(pool.len()),
            of: PhantomData,
        }
    }

    pub(crate) fn set<T: Pooled>(&mut self, run: Run<T>, at: usize, item: T) {
        assert!(at < run.len(), "within the run");
        T::pool_mut(self)[index(run.start) + at] = item;
    }

    #[must_use]
    pub fn get<T: Pooled>(&self, run: Run<T>, at: usize) -> T {
        self[run][at]
    }
}

impl<T: Pooled> Index<Run<T>> for Tree {
    type Output = [T];
    fn index(&self, run: Run<T>) -> &[T] {
        &T::pool(self)[index(run.start)..index(run.end)]
    }
}
