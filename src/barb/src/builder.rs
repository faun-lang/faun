//! Builds function bodies.
//!
//! [`Program::define`] creates a [`Builder`]. Each operation on it adds a
//! binding and returns the [`Atom`] that reads it, so the caller never writes a
//! `Let` or numbers a local.

use num_bigint::BigUint;

use super::model::{Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, TypeId};
use super::places::{PlaceId, Places};
use super::program::Program;
use super::terms::TermArena;
use super::{ConstructionError, Value};

/// Builds the body of one function.
///
/// Bindings are collected in order and become a `Body` when the scope closes.
/// Locals are numbered by de Bruijn level, so a binding keeps its number when
/// more code is added around or after it.
#[derive(Debug)]
pub struct Builder<'a> {
    program: &'a mut Program,
    pending: Scope,
}

impl Builder<'_> {
    /// Builds a body whose first locals are the function's parameters.
    pub(super) fn build(
        program: &mut Program,
        arity: u32,
        build: impl FnOnce(&mut Builder, &[Atom]) -> Atom,
    ) -> Body {
        let mut builder = Builder {
            program,
            pending: Scope::at(0),
        };
        builder.scope(arity, build)
    }

    /// Returns the source locations that the program records.
    #[must_use]
    pub const fn places(&self) -> &Places {
        self.program.places()
    }

    /// Records the source location of the expression just added, if `value`
    /// reads it.
    ///
    /// It does nothing for a match, because the arms record their own
    /// locations.
    pub fn note_expression(&mut self, value: Atom, place: PlaceId) {
        if let Some(expression) = self.pending.last_binding(value)
            && !matches!(
                self.program.expr(expression),
                Expr::Atom(_) | Expr::Match(..)
            )
        {
            self.program.terms.set_place(expression, Some(place));
        }
    }

    /// Adds a saturated constructor application.
    pub fn con(&mut self, ctor: CtorId, args: &[Atom]) -> Atom {
        self.pending.con(self.program, ctor, args.iter().copied())
    }

    /// Adds a saturated call of a definition.
    pub fn call(&mut self, function: FnId, args: &[Atom]) -> Atom {
        self.pending
            .call(self.program, function, args.iter().copied())
    }

    /// Stores a number in the program's pool, to be read with [`Self::known`].
    ///
    /// # Errors
    /// If the type is undefined or is not a natural-number shape.
    pub fn number(&mut self, id: TypeId, value: u64) -> Result<ConstId, ConstructionError> {
        self.program.intern_number(id, value)
    }

    /// Stores a natural of any size in the program's pool.
    ///
    /// # Errors
    /// If the type is undefined or is not a natural-number shape.
    pub fn natural(&mut self, id: TypeId, value: &BigUint) -> Result<ConstId, ConstructionError> {
        self.program.intern_natural(id, value)
    }

    /// Checks a constructor value and stores it in the program's pool.
    ///
    /// # Errors
    /// If the value does not have the declared type and shape.
    pub fn value(&mut self, id: TypeId, value: &Value) -> Result<ConstId, ConstructionError> {
        self.program.intern(id, value)
    }

    /// Stores bytes as a list in the program's pool. The element type must be a
    /// natural or wrap one.
    ///
    /// # Errors
    /// If the type is undefined or does not have that structural shape.
    pub fn bytes(&mut self, id: TypeId, bytes: &[u8]) -> Result<ConstId, ConstructionError> {
        self.program.intern_byte_spine(id, bytes)
    }

    /// Adds a binding of a constant from the pool.
    pub fn known(&mut self, value: ConstId) -> Atom {
        self.pending.push(self.program, Expr::Static(value))
    }

    /// Adds a match on `scrutinee`, whose type is `owner`. `arm` is called for
    /// each constructor of `owner` in tag order, so the match is always
    /// exhaustive.
    ///
    /// `arm` gets the constructor and the locals of its fields. Two arms use
    /// the same numbers for their locals.
    ///
    /// # Panics
    ///
    /// If the type has more constructors than fit in a `u32`, or a constructor
    /// has more fields than that.
    pub fn match_(
        &mut self,
        scrutinee: Atom,
        owner: TypeId,
        mut arm: impl FnMut(&mut Self, CtorId, &[Atom]) -> Atom,
    ) -> Atom {
        let count =
            u32::try_from(self.program.ctors(owner).len()).expect("a sane constructor count");
        let mut arms =
            Vec::with_capacity(usize::try_from(count).expect("a count that fits a pointer"));
        for tag in 0..count {
            let ctor = self.program.ctor_at(owner, tag);
            let fields =
                u32::try_from(self.program.fields(ctor).len()).expect("a sane constructor arity");
            let body = self.scope(fields, |builder, bound| arm(builder, ctor, bound));
            arms.push(Arm { ctor, body });
        }
        self.pending.match_(self.program, scrutinee, &arms)
    }

    /// The arm's fields come after all locals in the enclosing body.
    fn scope(&mut self, bound: u32, build: impl FnOnce(&mut Self, &[Atom]) -> Atom) -> Body {
        let level = self.pending.level();
        let base = level + usize::try_from(bound).expect("an arity that fits a pointer");
        let binders: Vec<_> = (level..base).map(Atom::at).collect();
        let outer = std::mem::replace(&mut self.pending, Scope::at(base));
        let result = build(self, &binders);
        std::mem::replace(&mut self.pending, outer).close(self.program, result)
    }
}

/// Bindings under construction. The first binding gets local `base`.
#[derive(Debug)]
pub(super) struct Scope {
    base: usize,
    bindings: Vec<ExprId>,
}

impl Scope {
    pub(super) const fn at(base: usize) -> Self {
        Self {
            base,
            bindings: Vec::new(),
        }
    }

    pub(super) const fn base(&self) -> usize {
        self.base
    }

    pub(super) const fn level(&self) -> usize {
        self.base + self.bindings.len()
    }

    pub(super) fn binding(&self, atom: Atom) -> Option<ExprId> {
        self.bindings
            .get(atom.0.index().checked_sub(self.base)?)
            .copied()
    }

    pub(super) fn last_binding(&self, atom: Atom) -> Option<ExprId> {
        let &last = self.bindings.last()?;
        (atom.0.index() == self.level() - 1).then_some(last)
    }

    pub(super) fn bind(&mut self, id: ExprId) -> Atom {
        let local = Atom::at(self.level());
        self.bindings.push(id);
        local
    }

    pub(super) fn pop(&mut self) -> Option<ExprId> {
        self.bindings.pop()
    }

    pub(super) fn push(&mut self, program: &mut Program, expr: Expr) -> Atom {
        self.bind(program.terms.push(expr))
    }

    pub(super) fn call(
        &mut self,
        program: &mut Program,
        callee: FnId,
        args: impl IntoIterator<Item = Atom>,
    ) -> Atom {
        let args = program.terms.store_atoms(args);
        self.push(program, Expr::Call(callee, args))
    }

    pub(super) fn con(
        &mut self,
        program: &mut Program,
        ctor: CtorId,
        fields: impl IntoIterator<Item = Atom>,
    ) -> Atom {
        let fields = program.terms.store_atoms(fields);
        self.push(program, Expr::Con(ctor, fields))
    }

    pub(super) fn match_(&mut self, program: &mut Program, on: Atom, arms: &[Arm]) -> Atom {
        let arms = program.terms.store_arms(arms);
        self.push(program, Expr::Match(on, arms))
    }

    pub(super) fn close(self, program: &mut Program, result: Atom) -> Body {
        self.finish(&mut program.terms, Expr::Atom(result), None)
    }

    /// Turn `y = f(x); y` into `f(x)`, keeping the binding's source location.
    pub(super) fn finish(
        mut self,
        terms: &mut TermArena,
        tail: Expr,
        place: Option<PlaceId>,
    ) -> Body {
        let tail = if let Expr::Atom(atom) = tail
            && let Some(id) = self.last_binding(atom)
        {
            self.pop();
            id
        } else {
            terms.push_at(tail, place)
        };
        terms.store_body(&self.bindings, tail)
    }
}
