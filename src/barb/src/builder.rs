//! Builds function bodies.
//!
//! [`Program::define`] creates a [`Builder`]. Each operation on it adds a
//! binding and returns the [`Atom`] that reads it, so the caller never writes a
//! `Let` or numbers a local.

use num_bigint::BigUint;

use super::model::{Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, Local, TypeId};
use super::places::{PlaceId, Places};
use super::program::Program;
use super::{ConstructionError, Value};

/// Builds the body of one function.
///
/// Bindings are collected in order and become a `Body` when the scope closes.
/// Locals are numbered by de Bruijn level, so a binding keeps its number when
/// more code is added around or after it.
#[derive(Debug)]
pub struct Builder<'a> {
    program: &'a mut Program,
    pending: Vec<ExprId>,
    level: u32,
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
            pending: Vec::new(),
            level: 0,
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
        if self.level.checked_sub(1).map(Local) == Some(value.0)
            && let Some(&expression) = self.pending.last()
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
        let args = self.program.terms.store_atoms(args.iter().copied());
        self.emit(Expr::Con(ctor, args))
    }

    /// Adds a saturated call of a definition.
    pub fn call(&mut self, function: FnId, args: &[Atom]) -> Atom {
        let args = self.program.terms.store_atoms(args.iter().copied());
        self.emit(Expr::Call(function, args))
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
        self.emit(Expr::Static(value))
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
        let arms = self.program.terms.store_arms(&arms);
        self.emit(Expr::Match(scrutinee, arms))
    }

    /// Adds `expr` as the next binding and returns its local.
    fn emit(&mut self, expr: Expr) -> Atom {
        let id = self.program.terms.push(expr);
        self.bind(id)
    }

    fn bind(&mut self, id: ExprId) -> Atom {
        self.pending.push(id);
        let bound = Atom(Local(self.level));
        self.level += 1;
        bound
    }

    /// Builds a nested scope whose first `bound` locals are bound by the scope
    /// itself.
    fn scope(&mut self, bound: u32, build: impl FnOnce(&mut Self, &[Atom]) -> Atom) -> Body {
        let outer = std::mem::take(&mut self.pending);
        let level = self.level;
        let binders: Vec<Atom> = (0..bound).map(|at| Atom(Local(level + at))).collect();
        self.level = level + bound;

        let result = build(self, &binders);
        let body = self.close(result);

        self.pending = outer;
        self.level = level;
        body
    }

    /// Ends the scope with `result` as its tail. If `result` reads the last
    /// binding, that expression becomes the tail, since nothing else can read
    /// it.
    fn close(&mut self, result: Atom) -> Body {
        let mut pending = std::mem::take(&mut self.pending);
        let last = self.level.checked_sub(1).map(Local);
        let tail = match pending.pop() {
            Some(expr) if last == Some(result.0) => expr,
            Some(expr) => {
                pending.push(expr);
                self.program.terms.push(Expr::Atom(result))
            }
            None => self.program.terms.push(Expr::Atom(result)),
        };
        self.program.terms.store_body(&pending, tail)
    }
}
