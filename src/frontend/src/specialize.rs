//! Specialize polymorphic HIR into concrete terms.
//!
//! Barb requires concrete types, while callbacks remain explicit until
//! [`crate::callbacks`] lowers them. Reject recursively growing call types
//! because another call would grow them again.

#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use crate::diagnostic::ModuleSite;
use crate::literal::{IntegerLiteral, Notation, Sign};
use rustc_hash::FxHashMap as HashMap;
use std::rc::Rc;

use num_bigint::{BigInt, BigUint};

use crate::ast::Span;
use crate::blessed::NumeralType;
use crate::blessed::{LiteralExpr, PreludeIds};
use crate::check::{
    Equations, InferredBound, InferredScheme, Instance as SchemeInstance, NumeralOperation, Ty,
    TypeVariable, View,
};
use crate::context::Context;
use crate::declarations::Data;
use crate::diagnostic::{Defect, LocateDefect, PassError, StepError, defect};
use crate::hir as h;
use crate::narrow::{Narrowed, Narrowings};
use crate::typed as t;
use crate::{ModuleId, Symbol, Symbols};

mod structural;
mod types;

pub(crate) use types::{Type, TypeKind};

impl Type {
    /// The empty row has no inhabitants.
    pub(crate) fn empty() -> Self {
        Self::new(TypeKind::Variants(Vec::new()))
    }

    /// Ordering by name makes equivalent rows share a representation.
    pub(crate) fn row(mut tags: Vec<(Symbol, Vec<Self>)>, symbols: &Symbols) -> Self {
        symbols.sort_named(&mut tags);
        Self::new(TypeKind::Variants(tags))
    }

    /// Ordering by name makes equivalent record types share a representation.
    pub(crate) fn record(mut fields: Vec<(Symbol, Self)>, symbols: &Symbols) -> Self {
        symbols.sort_named(&mut fields);
        Self::new(TypeKind::Record(fields))
    }

    fn into_signature(self) -> Result<Signature, Defect> {
        match self.kind() {
            TypeKind::Function(signature) => Ok(signature.clone()),
            _ => Err(defect("a checked function has a non-function type")),
        }
    }

    pub(crate) fn constructors(
        self,
        data: &HashMap<Symbol, Data>,
        symbols: &Symbols,
    ) -> Result<Vec<(Symbol, Vec<Self>)>, Defect> {
        if let TypeKind::Variants(tags) = self.kind() {
            return Ok(tags.clone());
        }
        let applied = self
            .applied(data)?
            .ok_or_else(|| defect("a matched type has no constructors"))?;
        let declared = applied.constructors();
        declared
            .map(|(name, fields)| Ok((name, applied.types(fields, symbols)?)))
            .collect()
    }

    /// The fields `constructor` has at this type, if it is one of its
    /// constructors.
    pub(crate) fn fields_of(
        self,
        constructor: Symbol,
        data: &HashMap<Symbol, Data>,
        symbols: &Symbols,
    ) -> Result<Option<Vec<Self>>, Defect> {
        if let TypeKind::Variants(tags) = self.kind() {
            let tag = tags.iter().find(|(tag, _)| *tag == constructor);
            return Ok(tag.map(|(_, fields)| fields.clone()));
        }
        let Some(applied) = self.applied(data)? else {
            return Ok(None);
        };
        let declared = applied
            .constructors()
            .find(|(name, _)| *name == constructor);
        declared
            .map(|(_, fields)| applied.types(fields, symbols))
            .transpose()
    }

    /// The record a declared type wraps, at this type.
    pub(crate) fn wrapped(
        self,
        data: &HashMap<Symbol, Data>,
        symbols: &Symbols,
    ) -> Result<Option<Self>, Defect> {
        let Some(applied) = self.applied(data)? else {
            return Ok(None);
        };
        let wrapper = applied.data.wrapper.as_ref();
        wrapper
            .map(|wrapper| surface_type(&wrapper.field, &applied.variables, symbols))
            .transpose()
    }

    fn applied(self, data: &HashMap<Symbol, Data>) -> Result<Option<Applied<'_>>, Defect> {
        let TypeKind::Named(name, arguments) = self.kind() else {
            return Ok(None);
        };
        let Some(data) = data.get(name) else {
            return Ok(None);
        };
        if data.parameters.len() != arguments.len() {
            return Err(defect("a type has the wrong number of arguments"));
        }
        let parameters = data.parameters.iter().copied();
        Ok(Some(Applied {
            data,
            variables: parameters.zip(arguments.iter().copied()).collect(),
        }))
    }

    /// Whether this type has values. `{a: [], b: Nat}` has none, because its
    /// first field has none.
    pub(crate) fn has_values(
        self,
        data: &HashMap<Symbol, Data>,
        symbols: &Symbols,
    ) -> Result<bool, Defect> {
        self.has_values_within(&mut HashMap::default(), data, symbols)
    }

    /// `tested` maps a type to true if it has values, and to false while its
    /// parts are being tested. A type that contains itself has values only if it
    /// has one without a second value of the type inside.
    fn has_values_within(
        self,
        tested: &mut HashMap<Self, bool>,
        data: &HashMap<Symbol, Data>,
        symbols: &Symbols,
    ) -> Result<bool, Defect> {
        if let Some(has_values) = tested.get(&self) {
            return Ok(*has_values);
        }
        let shapes = match self.kind() {
            TypeKind::Record(fields) => vec![fields.iter().map(|(_, ty)| *ty).collect()],
            TypeKind::Tuple(members) => vec![members.clone()],
            TypeKind::Variants(tags) => tags.iter().map(|(_, fields)| fields.clone()).collect(),
            // Only the host creates values of an opaque type.
            TypeKind::Named(name, _) if data.get(name).is_none_or(Data::is_opaque) => {
                return Ok(true);
            }
            TypeKind::Named(..) => {
                let constructors = self.constructors(data, symbols)?;
                constructors.into_iter().map(|(_, fields)| fields).collect()
            }
            TypeKind::Function(_) => return Ok(true),
        };
        tested.insert(self, false);
        let mut has_values = false;
        for parts in shapes {
            has_values = true;
            for part in parts {
                has_values = has_values && part.has_values_within(tested, data, symbols)?;
            }
            if has_values {
                break;
            }
        }
        if has_values {
            tested.insert(self, true);
        } else {
            tested.remove(&self);
        }
        Ok(has_values)
    }

    pub(crate) fn members(self) -> Option<Vec<Self>> {
        match self.kind() {
            TypeKind::Record(fields) => Some(fields.iter().map(|(_, ty)| *ty).collect()),
            TypeKind::Tuple(members) => Some(members.clone()),
            _ => None,
        }
    }
}

/// A declared type with its parameters bound to one type's arguments.
struct Applied<'a> {
    data: &'a Data,
    variables: HashMap<Symbol, Type>,
}

impl Applied<'_> {
    /// Each constructor with its fields as declared, the wrapper's last.
    fn constructors(&self) -> impl Iterator<Item = (Symbol, &[h::Type])> {
        let declared = self.data.constructors.iter();
        let wrapper = self.data.wrapper.iter();
        declared
            .map(|each| (each.name, each.fields.as_slice()))
            .chain(wrapper.map(|each| (each.constructor, std::slice::from_ref(&each.field))))
    }

    fn types(&self, written: &[h::Type], symbols: &Symbols) -> Result<Vec<Type>, Defect> {
        let types = written.iter();
        types
            .map(|ty| surface_type(ty, &self.variables, symbols))
            .collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Signature {
    pub(crate) parameters: Vec<Type>,
    pub(crate) result: Type,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FunctionKey {
    pub(crate) name: Symbol,
    pub(crate) signature: Signature,
    pub(crate) instance: Instance,
}

/// Includes definitions created by [`crate::callbacks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Instance {
    Written,
    Called(u32),
    Lambda(u32),
    /// Continuing branches share a join function so they do not duplicate the
    /// rest of the body.
    Join(u32),
}

/// A phase parameter on function-value forms excludes them from first-order
/// terms.
pub(crate) trait Phase: Clone + std::fmt::Debug {}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Callable;

impl Phase for Callable {}

#[derive(Clone, Copy, Debug)]
pub(crate) enum FirstOrder {}

impl Phase for FirstOrder {}

impl FirstOrder {
    pub(crate) const fn absurd(self) -> ! {
        match self {}
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Program<F: Phase = Callable> {
    pub(crate) entry: Option<FunctionKey>,
    pub(crate) functions: Vec<Function<F>>,
    pub(crate) data: HashMap<Symbol, Data>,
}

#[derive(Clone, Debug)]
pub(crate) struct Function<F: Phase = Callable> {
    pub(crate) key: FunctionKey,
    /// Where it is written, or first needed if the compiler creates it.
    pub(crate) site: ModuleSite,
    /// How many of its first parameters a lambda captured.
    pub(crate) captured: usize,
    pub(crate) definition: Definition<F>,
}

impl<F: Phase> Function<F> {
    /// External providers have no clauses to visit.
    pub(crate) const fn clauses(&self) -> &[Clause<F>] {
        match &self.definition {
            Definition::Body(clauses) => clauses.as_slice(),
            Definition::External(_) => &[],
        }
    }

    pub(crate) fn for_each_expr<'a>(&'a self, mut visit: impl FnMut(&'a Expr<F>)) {
        for expression in self.clauses().iter().flat_map(Clause::exprs) {
            expression.for_each_within(&mut visit);
        }
    }
}

/// An external provider has no body, even if a body could have no clauses.
#[derive(Clone, Debug)]
pub(crate) enum Definition<F: Phase = Callable> {
    External(Symbol),
    Body(Vec<Clause<F>>),
}

impl<F: Phase> Definition<F> {
    /// The routine of the target that this is, which has no body.
    pub(crate) const fn provider(&self) -> Option<Symbol> {
        match self {
            Self::External(provider) => Some(*provider),
            Self::Body(_) => None,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Clause<F: Phase = Callable> {
    pub(crate) patterns: Vec<Pattern>,
    pub(crate) parameters_span: Span,
    pub(crate) effects: Vec<crate::hir::EffectParameter>,
    pub(crate) guard: Option<Expr<F>>,
    pub(crate) body: Body<F>,
}

impl<F: Phase> Clause<F> {
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr<F>> {
        self.guard.iter().chain(self.body.exprs())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Pattern {
    Wild,
    Bind(h::LocalId),
    Constructor(Symbol, Vec<Self>),
    Number {
        magnitude: BigUint,
        sign: Sign,
    },
    /// Ranges survive only as tests in clause guards.
    Range,
    List(Vec<Self>, Option<Box<Self>>),
    Record(Vec<(Symbol, Self)>),
    Product(Vec<Self>),
    /// String patterns survive only as tests in clause guards.
    String,
    /// Clause lowering replaces list ends with [`Split`].
    Ending,
    Split(Box<Split>),
    As(h::LocalId, Box<Self>),
}

impl Pattern {
    pub(crate) fn for_each_bound(&self, visit: &mut impl FnMut(h::LocalId)) {
        match self {
            Self::Bind(local) => visit(*local),
            Self::As(local, inner) => {
                visit(*local);
                inner.for_each_bound(visit);
            }
            Self::Constructor(_, parts) | Self::Product(parts) => {
                for part in parts {
                    part.for_each_bound(visit);
                }
            }
            Self::List(elements, rest) => {
                let parts = elements.iter().chain(rest.as_deref());
                for part in parts {
                    part.for_each_bound(visit);
                }
            }
            Self::Record(fields) => {
                for (_, part) in fields {
                    part.for_each_bound(visit);
                }
            }
            Self::Split(split) => {
                let parts = std::iter::once(&split.front).chain(&split.last);
                for part in parts {
                    part.for_each_bound(visit);
                }
            }
            Self::Wild | Self::Number { .. } | Self::Range | Self::String | Self::Ending => {}
        }
    }
}

/// A split uses the concrete list type's `size`, `keep` and `drop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Split {
    pub(crate) front: Pattern,
    pub(crate) last: Vec<Pattern>,
    pub(crate) len: FunctionKey,
    pub(crate) take: FunctionKey,
    pub(crate) drop: FunctionKey,
}

#[derive(Clone, Debug)]
pub(crate) struct Body<F: Phase = Callable> {
    pub(crate) bindings: Vec<Binding<F>>,
    pub(crate) result: Expr<F>,
}

impl<F: Phase> Body<F> {
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr<F>> {
        let values = self.bindings.iter().map(|binding| &binding.value);
        values.chain([&self.result])
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Binding<F: Phase = Callable> {
    pub(crate) pattern: Pattern,
    pub(crate) value: Expr<F>,
}

#[derive(Clone, Debug)]
pub(crate) struct Expr<F: Phase = Callable> {
    pub(crate) module: ModuleId,
    pub(crate) span: Span,
    pub(crate) ty: Type,
    pub(crate) kind: ExprKind<F>,
}

impl<F: Phase> Expr<F> {
    pub(crate) const fn new(site: ModuleSite, ty: Type, kind: ExprKind<F>) -> Self {
        Self {
            module: site.module,
            span: site.span,
            ty,
            kind,
        }
    }

    pub(crate) const fn local(site: ModuleSite, ty: Type, local: h::LocalId) -> Self {
        Self::new(site, ty, ExprKind::Local(local))
    }

    pub(crate) const fn site(&self) -> ModuleSite {
        ModuleSite {
            module: self.module,
            span: self.span,
        }
    }

    /// Visits children in evaluation order.
    pub(crate) fn for_each_child<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
        let visited: Result<(), std::convert::Infallible> = self.try_for_each_child(|child| {
            visit(child);
            Ok(())
        });
        let Ok(()) = visited;
    }

    /// Stops at the first visitor error.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what is inside it"
    )]
    pub(crate) fn try_for_each_child<'a, E>(
        &'a self,
        mut visit: impl FnMut(&'a Self) -> Result<(), E>,
    ) -> Result<(), E> {
        match &self.kind {
            ExprKind::Local(_)
            | ExprKind::Function(..)
            | ExprKind::ConstructorFunction(..)
            | ExprKind::Natural(_)
            | ExprKind::Bytes(_) => Ok(()),
            ExprKind::Construct(_, list)
            | ExprKind::Tuple(list)
            | ExprKind::DirectCall(_, list) => list.iter().try_for_each(visit),
            ExprKind::List(elements, rest) => {
                elements.iter().chain(rest.as_deref()).try_for_each(visit)
            }
            ExprKind::Record(fields) => fields.iter().try_for_each(|(_, value)| visit(value)),
            ExprKind::Update(base, fields) => {
                visit(base)?;
                fields.iter().try_for_each(|(_, value)| visit(value))
            }
            ExprKind::Project(inner, _)
            | ExprKind::Widen(inner)
            | ExprKind::Try(inner)
            | ExprKind::Return(inner) => visit(inner),
            ExprKind::Lambda(_, rows, body, _) => {
                rows.iter()
                    .filter_map(|row| row.guard.as_ref())
                    .try_for_each(&mut visit)?;
                visit(body)
            }
            ExprKind::Invoke(head, arguments, _) => {
                visit(head)?;
                arguments.iter().try_for_each(visit)
            }
            ExprKind::Connective(_, left, right) => {
                visit(left)?;
                visit(right)
            }
            ExprKind::If(condition, yes, no) => {
                visit(condition)?;
                visit(yes)?;
                visit(no)
            }
            ExprKind::Is(value, rows) => {
                visit(value)?;
                rows.iter()
                    .filter_map(|row| row.guard.as_ref())
                    .try_for_each(visit)
            }
            ExprKind::Match(value, arms) => {
                visit(value)?;
                arms.iter().try_for_each(|arm| {
                    let guards = arm.rows.iter().filter_map(|row| row.guard.as_ref());
                    guards.chain([&arm.body]).try_for_each(&mut visit)
                })
            }
            ExprKind::Block(body) => body.exprs().try_for_each(visit),
        }
    }

    /// Includes the bodies of lambdas.
    pub(crate) fn for_each_within<'a>(&'a self, visit: &mut impl FnMut(&'a Self)) {
        visit(self);
        self.for_each_child(|child| child.for_each_within(visit));
    }

    /// Bindings belonging to child expressions are excluded.
    pub(crate) fn for_each_bound(&self, mut visit: impl FnMut(h::LocalId)) {
        let visit = &mut visit;
        match &self.kind {
            ExprKind::Lambda(_, rows, ..) => {
                for pattern in rows.iter().flat_map(|row| &row.patterns) {
                    pattern.for_each_bound(visit);
                }
            }
            ExprKind::Is(_, rows) => rows
                .iter()
                .for_each(|row| row.pattern.for_each_bound(visit)),
            ExprKind::Match(_, arms) => {
                let rows = arms.iter().flat_map(|arm| &arm.rows);
                for row in rows {
                    row.pattern.for_each_bound(visit);
                }
            }
            ExprKind::Block(body) => {
                for binding in &body.bindings {
                    binding.pattern.for_each_bound(visit);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum ExprKind<F: Phase = Callable> {
    Local(h::LocalId),
    Function(FunctionKey, F),
    ConstructorFunction(Symbol, F),
    Construct(Symbol, Vec<Expr<F>>),
    /// See [`crate::typed::ExprKind::List`].
    List(Vec<Expr<F>>, Option<Box<Expr<F>>>),
    Natural(BigUint),
    Bytes(Vec<u8>),
    Record(Vec<(Symbol, Expr<F>)>),
    Update(Box<Expr<F>>, Vec<(Symbol, Expr<F>)>),
    Tuple(Vec<Expr<F>>),
    Project(Box<Expr<F>>, Symbol),
    DirectCall(FunctionKey, Vec<Expr<F>>),
    Invoke(Box<Expr<F>>, Vec<Expr<F>>, F),
    /// The right operand is evaluated only if needed. Direct calls of
    /// `Bool.and` and `Bool.or` evaluate both arguments.
    Connective(Connective, Box<Expr<F>>, Box<Expr<F>>),
    /// The source occurrence remains distinct from other lambdas at the same
    /// diagnostic span.
    Lambda(h::SiteId, Vec<ParameterRow<F>>, Box<Expr<F>>, F),
    /// The value is preserved when its tag row gains additional tags.
    Widen(Box<Expr<F>>),
    Try(Box<Expr<F>>),
    /// Pattern compilation preserves an early return as the enclosing
    /// function's result.
    Return(Box<Expr<F>>),
    If(Box<Expr<F>>, Box<Expr<F>>, Box<Expr<F>>),
    Is(Box<Expr<F>>, Vec<GuardedPattern<F>>),
    Match(Box<Expr<F>>, Vec<Arm<F>>),
    Block(Box<Body<F>>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Connective {
    And,
    Or,
}

#[derive(Clone, Debug)]
pub(crate) struct GuardedPattern<F: Phase = Callable> {
    pub(crate) pattern: Pattern,
    pub(crate) guard: Option<Expr<F>>,
}

/// The parameters of a clause or a lambda, for one choice of their
/// alternatives.
#[derive(Clone, Debug)]
pub(crate) struct ParameterRow<F: Phase = Callable> {
    pub(crate) patterns: Vec<Pattern>,
    pub(crate) guard: Option<Expr<F>>,
}

/// Each alternative's literal tests run before the arm's guard.
#[derive(Clone, Debug)]
pub(crate) struct Arm<F: Phase = Callable> {
    pub(crate) rows: Vec<GuardedPattern<F>>,
    pub(crate) body: Expr<F>,
}

#[cfg(test)]
pub(crate) fn monomorphize_from_entry(
    program: &t::Program,
    cx: &Context,
    entry: &t::Function,
) -> Result<Program, PassError> {
    let specializer = Specializer::new(program, cx);
    let entry = specializer.entry_key(entry)?;
    specializer.specialize(Some(entry), Vec::new())
}

/// Compile-time numeral evaluation shares the compilation's narrowing state.
pub(crate) fn monomorphize_definition<'a>(
    program: &'a t::Program,
    cx: &'a Context,
    key: FunctionKey,
    narrowings: Rc<Narrowings<'a>>,
) -> Result<Program, PassError> {
    Specializer::within(program, cx, narrowings).specialize(Some(key), Vec::new())
}

/// Specialize independently callable package definitions even if the entry
/// never calls them.
pub(crate) fn monomorphize_package(
    program: &t::Program,
    cx: &Context,
    entry: Option<Symbol>,
) -> Result<Program, PassError> {
    let mut specializer = Specializer::new(program, cx);
    specializer.check_numerals(&program.narrowed)?;
    specializer.check_arithmetic()?;
    let entry = entry
        .map(|entry| specializer.entry_key(specializer.definitions[&entry]))
        .transpose()?;
    let roots = package_roots(program, cx)?;
    specializer.specialize(entry, roots)
}

impl Specializer<'_> {
    fn check_numerals(&mut self, literals: &[t::Written]) -> Result<(), PassError> {
        // Check numerals in definitions that specialization may never reach.
        for written in literals {
            if self.package.contains(&written.module) {
                let ty = Type::named(written.ty, Vec::new());
                self.literal(written.module, written.span, &written.numeral, ty)?;
            }
        }
        Ok(())
    }

    /// Check arithmetic in definitions that specialization may never reach. A
    /// generic one is checked at each type it is used at.
    fn check_arithmetic(&mut self) -> Result<(), PassError> {
        let mut written: Vec<_> = (self.arithmetic.iter())
            .filter(|(_, arithmetic)| self.package.contains(&arithmetic.at.module))
            .filter_map(|(site, arithmetic)| Some((arithmetic.at, *site, arithmetic.ty?)))
            .collect();
        written.sort_unstable_by_key(|(at, site, _)| (at.module, at.span.start, *site));
        for (at, site, ty) in written {
            let ty = self.site_type(&ty, &HashMap::default()).or_defect_at(at)?;
            self.exact(site, ty)?;
        }
        Ok(())
    }
}

fn package_roots(program: &t::Program, cx: &Context) -> Result<Vec<FunctionKey>, PassError> {
    let mut roots = Vec::new();
    for function in &program.functions {
        if !cx.package.contains(&function.module)
            || matches!(function.definition, t::Definition::External(_))
        {
            continue;
        }
        let scheme = &function.scheme;
        // A generic bound is checked when a caller supplies its implementation.
        if !scheme.bounds.is_empty() && !scheme.variables.is_empty() {
            continue;
        }
        let signature = root_signature(function, cx)?;
        if signature.parameters.iter().copied().any(has_function) {
            continue;
        }
        roots.push(FunctionKey {
            name: function.name,
            signature,
            instance: Instance::Written,
        });
    }
    Ok(roots)
}

fn root_signature(function: &t::Function, cx: &Context) -> Result<Signature, PassError> {
    let scheme = &function.scheme;
    // An unconstrained generic forwards its values, so one specialization
    // at the empty type suffices. An unconstrained row tail closes to its
    // empty row. A value is not generic, so a variable that no use of it
    // decides is `Nat`, as in `Specializer::site_type`.
    let mut ordinary = Vec::new();
    ordinary_variables(&scheme.ty, &mut ordinary);
    let placeholder = ordinary
        .into_iter()
        .map(|variable| {
            let ty = if scheme.variables.contains(&variable) {
                Type::empty()
            } else {
                Type::named(cx.prelude.nat, Vec::new())
            };
            (variable, ty)
        })
        .collect();
    substitute_type(&scheme.ty, &placeholder, &cx.symbols)
        .and_then(Type::into_signature)
        .or_defect_at(function.site())
}

fn has_function(ty: Type) -> bool {
    match ty.kind() {
        TypeKind::Function(_) => true,
        TypeKind::Named(_, arguments) => arguments.iter().copied().any(has_function),
        TypeKind::Record(fields) => fields.iter().any(|(_, field)| has_function(*field)),
        TypeKind::Tuple(members) => members.iter().copied().any(has_function),
        TypeKind::Variants(tags) => tags
            .iter()
            .flat_map(|(_, fields)| fields)
            .copied()
            .any(has_function),
    }
}

struct PatternTests<'a> {
    next: &'a mut u32,
    tests: Vec<Expr>,
}

impl PatternTests<'_> {
    const fn fresh(&mut self) -> h::LocalId {
        let local = h::LocalId(*self.next);
        *self.next = self.next.checked_add(1).expect("fewer than 2^32 locals");
        local
    }
}

struct Conversion<'a> {
    from_nat: Symbol,
    written: &'a BigUint,
    notation: Notation,
}

struct Specializer<'a> {
    symbols: &'a Symbols,
    package: &'a [ModuleId],
    prelude: &'a PreludeIds,
    members: &'a HashMap<(Symbol, Symbol), Symbol>,
    definitions: HashMap<Symbol, &'a t::Function>,
    data: HashMap<Symbol, Data>,
    work: worklist::Worklist,
    structural: HashMap<FunctionKey, ModuleSite>,
    /// Generated literal tests use locals numbered separately from clause
    /// locals.
    test_locals: u32,
    narrowings: Rc<Narrowings<'a>>,
    /// The result of the function or lambda being specialized, which an
    /// early `Error` from `?` is given at.
    answer: Option<Type>,
    arithmetic: &'a HashMap<h::SiteId, t::Arithmetic>,
    deciding_uses: &'a HashMap<Symbol, ModuleSite>,
    plain_values: &'a HashMap<Symbol, t::Plain>,
    /// What arithmetic between plain numbers comes to at a type, if known.
    exact: HashMap<(h::SiteId, Type), Option<BigInt>>,
}

mod choices;
mod exact;
mod expressions;
mod members;
mod numeral_types;
mod numerals;
mod widen;
mod worklist;

fn convert_pattern(pattern: &t::Pattern) -> Pattern {
    let convert = convert_pattern;
    match pattern {
        t::Pattern::Wild => Pattern::Wild,
        t::Pattern::Or(_) => unreachable!("a clause is specialized a row at a time"),
        t::Pattern::String(_) => Pattern::String,
        t::Pattern::Bind(local) => Pattern::Bind(*local),
        t::Pattern::As(local, pattern) => Pattern::As(*local, Box::new(convert(pattern))),
        t::Pattern::Constructor(constructor, fields) | t::Pattern::Tag(constructor, fields) => {
            Pattern::Constructor(*constructor, fields.iter().map(convert).collect())
        }
        t::Pattern::Number {
            magnitude, sign, ..
        } => Pattern::Number {
            magnitude: magnitude.clone(),
            sign: *sign,
        },
        t::Pattern::Range(..) => Pattern::Range,
        t::Pattern::Ending(..) => Pattern::Ending,
        // `[*rest]` matches the whole list.
        t::Pattern::List(elements, Some(rest)) if elements.is_empty() => convert(rest),
        t::Pattern::List(elements, rest) => Pattern::List(
            elements.iter().map(convert).collect(),
            rest.as_deref().map(convert).map(Box::new),
        ),
        // An omitted field matches any value.
        t::Pattern::Record(fields, _) => Pattern::Record(
            fields
                .iter()
                .map(|(name, pattern)| (*name, convert(pattern)))
                .collect(),
        ),
        t::Pattern::Tuple(members) => Pattern::Product(members.iter().map(convert).collect()),
    }
}

fn ordinary_variables(ty: &Ty, output: &mut Vec<TypeVariable>) {
    if !ty.has_variables() {
        return;
    }
    let tail = |tail: Option<Ty>| tail.filter(|tail| tail.as_variable().is_none());
    let parts: Vec<Ty> = match ty.view() {
        View::Var(_) | View::Rigid(_) => {
            output.extend(ty.as_variable());
            return;
        }
        View::Named(_, parts) | View::Tuple(parts) => parts.to_vec(),
        View::Function(parameters, result) => parameters.iter().copied().chain([result]).collect(),
        View::Variants(tags, rest) => tags
            .iter()
            .flat_map(|(_, fields)| fields.iter().copied())
            .chain(tail(rest))
            .collect(),
        View::Record(fields, rest) => fields
            .iter()
            .map(|(_, field)| *field)
            .chain(tail(rest))
            .collect(),
    };
    for part in &parts {
        ordinary_variables(part, output);
    }
}

fn concrete_scheme(scheme: &InferredScheme, symbols: &Symbols) -> Result<Type, Defect> {
    if !scheme.variables.is_empty() {
        return Err(defect("an entry has a polymorphic type"));
    }
    substitute_type(&scheme.ty, &HashMap::default(), symbols)
}

thread_local! {
    /// Cache types with no variables because no substitution can change them.
    static CONCRETE: std::cell::RefCell<HashMap<Ty, Type>> = std::cell::RefCell::default();
}

fn substitute_type(
    ty: &Ty,
    substitution: &HashMap<TypeVariable, Type>,
    symbols: &Symbols,
) -> Result<Type, Defect> {
    if ty.has_variables() {
        return substituted(*ty, substitution, symbols);
    }
    if let Some(found) = CONCRETE.with(|cache| cache.borrow().get(ty).copied()) {
        return Ok(found);
    }
    let concrete = substituted(*ty, substitution, symbols)?;
    CONCRETE.with(|cache| cache.borrow_mut().insert(*ty, concrete));
    Ok(concrete)
}

fn substituted(
    ty: Ty,
    substitution: &HashMap<TypeVariable, Type>,
    symbols: &Symbols,
) -> Result<Type, Defect> {
    let all = |types: &[Ty]| -> Result<Vec<Type>, Defect> {
        types
            .iter()
            .map(|ty| substitute_type(ty, substitution, symbols))
            .collect()
    };
    match ty.view() {
        View::Var(_) | View::Rigid(_) => ty
            .as_variable()
            .and_then(|variable| substitution.get(&variable).copied())
            .ok_or_else(|| defect("specialization left an unresolved type variable")),
        View::Named(name, arguments) => Ok(Type::named(name, all(arguments)?)),
        View::Function(parameters, result) => Ok(Type::function(Signature {
            parameters: all(parameters)?,
            result: substitute_type(&result, substitution, symbols)?,
        })),
        // An unconstrained tail has no tags because the program cannot
        // construct a tag it never writes.
        View::Variants(tags, tail) => {
            let mut row = tags
                .iter()
                .map(|(label, fields)| Ok((*label, all(fields)?)))
                .collect::<Result<Vec<_>, Defect>>()?;
            let rest = match tail {
                None => Type::empty(),
                Some(tail) => match tail.as_variable() {
                    Some(variable) => substitution
                        .get(&variable)
                        .copied()
                        .unwrap_or_else(Type::empty),
                    None => substitute_type(&tail, substitution, symbols)?,
                },
            };
            let TypeKind::Variants(more) = rest.kind() else {
                return Err(defect("the rest of a tag row is not a row"));
            };
            row.extend(more.iter().cloned());
            Ok(Type::row(row, symbols))
        }
        View::Record(fields, tail) => {
            let mut record = fields
                .iter()
                .map(|(name, ty)| Ok((*name, substitute_type(ty, substitution, symbols)?)))
                .collect::<Result<Vec<_>, Defect>>()?;
            let empty = || Type::new(TypeKind::Record(Vec::new()));
            let rest = match tail {
                None => empty(),
                Some(tail) => match tail.as_variable() {
                    Some(variable) => substitution.get(&variable).copied().unwrap_or_else(empty),
                    None => substitute_type(&tail, substitution, symbols)?,
                },
            };
            let TypeKind::Record(more) = rest.kind() else {
                return Err(defect("the rest of a record is not a record"));
            };
            record.extend(more);
            Ok(Type::record(record, symbols))
        }
        View::Tuple(members) => Ok(Type::tuple(all(members)?)),
    }
}

fn match_signature(
    template: &Ty,
    concrete: &Signature,
    substitution: &mut HashMap<TypeVariable, Type>,
) -> Result<(), Defect> {
    let View::Function(parameters, result) = template.view() else {
        return Err(defect("a checked function has a non-function type"));
    };
    match_parameters(parameters, &result, concrete, substitution)
}

fn match_parameters(
    parameters: &[Ty],
    result: &Ty,
    concrete: &Signature,
    substitution: &mut HashMap<TypeVariable, Type>,
) -> Result<(), Defect> {
    if parameters.len() != concrete.parameters.len() {
        return Err(defect("a concrete use does not match its inferred scheme"));
    }
    for (parameter, concrete) in parameters.iter().zip(&concrete.parameters) {
        match_type(parameter, *concrete, substitution)?;
    }
    match_type(result, concrete.result, substitution)
}

fn match_type(
    template: &Ty,
    concrete: Type,
    substitution: &mut HashMap<TypeVariable, Type>,
) -> Result<(), Defect> {
    match (template.view(), concrete.kind()) {
        (View::Var(_) | View::Rigid(_), _) => {
            let variable = template.as_variable().expect("a variable");
            if let Some(previous) = substitution.get(&variable) {
                if *previous != concrete {
                    return Err(defect(
                        "one type variable received incompatible specializations",
                    ));
                }
            } else {
                substitution.insert(variable, concrete);
            }
            Ok(())
        }
        (View::Named(a, aa), TypeKind::Named(b, ba)) if a == *b && aa.len() == ba.len() => {
            for (a, b) in aa.iter().zip(ba) {
                match_type(a, *b, substitution)?;
            }
            Ok(())
        }
        (View::Function(..), TypeKind::Function(signature)) => {
            match_signature(template, signature, substitution)
        }
        (View::Variants(tags, tail), TypeKind::Variants(concrete)) => {
            for (label, fields) in tags {
                let Some((_, concrete_fields)) = concrete.iter().find(|(found, _)| found == label)
                else {
                    return Err(defect("a concrete tag row lacks a tag its use has"));
                };
                if fields.len() != concrete_fields.len() {
                    return Err(defect("a tag's fields differ between a use and its row"));
                }
                for (field, concrete_fields) in fields.iter().zip(concrete_fields) {
                    match_type(field, *concrete_fields, substitution)?;
                }
            }
            let rest: Vec<_> = concrete
                .iter()
                .filter(|(label, _)| !tags.iter().any(|(found, _)| found == label))
                .cloned()
                .collect();
            match tail {
                Some(tail) => match_type(&tail, Type::new(TypeKind::Variants(rest)), substitution),
                None if rest.is_empty() => Ok(()),
                None => Err(defect("a closed tag row received more tags")),
            }
        }
        (View::Record(fields, tail), TypeKind::Record(concrete)) => {
            for (name, field) in fields {
                let Some((_, concrete_field)) = concrete.iter().find(|(found, _)| found == name)
                else {
                    return Err(defect("a concrete record lacks a field its use has"));
                };
                match_type(field, *concrete_field, substitution)?;
            }
            let rest: Vec<_> = concrete
                .iter()
                .filter(|(name, _)| !fields.iter().any(|(found, _)| found == name))
                .copied()
                .collect();
            match tail {
                Some(tail) => match_type(&tail, Type::new(TypeKind::Record(rest)), substitution),
                None if rest.is_empty() => Ok(()),
                None => Err(defect("a closed record received more fields")),
            }
        }
        (View::Tuple(a), TypeKind::Tuple(b)) if a.len() == b.len() => {
            for (a, b) in a.iter().zip(b) {
                match_type(a, *b, substitution)?;
            }
            Ok(())
        }
        _ => Err(defect("a concrete use does not match its inferred scheme")),
    }
}

fn scheme_result(
    scheme: &InferredScheme,
    result: Type,
    symbols: &Symbols,
) -> Result<Signature, Defect> {
    let View::Function(_, template_result) = scheme.ty.view() else {
        return Err(defect("a literal helper is not a function"));
    };
    let mut substitution = HashMap::default();
    match_type(&template_result, result, &mut substitution)?;
    substitute_type(&scheme.ty, &substitution, symbols)?.into_signature()
}

fn surface_type(
    ty: &h::Type,
    variables: &HashMap<Symbol, Type>,
    symbols: &Symbols,
) -> Result<Type, Defect> {
    match ty {
        h::Type::Named(name, arguments) => Ok(Type::named(
            *name,
            arguments
                .iter()
                .map(|argument| surface_type(argument, variables, symbols))
                .collect::<Result<_, _>>()?,
        )),
        h::Type::Variable(variable) => variables
            .get(variable)
            .copied()
            .ok_or_else(|| defect("a data field contains an unbound type variable")),
        h::Type::Hole => Err(defect("a data field contains `_`")),
        h::Type::Function(parameters, _, result) => Ok(Type::function(Signature {
            parameters: parameters
                .iter()
                .map(|parameter| surface_type(parameter, variables, symbols))
                .collect::<Result<_, _>>()?,
            result: surface_type(result, variables, symbols)?,
        })),
        h::Type::Variants(constructors, _) => Ok(Type::row(
            constructors
                .iter()
                .map(|constructor| {
                    let fields = constructor
                        .fields
                        .iter()
                        .map(|field| surface_type(field, variables, symbols))
                        .collect::<Result<_, _>>()?;
                    Ok((constructor.name, fields))
                })
                .collect::<Result<_, Defect>>()?,
            symbols,
        )),
        h::Type::Record(fields, _) => Ok(Type::record(
            fields
                .iter()
                .map(|(name, ty)| Ok((*name, surface_type(ty, variables, symbols)?)))
                .collect::<Result<_, Defect>>()?,
            symbols,
        )),
        h::Type::Tuple(members) => Ok(Type::tuple(
            members
                .iter()
                .map(|member| surface_type(member, variables, symbols))
                .collect::<Result<_, _>>()?,
        )),
    }
}

/// Homeomorphic embedding detects recursive type growth because every infinite
/// type sequence contains an embedding pair.
fn embeds_signature(small: &Signature, large: &Signature) -> bool {
    Embedding::default().signature(small, large)
}

/// Memoization limits comparisons to the product of the two type sizes. No
/// type embeds in a smaller one.
#[derive(Default)]
struct Embedding {
    known: HashMap<(Type, Type), bool>,
}

impl Embedding {
    fn signature(&mut self, small: &Signature, large: &Signature) -> bool {
        self.all(&small.parameters, &large.parameters) && self.embeds(small.result, large.result)
    }

    fn all(&mut self, small: &[Type], large: &[Type]) -> bool {
        small.len() == large.len() && small.iter().zip(large).all(|(a, b)| self.embeds(*a, *b))
    }

    fn embeds(&mut self, small: Type, large: Type) -> bool {
        if small.size() > large.size() {
            return false;
        }
        let pair = (small, large);
        if let Some(&found) = self.known.get(&pair) {
            return found;
        }
        let found = self.couples(small, large)
            || large
                .kind()
                .parts()
                .into_iter()
                .any(|part| self.embeds(small, part));
        self.known.insert(pair, found);
        found
    }

    fn couples(&mut self, small: Type, large: Type) -> bool {
        match (small.kind(), large.kind()) {
            (TypeKind::Named(a, xs), TypeKind::Named(b, ys)) => a == b && self.all(xs, ys),
            (TypeKind::Function(a), TypeKind::Function(b)) => self.signature(a, b),
            (TypeKind::Variants(xs), TypeKind::Variants(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((a, xs), (b, ys))| a == b && self.all(xs, ys))
            }
            (TypeKind::Record(xs), TypeKind::Record(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((a, x), (b, y))| a == b && self.embeds(*x, *y))
            }
            (TypeKind::Tuple(xs), TypeKind::Tuple(ys)) => self.all(xs, ys),
            _ => false,
        }
    }
}
