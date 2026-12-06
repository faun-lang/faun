//! Specialize checked polymorphic HIR into concrete, still-functional terms.
//!
//! Barb has no type variables. This pass follows direct calls from one concrete
//! entry signature and clones each reachable global at every concrete function
//! type used by the program. Function values remain explicit until
//! [`crate::callbacks`] makes each into the definition it is handed to.
//! Every function key carries a signature, not an arbitrary type; an external
//! names its provider instead of carrying an empty body.
//!
//! What cannot be made finitely is refused: a call asking for the
//! definition it is reached through again, at types the earlier ones are
//! found within, as `nest(x, n) -> nest([x], n - 1)` does. Nothing in a
//! body but its bounds depends on a type, so the call grows them again
//! each round.

#![allow(clippy::too_many_lines)]

use crate::diagnostic::ModuleSite;
use crate::literal::{IntegerLiteral, Notation, Sign};
use rustc_hash::FxHashMap as HashMap;
use std::collections::VecDeque;
use std::rc::Rc;

use num_bigint::BigUint;

use crate::blessed::NumeralType;
use crate::blessed::{LiteralExpr, PreludeIds};
use crate::check::{InferredBound, InferredScheme, Ty, TypeVariable, View};
use crate::context::Context;
use crate::diagnostic::{Advised, Diagnostic, PassError};
use crate::hir as h;
use crate::narrow::{Narrowed, Narrowings};
use crate::typed as t;
use crate::{ModuleId, Symbol, Symbols};

mod structural;
mod types;

pub(crate) use types::{Type, TypeKind};

impl Type {
    /// The empty row, which nothing inhabits.
    pub(crate) fn empty() -> Self {
        Self::new(TypeKind::Variants(Vec::new()))
    }

    /// The row holding `tags`, in the order every row keeps them.
    pub(crate) fn row(mut tags: Vec<(Symbol, Vec<Self>)>, symbols: &Symbols) -> Self {
        symbols.sort_named(&mut tags);
        Self::new(TypeKind::Variants(tags))
    }

    /// The record holding `fields`, in the order every record keeps them.
    pub(crate) fn record(mut fields: Vec<(Symbol, Self)>, symbols: &Symbols) -> Self {
        symbols.sort_named(&mut fields);
        Self::new(TypeKind::Record(fields))
    }

    /// Take the signature at a checked function boundary.
    fn into_signature(self) -> Result<Signature, PassError> {
        match self.kind() {
            TypeKind::Function(signature) => Ok(signature.clone()),
            _ => Err(error("a checked function has a non-function type")),
        }
    }

    /// Instantiate each constructor's fields, or return a tag row's tags.
    pub(crate) fn constructors(
        self,
        data: &HashMap<Symbol, crate::declarations::Data>,
        symbols: &Symbols,
    ) -> Result<Vec<(Symbol, Vec<Self>)>, PassError> {
        if let TypeKind::Variants(tags) = self.kind() {
            return Ok(tags.clone());
        }
        let TypeKind::Named(name, arguments) = self.kind() else {
            return Err(error("pattern matching requires a named data type"));
        };
        let data = data
            .get(name)
            .ok_or_else(|| error("named type has no data declaration"))?;
        if data.parameters.len() != arguments.len() {
            return Err(error("type specialization has the wrong argument count"));
        }
        let variables: HashMap<_, _> = data
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect();
        let mut constructors = Vec::new();
        for constructor in &data.constructors {
            constructors.push((
                constructor.name,
                constructor
                    .fields
                    .iter()
                    .map(|field| surface_type(field, &variables, symbols))
                    .collect::<Result<_, PassError>>()?,
            ));
        }
        if let Some(wrapper) = &data.wrapper {
            constructors.push((
                wrapper.constructor,
                vec![surface_type(&wrapper.field, &variables, symbols)?],
            ));
        }
        Ok(constructors)
    }

    /// The types of a record's fields, in their order, or a tuple's members:
    /// the columns a product is taken apart into.
    pub(crate) fn members(self) -> Option<Vec<Self>> {
        match self.kind() {
            TypeKind::Record(fields) => Some(fields.iter().map(|(_, ty)| *ty).collect()),
            TypeKind::Tuple(members) => Some(members.clone()),
            _ => None,
        }
    }
}

/// A concrete function's parameters and result, including callback signatures.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Signature {
    pub(crate) parameters: Vec<Type>,
    pub(crate) result: Type,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FunctionKey {
    pub(crate) name: Symbol,
    pub(crate) signature: Signature,
    /// Which definition made from `name` at this signature this is.
    pub(crate) instance: Instance,
}

/// A definition as written, or one made from it for the callbacks it is
/// handed; see [`crate::callbacks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Instance {
    Written,
    /// The definition for one set of callbacks, numbered.
    Called(u32),
    /// A lambda written in the definition, for one set of the callbacks it
    /// reads, numbered.
    Lambda(u32),
    /// The rest of a body after a branch that may leave, made a function
    /// each branch going on calls; see [`crate::pattern_compile`].
    Join(u32),
}

/// Which values an expression may hold beside data: [`Callable`] where a
/// function may be a value, as specialization leaves it, and
/// [`FirstOrder`] where none may, once [`crate::callbacks`] has made every
/// callback into the definition it is handed to. A function value's forms
/// hold the phase, so after callback lowering none can be built.
pub(crate) trait Phase: Clone + std::fmt::Debug {}

/// Function values may be held: the program as specialization leaves it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Callable;

impl Phase for Callable {}

/// No function value can be held: the program resource checking and
/// pattern compiling read, which is data flowing between definitions.
#[derive(Clone, Copy, Debug)]
pub(crate) enum FirstOrder {}

impl Phase for FirstOrder {}

impl FirstOrder {
    /// What a function value's form, which cannot be built here, answers.
    pub(crate) const fn absurd(self) -> ! {
        match self {}
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Program<F: Phase = Callable> {
    /// Where the program starts, when it is an application.
    pub(crate) entry: Option<FunctionKey>,
    pub(crate) functions: Vec<Function<F>>,
    pub(crate) data: HashMap<Symbol, crate::declarations::Data>,
}

#[derive(Clone, Debug)]
pub(crate) struct Function<F: Phase = Callable> {
    pub(crate) key: FunctionKey,
    pub(crate) definition: Definition<F>,
}

/// Keep a provider declaration separate from a body, even one with no clauses.
#[derive(Clone, Debug)]
pub(crate) enum Definition<F: Phase = Callable> {
    External(Symbol),
    Body(Vec<Clause<F>>),
}

#[derive(Clone, Debug)]
pub(crate) struct Clause<F: Phase = Callable> {
    pub(crate) patterns: Vec<Pattern>,
    /// Its parameters named with `!`, which it calls as effects.
    pub(crate) effects: Vec<crate::hir::EffectParameter>,
    pub(crate) guard: Option<Expr<F>>,
    pub(crate) body: Body<F>,
}

impl<F: Phase> Clause<F> {
    /// Its guard, then its body's expressions.
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr<F>> {
        self.guard.iter().chain(self.body.exprs())
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Pattern {
    Wild,
    Bind(h::LocalId),
    Constructor(Symbol, Vec<Self>),
    Number {
        magnitude: BigUint,
        sign: Sign,
    },
    /// A range, which only a clause's guard can test for; see
    /// [`Specializer::tested`].
    Range,
    List(Vec<Self>, Option<Box<Self>>),
    Record(Vec<(Symbol, Self)>),
    Product(Vec<Self>),
    /// A string, which only a clause's guard can test for; see
    /// [`Specializer::tested`].
    String,
    /// A list's end, which only a clause takes apart, as a [`Split`]; see
    /// [`Specializer::tested`].
    Ending,
    Split(Box<Split>),
    /// `name is pattern`: the whole value bound, and taken apart.
    As(h::LocalId, Box<Self>),
}

impl Pattern {
    /// Visit each local the pattern binds.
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

/// A list's end, `[*front, a, b]`, as a clause takes it apart: the list
/// split before its last `last.len()` elements, through its type's `len`,
/// `take` and `drop` at this element type, each side matched as written.
#[derive(Clone, Debug)]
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
    /// Each line's value, then the answer.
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
    /// Where it was written, which a diagnostic about it points at.
    pub(crate) module: ModuleId,
    pub(crate) span: crate::ast::Span,
    pub(crate) ty: Type,
    pub(crate) kind: ExprKind<F>,
}

impl<F: Phase> Expr<F> {
    /// Visit each expression directly inside this one, in the order it is
    /// worked out. A walk matches the forms it has something to say of and
    /// leaves the rest to this.
    pub(crate) fn for_each_child<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
        let visited: Result<(), std::convert::Infallible> = self.try_for_each_child(|child| {
            visit(child);
            Ok(())
        });
        let Ok(()) = visited;
    }

    /// The same, stopping at the first child `visit` refuses.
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
            ExprKind::Record(fields) => fields.iter().try_for_each(|(_, value)| visit(value)),
            ExprKind::Update(base, fields) => {
                visit(base)?;
                fields.iter().try_for_each(|(_, value)| visit(value))
            }
            ExprKind::Project(inner, _)
            | ExprKind::Lambda(_, _, inner, _)
            | ExprKind::Widen(inner)
            | ExprKind::Try(inner)
            | ExprKind::Return(inner) => visit(inner),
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

    /// Visit this expression, then every one inside it, lambdas' bodies
    /// included.
    pub(crate) fn for_each_within<'a>(&'a self, visit: &mut impl FnMut(&'a Self)) {
        visit(self);
        self.for_each_child(|child| child.for_each_within(visit));
    }

    /// Visit each local this expression binds itself, not those its
    /// children bind.
    pub(crate) fn for_each_bound(&self, mut visit: impl FnMut(h::LocalId)) {
        let visit = &mut visit;
        match &self.kind {
            ExprKind::Lambda(_, patterns, ..) => {
                for pattern in patterns {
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
    Natural(BigUint),
    /// A `List(U8)` known whole.
    Bytes(Vec<u8>),
    Record(Vec<(Symbol, Expr<F>)>),
    /// A record with the fields named replaced.
    Update(Box<Expr<F>>, Vec<(Symbol, Expr<F>)>),
    Tuple(Vec<Expr<F>>),
    Project(Box<Expr<F>>, Symbol),
    DirectCall(FunctionKey, Vec<Expr<F>>),
    Invoke(Box<Expr<F>>, Vec<Expr<F>>, F),
    /// `left & right` or `left | right` on `Bool`: the right worked out
    /// only where the left has not decided. A call of `Bool.and` or
    /// `Bool.or` however else it is spelled is a [`ExprKind::DirectCall`],
    /// both sides worked out first, as for any call.
    Connective(Connective, Box<Expr<F>>, Box<Expr<F>>),
    /// The source occurrence is stable across specialization and identifies
    /// this lambda independently of any other lambda at its diagnostic span.
    Lambda(h::SiteId, Vec<Pattern>, Box<Expr<F>>, F),
    /// The value as this expression's wider type: the same value, its tag
    /// rows holding the tags a caller added.
    Widen(Box<Expr<F>>),
    /// `value?`: an `Ok`'s value, or its `Err` answered at once by the
    /// function or lambda this is in.
    Try(Box<Expr<F>>),
    /// `return value`; see [`crate::hir::ExprKind::Return`]. Pattern
    /// compiling makes the branch it ends one answering the function.
    Return(Box<Expr<F>>),
    /// `if condition then yes else no`; see [`crate::hir::ExprKind::If`].
    /// Pattern compiling binds it on a line of its own, each branch a body.
    If(Box<Expr<F>>, Box<Expr<F>>, Box<Expr<F>>),
    /// `value is pattern`; see [`crate::hir::ExprKind::Is`]: a row for
    /// each choice of the pattern's alternatives, with the tests its
    /// literals ask. Pattern compiling makes each a match, the names it
    /// binds in scope where it holds.
    Is(Box<Expr<F>>, Vec<GuardedPattern<F>>),
    /// `value is ( arms )`; see [`crate::hir::ExprKind::Match`]. Pattern
    /// compiling binds it on a line of its own, one decision for every arm.
    Match(Box<Expr<F>>, Vec<Arm<F>>),
    /// Bindings, then the answer; see [`crate::hir::ExprKind::Block`].
    /// Pattern compiling takes its bindings out ahead of the expression it
    /// stands in.
    Block(Box<Body<F>>),
}

/// Which of `Bool`'s connectives an [`ExprKind::Connective`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Connective {
    /// `&`: `False` where the left is, else the right.
    And,
    /// `|`: `True` where the left is, else the right.
    Or,
}

#[derive(Clone, Debug)]
pub(crate) struct GuardedPattern<F: Phase = Callable> {
    pub(crate) pattern: Pattern,
    pub(crate) guard: Option<Expr<F>>,
}

/// One arm: a row for each choice of its pattern's alternatives, each
/// asking the tests its literals do and then the arm's guard, and the
/// body each answers.
#[derive(Clone, Debug)]
pub(crate) struct Arm<F: Phase = Callable> {
    pub(crate) rows: Vec<GuardedPattern<F>>,
    pub(crate) body: Expr<F>,
}

/// Specialize what one parameterless `entry` reaches, and nothing else.
#[cfg(test)]
pub(crate) fn monomorphize_from_entry(
    program: &t::Program,
    cx: &Context,
    entry: Symbol,
) -> Result<Program, PassError> {
    let specializer = Specializer::new(program, cx);
    let entry = specializer.entry_key(entry, None)?;
    specializer.run(Some(entry), Vec::new())
}

/// Specialize what `key` reaches, and nothing else: one definition, to be
/// asked what it answers where a numeral is compiled, within the
/// compilation `narrowings` holds the answers of.
pub(crate) fn monomorphize_definition<'a>(
    program: &'a t::Program,
    cx: &'a Context,
    key: FunctionKey,
    narrowings: Rc<Narrowings<'a>>,
) -> Result<Program, PassError> {
    Specializer::within(program, cx, narrowings).run(Some(key), Vec::new())
}

/// Specialize a package: what its `main!` reaches, when it has one, then
/// every definition of the package that can stand on its own, so that all
/// the code it writes is checked whether or not anything calls it.
///
/// A definition stands on its own when its parameters hold no function,
/// which only a caller could supply. A generic one is also specialized at
/// the empty type `[]` for each of its variables: without constraints, what
/// it does cannot depend on the type, so that one instance is checked for
/// all of them. Constraints would end that, as a bound's implementation can
/// decide whether a definition stops.
pub(crate) fn monomorphize_package(
    program: &t::Program,
    cx: &Context,
    main: Option<&crate::host::Main>,
) -> Result<Program, Diagnostic> {
    let specialized = || {
        let mut specializer = Specializer::new(program, cx);
        // What the package writes is judged whether or not anything
        // reaches it, a numeral as much as a definition.
        for written in &program.narrowed {
            if cx.package.contains(&written.module) {
                let ty = Type::named(written.ty, Vec::new());
                specializer.literal(written.module, written.span, &written.numeral, ty)?;
            }
        }
        let entry = main
            .map(|main| specializer.entry_key(main.symbol, Some(cx.host().host)))
            .transpose()?;
        specializer.run(entry, package_roots(program, cx)?)
    };
    specialized().map_err(|error| cx.to_diagnostic(error))
}

/// The package's definitions that stand on their own, in the order written,
/// each generic one at the empty type.
fn package_roots(program: &t::Program, cx: &Context) -> Result<Vec<FunctionKey>, PassError> {
    let mut roots = Vec::new();
    for function in &program.functions {
        if !cx.package.contains(&function.module)
            || matches!(function.definition, t::Definition::External(_))
        {
            continue;
        }
        let scheme = &function.scheme;
        // A bounded definition is judged where something meets its bounds.
        if !scheme.bounds.is_empty() && !scheme.variables.is_empty() {
            continue;
        }
        // A generic definition can do nothing with a value of a type variable
        // but hand it on, having no constraint that would say more, so how it
        // behaves is the same at every type: judge it once, at the empty type.
        // A row's rest is left out: it closes to its own empty row.
        let mut ordinary = Vec::new();
        ordinary_variables(&scheme.ty, &mut ordinary);
        let placeholder = scheme
            .variables
            .iter()
            .filter(|variable| ordinary.contains(variable))
            .map(|variable| (*variable, Type::empty()))
            .collect();
        let signature = substitute_type(&scheme.ty, &placeholder, &cx.symbols)?.into_signature()?;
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

/// Whether a value of `ty` may hold a function, as far as its type says.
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

/// What asked for a requested definition: the definition whose body
/// called it, and the call, where it was one.
struct Origin {
    key: FunctionKey,
    caller: Option<usize>,
    /// How many askers it has above it.
    depth: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CallSite {
    name: Symbol,
    location: ModuleSite,
}

struct RowBody {
    guard: Option<Expr>,
    body: Body,
}

struct PatternTests<'a> {
    next: &'a mut u32,
    tests: &'a mut Vec<Expr>,
}

struct BoundSubstitutions<'a> {
    known: &'a mut HashMap<TypeVariable, Type>,
    fixed: &'a mut HashMap<TypeVariable, Type>,
}

struct Conversion<'a> {
    from_nat: Symbol,
    written: &'a BigUint,
    notation: Notation,
}

struct Specializer<'a> {
    /// The spellings a refusal names.
    symbols: &'a Symbols,
    prelude: &'a PreludeIds,
    members: &'a HashMap<(Symbol, Symbol), Symbol>,
    definitions: HashMap<Symbol, &'a t::Function>,
    data: HashMap<Symbol, crate::declarations::Data>,
    constructors: HashMap<Symbol, (Symbol, &'a [h::Type])>,
    requested: HashMap<FunctionKey, usize>,
    /// The `equals` and `cmp` of closed records and tuples, which nothing
    /// declares, each with the first place that asked for it.
    structural: HashMap<FunctionKey, ModuleSite>,
    queue: VecDeque<FunctionKey>,
    functions: Vec<Option<Function>>,
    /// What asked for each requested definition, by its index.
    origins: Vec<Origin>,
    /// The definitions each call made first, by what it calls and where.
    instances_by_call_site: HashMap<CallSite, Vec<usize>>,
    /// The definition being specialized, which asks for what its body calls.
    current: Option<usize>,
    /// The next local a test's literal is held in, numbered apart from
    /// every clause's own.
    test_locals: u32,
    /// What each `from_nat` a numeral asked has answered.
    narrowings: Rc<Narrowings<'a>>,
}

mod expressions;
mod members;
mod numerals;
mod worklist;

/// A checked pattern as specialization reads it, each claimed word as the
/// reading checking gave it.
fn convert_pattern(pattern: &t::Pattern) -> Pattern {
    let convert = convert_pattern;
    match pattern {
        t::Pattern::Dual(..) => unreachable!("typed patterns cannot be ambiguous"),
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
        t::Pattern::List(elements, rest) => Pattern::List(
            elements.iter().map(convert).collect(),
            rest.as_deref().map(convert).map(Box::new),
        ),
        // A field an open pattern leaves out is taken whatever it is.
        t::Pattern::Record(fields, _) => Pattern::Record(
            fields
                .iter()
                .map(|(name, pattern)| (*name, convert(pattern)))
                .collect(),
        ),
        t::Pattern::Tuple(members) => Pattern::Product(members.iter().map(convert).collect()),
    }
}

/// The type variables of `ty` that stand for types, not for a row's rest.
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

fn concrete_scheme(scheme: &InferredScheme, symbols: &Symbols) -> Result<Type, PassError> {
    if !scheme.variables.is_empty() {
        return Err(error("entry has an ambiguous polymorphic type"));
    }
    substitute_type(&scheme.ty, &HashMap::default(), symbols)
}

/// Meet a bound's shape with its implementation's signature, each side's
/// variables its own: where one side is known in full, the other is matched
/// against it; where both are built alike, their parts meet, as they do
/// where the whole does not match, so a bound whose answer's row a `?`
/// widened still learns its argument from the implementation. Answers
/// whether either side learnt anything. A part neither knows yet, or rows
/// neither side knows in full, wait for a later round.
fn meet(
    bound: &Ty,
    implementation: &Ty,
    BoundSubstitutions { known, fixed }: BoundSubstitutions<'_>,
    symbols: &Symbols,
) -> bool {
    /// Match `template` against `concrete` where it fits, learning nothing
    /// where it does not; answers whether it learnt anything.
    fn learn(
        template: &Ty,
        concrete: Type,
        substitution: &mut HashMap<TypeVariable, Type>,
    ) -> bool {
        let mut trial = substitution.clone();
        if match_type(template, concrete, &mut trial).is_ok() && trial.len() > substitution.len() {
            *substitution = trial;
            return true;
        }
        false
    }
    if let Ok(concrete) = substitute_type(implementation, fixed, symbols)
        && learn(bound, concrete, known)
    {
        return true;
    }
    if let Ok(concrete) = substitute_type(bound, known, symbols)
        && learn(implementation, concrete, fixed)
    {
        return true;
    }
    let mut learnt = false;
    let mut each = |bounds: &[Ty], implementations: &[Ty]| {
        for (bound, implementation) in bounds.iter().zip(implementations) {
            learnt |= meet(
                bound,
                implementation,
                BoundSubstitutions { known, fixed },
                symbols,
            );
        }
    };
    match (bound.view(), implementation.view()) {
        (View::Named(a, bounds), View::Named(b, implementations))
            if a == b && bounds.len() == implementations.len() =>
        {
            each(bounds, implementations);
        }
        (View::Tuple(bounds), View::Tuple(implementations))
            if bounds.len() == implementations.len() =>
        {
            each(bounds, implementations);
        }
        (
            View::Function(bounds, bound_result),
            View::Function(implementations, implementation_result),
        ) if bounds.len() == implementations.len() => {
            each(bounds, implementations);
            learnt |= meet(
                &bound_result,
                &implementation_result,
                BoundSubstitutions { known, fixed },
                symbols,
            );
        }
        _ => {}
    }
    learnt
}

thread_local! {
    /// The concrete type each type holding no variable stands for in the
    /// compilation being specialized, which no substitution changes: worked
    /// out once, however many expressions are of it.
    static CONCRETE: std::cell::RefCell<HashMap<Ty, Type>> = std::cell::RefCell::default();
}

fn substitute_type(
    ty: &Ty,
    substitution: &HashMap<TypeVariable, Type>,
    symbols: &Symbols,
) -> Result<Type, PassError> {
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
) -> Result<Type, PassError> {
    let all = |types: &[Ty]| -> Result<Vec<Type>, PassError> {
        types
            .iter()
            .map(|ty| substitute_type(ty, substitution, symbols))
            .collect()
    };
    match ty.view() {
        View::Var(_) | View::Rigid(_) => ty
            .as_variable()
            .and_then(|variable| substitution.get(&variable).copied())
            .ok_or_else(|| error("specialization left an unresolved type variable")),
        View::Named(name, arguments) => Ok(Type::named(name, all(arguments)?)),
        View::Function(parameters, result) => Ok(Type::function(Signature {
            parameters: all(parameters)?,
            result: substitute_type(&result, substitution, symbols)?,
        })),
        // A rest nothing pinned holds no tags: no value the program builds
        // carries one it did not write.
        View::Variants(tags, tail) => {
            let mut row = tags
                .iter()
                .map(|(label, fields)| Ok((*label, all(fields)?)))
                .collect::<Result<Vec<_>, PassError>>()?;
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
                return Err(error("the rest of a tag row is not a row"));
            };
            row.extend(more.iter().cloned());
            Ok(Type::row(row, symbols))
        }
        // A record's rest nothing pinned holds no fields.
        View::Record(fields, tail) => {
            let mut record = fields
                .iter()
                .map(|(name, ty)| Ok((*name, substitute_type(ty, substitution, symbols)?)))
                .collect::<Result<Vec<_>, PassError>>()?;
            let empty = || Type::new(TypeKind::Record(Vec::new()));
            let rest = match tail {
                None => empty(),
                Some(tail) => match tail.as_variable() {
                    Some(variable) => substitution.get(&variable).copied().unwrap_or_else(empty),
                    None => substitute_type(&tail, substitution, symbols)?,
                },
            };
            let TypeKind::Record(more) = rest.kind() else {
                return Err(error("the rest of a record is not a record"));
            };
            record.extend(more);
            Ok(Type::record(record, symbols))
        }
        View::Tuple(members) => Ok(Type::tuple(all(members)?)),
    }
}

/// Match a checked signature without wrapping and cloning its concrete type.
fn match_signature(
    template: &Ty,
    concrete: &Signature,
    substitution: &mut HashMap<TypeVariable, Type>,
) -> Result<(), PassError> {
    let View::Function(parameters, result) = template.view() else {
        return Err(error("a checked function has a non-function type"));
    };
    match_parameters(parameters, &result, concrete, substitution)
}

fn match_parameters(
    parameters: &[Ty],
    result: &Ty,
    concrete: &Signature,
    substitution: &mut HashMap<TypeVariable, Type>,
) -> Result<(), PassError> {
    if parameters.len() != concrete.parameters.len() {
        return Err(error("a concrete use does not match its inferred scheme"));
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
) -> Result<(), PassError> {
    match (template.view(), concrete.kind()) {
        (View::Var(_) | View::Rigid(_), _) => {
            let variable = template.as_variable().expect("a variable");
            if let Some(previous) = substitution.get(&variable) {
                if *previous != concrete {
                    return Err(error(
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
                    return Err(error("this concrete tag row is missing a tag used here"));
                };
                if fields.len() != concrete_fields.len() {
                    return Err(error("a tag's fields differ between a use and its row"));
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
                None => Err(error("a closed tag row received more tags")),
            }
        }
        (View::Record(fields, tail), TypeKind::Record(concrete)) => {
            for (name, field) in fields {
                let Some((_, concrete_field)) = concrete.iter().find(|(found, _)| found == name)
                else {
                    return Err(error("a concrete record lacks a field its use has"));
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
                None => Err(error("a closed record received more fields")),
            }
        }
        (View::Tuple(a), TypeKind::Tuple(b)) if a.len() == b.len() => {
            for (a, b) in a.iter().zip(b) {
                match_type(a, *b, substitution)?;
            }
            Ok(())
        }
        _ => Err(error("a concrete use does not match its inferred scheme")),
    }
}

fn scheme_result(
    scheme: &InferredScheme,
    result: Type,
    symbols: &Symbols,
) -> Result<Signature, PassError> {
    let View::Function(_, template_result) = scheme.ty.view() else {
        return Err(error("literal helper is not a function"));
    };
    let mut substitution = HashMap::default();
    match_type(&template_result, result, &mut substitution)?;
    substitute_type(&scheme.ty, &substitution, symbols)?.into_signature()
}

pub(crate) fn surface_type(
    ty: &h::Type,
    variables: &HashMap<Symbol, Type>,
    symbols: &Symbols,
) -> Result<Type, PassError> {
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
            .ok_or_else(|| error("data field contains an unbound type variable")),
        h::Type::Hole => Err(error(
            "`_` is allowed as a type only in a function signature",
        )),
        h::Type::Function(parameters, result) => Ok(Type::function(Signature {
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
                .collect::<Result<_, PassError>>()?,
            symbols,
        )),
        h::Type::Record(fields, _) => Ok(Type::record(
            fields
                .iter()
                .map(|(name, ty)| Ok((*name, surface_type(ty, variables, symbols)?)))
                .collect::<Result<_, PassError>>()?,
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

/// Whether `small` is `large` with parts left out: each type of `small`
/// found in `large`, in its place, under whatever `large` wraps it in.
/// Along any endless run of types some earlier one embeds in a later one,
/// so a run in which none does ends.
fn embeds_signature(small: &Signature, large: &Signature) -> bool {
    Embedding::default().signature(small, large)
}

/// What [`embeds_signature`] has found of each part of one type in each of
/// another, so that a pair is compared once and a comparison costs at most
/// the product of the two sizes.
#[derive(Default)]
struct Embedding {
    known: HashMap<(*const Type, *const Type), bool>,
}

impl Embedding {
    fn signature(&mut self, small: &Signature, large: &Signature) -> bool {
        self.all(&small.parameters, &large.parameters) && self.embeds(&small.result, &large.result)
    }

    fn all(&mut self, small: &[Type], large: &[Type]) -> bool {
        small.len() == large.len() && small.iter().zip(large).all(|(a, b)| self.embeds(a, b))
    }

    fn embeds(&mut self, small: &Type, large: &Type) -> bool {
        let pair = (std::ptr::from_ref(small), std::ptr::from_ref(large));
        if let Some(&found) = self.known.get(&pair) {
            return found;
        }
        let found = self.couples(*small, *large) || self.within(*small, *large);
        self.known.insert(pair, found);
        found
    }

    /// Whether the two are alike at the top, each part embedding in its own.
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
                        .all(|((a, x), (b, y))| a == b && self.embeds(x, y))
            }
            (TypeKind::Tuple(xs), TypeKind::Tuple(ys)) => self.all(xs, ys),
            _ => false,
        }
    }

    /// Whether `small` embeds in some part of `large`.
    fn within(&mut self, small: Type, large: Type) -> bool {
        match large.kind() {
            TypeKind::Named(_, parts) | TypeKind::Tuple(parts) => {
                parts.iter().any(|part| self.embeds(&small, part))
            }
            TypeKind::Function(signature) => signature
                .parameters
                .iter()
                .chain([&signature.result])
                .any(|part| self.embeds(&small, part)),
            TypeKind::Variants(tags) => tags
                .iter()
                .flat_map(|(_, fields)| fields)
                .any(|part| self.embeds(&small, part)),
            TypeKind::Record(fields) => fields.iter().any(|(_, part)| self.embeds(&small, part)),
        }
    }
}

fn located(module: ModuleId, span: crate::ast::Span, message: &str) -> PassError {
    PassError::at(module, span, message)
}

fn error(message: impl Into<String>) -> PassError {
    PassError::from(message.into())
}
