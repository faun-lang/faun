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
    structural: HashMap<FunctionKey, (ModuleId, crate::ast::Span)>,
    queue: VecDeque<FunctionKey>,
    functions: Vec<Option<Function>>,
    /// What asked for each requested definition, by its index.
    origins: Vec<Origin>,
    /// The definitions each call made first, by what it calls and where.
    instances_by_call_site: HashMap<(Symbol, (ModuleId, crate::ast::Span)), Vec<usize>>,
    /// The definition being specialized, which asks for what its body calls.
    current: Option<usize>,
    /// The next local a test's literal is held in, numbered apart from
    /// every clause's own.
    test_locals: u32,
    /// What each `from_nat` a numeral asked has answered.
    narrowings: Rc<Narrowings<'a>>,
}

impl<'a> Specializer<'a> {
    fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        // A concrete row's tags are in the order of their names, which are
        // this compilation's: what an earlier one worked out is not.
        CONCRETE.with(|cache| cache.borrow_mut().clear());
        Self::within(program, cx, Rc::new(Narrowings::new(program, cx)))
    }

    /// A specializer within the compilation `narrowings` belongs to.
    fn within(program: &'a t::Program, cx: &'a Context, narrowings: Rc<Narrowings<'a>>) -> Self {
        let constructors = program
            .data
            .values()
            .flat_map(|data| {
                data.constructors
                    .iter()
                    .map(|constructor| {
                        (constructor.name, (data.name, constructor.fields.as_slice()))
                    })
                    .chain(data.wrapper.iter().map(|wrapper| {
                        (
                            wrapper.constructor,
                            (data.name, std::slice::from_ref(&wrapper.field)),
                        )
                    }))
            })
            .collect();
        Self {
            symbols: &cx.symbols,
            prelude: &cx.prelude,
            members: &program.members,
            definitions: program
                .functions
                .iter()
                .map(|function| (function.name, function))
                .collect(),
            data: program.data.clone(),
            constructors,
            requested: HashMap::default(),
            structural: HashMap::default(),
            queue: VecDeque::new(),
            functions: Vec::new(),
            origins: Vec::new(),
            instances_by_call_site: HashMap::default(),
            current: None,
            test_locals: 1 << 30,
            narrowings,
        }
    }

    /// The key `entry` is specialized at, checking it takes what an entry
    /// may: nothing, or for an application exactly one `Host`.
    fn entry_key(
        &self,
        entry: Symbol,
        application_host: Option<Symbol>,
    ) -> Result<FunctionKey, PassError> {
        let scheme = self
            .definitions
            .get(&entry)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("entry has no inferred type"))?;
        let signature = concrete_scheme(scheme, self.symbols)?.into_signature()?;
        let valid_parameters = match (application_host, signature.parameters.as_slice()) {
            (None, []) => true,
            (Some(host), [parameter]) => {
                matches!(parameter.kind(), TypeKind::Named(found, arguments) if *found == host && arguments.is_empty())
            }
            _ => false,
        };
        if !valid_parameters {
            return Err(error(match application_host {
                Some(_) => "application entry must take exactly one Host",
                None => "Barb entry functions cannot take parameters",
            }));
        }
        Ok(FunctionKey {
            name: entry,
            signature,
            instance: Instance::Written,
        })
    }

    /// Specialize everything `entry` reaches, then everything each root
    /// reaches that it did not, so what the entry reaches keeps its order.
    fn run(
        mut self,
        entry: Option<FunctionKey>,
        roots: Vec<FunctionKey>,
    ) -> Result<Program, PassError> {
        for key in entry.iter().cloned().chain(roots) {
            // A root is asked for by nothing the last root reached.
            self.current = None;
            self.request(key);
            while let Some(key) = self.queue.pop_front() {
                let index = self.requested[&key];
                self.current = Some(index);
                let function = self.specialize_function(&key)?;
                self.functions[index] = Some(function);
            }
        }
        let program = Program {
            entry,
            functions: self
                .functions
                .into_iter()
                .map(|function| function.expect("every requested function was specialized"))
                .collect(),
            data: self.data,
        };
        Ok(program)
    }

    fn request(&mut self, key: FunctionKey) {
        self.enqueue(key);
    }

    /// Ask for `key`, answering where it is held among those asked for.
    fn enqueue(&mut self, key: FunctionKey) -> usize {
        if let Some(&index) = self.requested.get(&key) {
            return index;
        }
        let index = self.functions.len();
        self.requested.insert(key.clone(), index);
        self.functions.push(None);
        let depth = self
            .current
            .map_or(0, |caller| self.origins[caller].depth + 1);
        self.origins.push(Origin {
            key: key.clone(),
            caller: self.current,
            depth,
        });
        self.queue.push_back(key);
        index
    }

    /// Ask for `key`, which the expression at `at` calls.
    fn request_at(
        &mut self,
        key: FunctionKey,
        at: (ModuleId, crate::ast::Span),
    ) -> Result<(), PassError> {
        if self.is_structural(key.name, &key.signature.parameters) {
            self.structural.entry(key.clone()).or_insert(at);
        }
        self.request_from(key, at)
    }

    /// Ask for `key`, named at `at`, refusing a call that asks for the
    /// definition it is reached through again at a larger type. Nothing
    /// in a body depends on a type but its bounds, so a call that grew
    /// the types once grows them again from the larger ones, and each
    /// round would ask for another definition.
    fn request_from(
        &mut self,
        key: FunctionKey,
        at: (ModuleId, crate::ast::Span),
    ) -> Result<(), PassError> {
        if self.requested.contains_key(&key) {
            return Ok(());
        }
        // Only a definition this call made first can be one it makes again
        // larger, and only where this one is reached through it.
        let site = (key.name, at);
        let grows = self
            .instances_by_call_site
            .get(&site)
            .into_iter()
            .flatten()
            .any(|&earlier| {
                embeds_signature(&self.origins[earlier].key.signature, &key.signature)
                    && self.reached_through(earlier)
            });
        if grows {
            let name = self.symbols.spelling(key.name);
            let message = format!("this call asks for `{name}` again, at a larger type");
            return Err(located(at.0, at.1, &message)
                .note("each round would ask for another definition, without end")
                .help("recurse at the types the definition was given"));
        }
        let index = self.enqueue(key);
        self.instances_by_call_site
            .entry(site)
            .or_default()
            .push(index);
        Ok(())
    }

    /// Whether the definition being specialized is `earlier`, or was asked
    /// for through it.
    fn reached_through(&self, earlier: usize) -> bool {
        let depth = self.origins[earlier].depth;
        let mut at = self.current;
        while let Some(index) = at {
            let origin = &self.origins[index];
            if index == earlier || origin.depth <= depth {
                return index == earlier;
            }
            at = origin.caller;
        }
        false
    }

    fn specialize_function(&mut self, key: &FunctionKey) -> Result<Function, PassError> {
        if let Some(&at) = self.structural.get(key) {
            return self.structural_function(key, at);
        }
        let function = *self
            .definitions
            .get(&key.name)
            .ok_or_else(|| error("a called definition is missing"))?;
        let clauses = match &function.definition {
            t::Definition::External(provider) => {
                return Ok(Function {
                    key: key.clone(),
                    definition: Definition::External(*provider),
                });
            }
            t::Definition::Body(clauses) => clauses,
        };
        let module = function.module;
        let mut specialized = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let mut substitution = HashMap::default();
            match_parameters(
                &clause.signature.parameters,
                &clause.signature.result,
                &key.signature,
                &mut substitution,
            )?;
            self.discharge(&clause.bounds, &mut substitution)
                .map_err(|message| located(module, clause.span, &message))?;
            specialized.extend(self.clause(
                module,
                clause,
                &substitution,
                &key.signature.parameters,
            )?);
        }
        Ok(Function {
            key: key.clone(),
            definition: Definition::Body(specialized),
        })
    }

    /// A written clause at this specialization: one clause for each row its
    /// `|` patterns stand for, each with the one guard and body.
    fn clause(
        &mut self,
        module: ModuleId,
        clause: &t::Clause,
        substitution: &HashMap<TypeVariable, Type>,
        parameters: &[Type],
    ) -> Result<Vec<Clause>, PassError> {
        let guard = clause
            .guard
            .as_ref()
            .map(|expression| self.expr(module, expression, substitution))
            .transpose()?;
        let body = self.body(module, &clause.body, substitution)?;
        let mut rows = t::Pattern::rows(&clause.patterns);
        let last = rows.pop().expect("a clause is at least one row");
        let mut clauses = Vec::with_capacity(rows.len() + 1);
        for row in rows {
            clauses.push(self.row(
                module,
                clause,
                &row,
                parameters,
                RowBody {
                    guard: guard.clone(),
                    body: body.clone(),
                },
            )?);
        }
        clauses.push(self.row(module, clause, &last, parameters, RowBody { guard, body })?);
        Ok(clauses)
    }

    /// One row of a clause's patterns, its literals tested before `guard`.
    fn row(
        &mut self,
        module: ModuleId,
        clause: &t::Clause,
        row: &[t::Pattern],
        parameters: &[Type],
        RowBody { guard, body }: RowBody,
    ) -> Result<Clause, PassError> {
        let mut next = clause.locals;
        let mut tests = Vec::new();
        let patterns = row
            .iter()
            .zip(parameters)
            .map(|(pattern, ty)| {
                self.tested(
                    ModuleSite {
                        module,
                        span: clause.span,
                    },
                    pattern,
                    *ty,
                    PatternTests {
                        next: &mut next,
                        tests: &mut tests,
                    },
                )
            })
            .collect::<Result<_, _>>()?;
        let guard = self.joined(module, clause.span, tests, guard);
        Ok(Clause {
            patterns,
            effects: clause.effects.clone(),
            guard,
            body,
        })
    }

    /// An expression at this specialization, widened where checking said a
    /// signature answers it as a wider type and the two differ here.
    /// A clause pattern at its type, each literal a test rather than a
    /// shape taken out as a fresh name and tested with its type's `equals`:
    /// a numeral of a word, and a string. The tests are what the clause's
    /// guard asks first.
    fn tested(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        pattern: &t::Pattern,
        ty: Type,
        PatternTests { next, tests }: PatternTests<'_>,
    ) -> Result<Pattern, PassError> {
        // A range binds nothing it shows: a fresh name, and each end it has
        // asked of that name, through the type's `cmp`.
        if let t::Pattern::Range(start, end) = pattern {
            let local = h::LocalId(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 locals");
            let subject = Expr {
                module,
                span,
                ty,
                kind: ExprKind::Local(local),
            };
            if let Some(start) = start {
                let low = self.natural_numeral(
                    module,
                    span,
                    IntegerLiteral {
                        magnitude: start.magnitude.clone(),
                        sign: start.sign,
                        notation: start.notation,
                    },
                    ty,
                )?;
                tests.push(self.at_most(ModuleSite { module, span }, low, subject.clone(), ty)?);
            }
            if let Some(end) = end {
                let high = self.natural_numeral(
                    module,
                    span,
                    IntegerLiteral {
                        magnitude: end.magnitude.clone(),
                        sign: end.sign,
                        notation: end.notation,
                    },
                    ty,
                )?;
                tests.push(self.at_most(ModuleSite { module, span }, subject, high, ty)?);
            }
            return Ok(Pattern::Bind(local));
        }
        let literal = match pattern {
            t::Pattern::String(bytes) => Some((
                crate::blessed::string(bytes, self.prelude),
                self.prelude.str_equals,
            )),
            t::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => match ty.kind() {
                TypeKind::Named(name, _) => self
                    .prelude
                    .words
                    .iter()
                    .find(|word| word.ty == *name)
                    .map(|word| {
                        let kind = NumeralType::Word(word);
                        if *notation == Notation::Character {
                            crate::blessed::character(magnitude, kind, self.prelude).map_err(
                                |failure| {
                                    failure.advise(located(module, span, &failure.to_string()))
                                },
                            )?;
                        }
                        crate::blessed::numeral(
                            IntegerLiteral {
                                magnitude: magnitude.clone(),
                                sign: *sign,
                                notation: *notation,
                            },
                            kind,
                            self.prelude,
                        )
                        .map(|literal| (literal, word.equals))
                        .map_err(|failure| located(module, span, &failure.to_string()))
                    })
                    .transpose()?,
                _ => None,
            },
            _ => None,
        };
        if let Some((literal, equals)) = literal {
            let local = h::LocalId(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 locals");
            let value = self.literal(module, span, &literal, ty)?;
            let subject = Expr {
                module,
                span,
                ty,
                kind: ExprKind::Local(local),
            };
            let bool_ty = Type::named(self.prelude.bool_, Vec::new());
            let key = self.method_key(equals, ty, std::slice::from_ref(&ty), bool_ty)?;
            self.request(key.clone());
            tests.push(Expr {
                module,
                span,
                ty: bool_ty,
                kind: ExprKind::DirectCall(key, vec![subject, value]),
            });
            return Ok(Pattern::Bind(local));
        }
        let fields: Option<(Symbol, Vec<(&t::Pattern, Type)>)> = match (pattern, ty.kind()) {
            (t::Pattern::Constructor(constructor, fields), TypeKind::Named(..)) => {
                let types = self.constructor_fields(*constructor, ty)?;
                Some((*constructor, fields.iter().zip(types).collect()))
            }
            (
                t::Pattern::Tag(label, fields) | t::Pattern::Constructor(label, fields),
                TypeKind::Variants(tags),
            ) => {
                let types = tags
                    .iter()
                    .find(|(found, _)| found == label)
                    .map(|(_, types)| types.clone())
                    .unwrap_or_default();
                Some((*label, fields.iter().zip(types).collect()))
            }
            _ => None,
        };
        if let Some((constructor, fields)) = fields {
            let fields = fields
                .into_iter()
                .map(|(field, ty)| {
                    self.tested(
                        ModuleSite { module, span },
                        field,
                        ty,
                        PatternTests { next, tests },
                    )
                })
                .collect::<Result<_, _>>()?;
            return Ok(Pattern::Constructor(constructor, fields));
        }
        Ok(match (pattern, ty.kind()) {
            (t::Pattern::List(elements, rest), TypeKind::Named(_, arguments))
                if arguments.len() == 1 =>
            {
                let element = arguments[0];
                Pattern::List(
                    elements
                        .iter()
                        .map(|item| {
                            self.tested(
                                ModuleSite { module, span },
                                item,
                                element,
                                PatternTests { next, tests },
                            )
                        })
                        .collect::<Result<_, _>>()?,
                    rest.as_deref()
                        .map(|rest| {
                            self.tested(
                                ModuleSite { module, span },
                                rest,
                                ty,
                                PatternTests { next, tests },
                            )
                        })
                        .transpose()?
                        .map(Box::new),
                )
            }
            (t::Pattern::Ending(front, last), TypeKind::Named(_, arguments))
                if arguments.len() == 1 =>
            {
                let element = arguments[0];
                let nat = Type::named(self.prelude.nat, Vec::new());
                let len = self.method_key(self.prelude.list_len, ty, &[], nat)?;
                let take =
                    self.method_key(self.prelude.list_take, ty, std::slice::from_ref(&nat), ty)?;
                let drop = self.method_key(self.prelude.list_drop, ty, &[nat], ty)?;
                for key in [&len, &take, &drop] {
                    self.request(key.clone());
                }
                Pattern::Split(Box::new(Split {
                    front: self.tested(
                        ModuleSite { module, span },
                        front,
                        ty,
                        PatternTests { next, tests },
                    )?,
                    last: last
                        .iter()
                        .map(|item| {
                            self.tested(
                                ModuleSite { module, span },
                                item,
                                element,
                                PatternTests { next, tests },
                            )
                        })
                        .collect::<Result<_, _>>()?,
                    len,
                    take,
                    drop,
                }))
            }
            (t::Pattern::Record(fields, _), TypeKind::Record(types)) => Pattern::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        let field_ty = types
                            .iter()
                            .find(|(found, _)| found == name)
                            .map(|(_, ty)| *ty)
                            .ok_or_else(|| {
                                error("a record pattern names a field its type lacks")
                            })?;
                        Ok((
                            *name,
                            self.tested(
                                ModuleSite { module, span },
                                field,
                                field_ty,
                                PatternTests { next, tests },
                            )?,
                        ))
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            (t::Pattern::Tuple(members), TypeKind::Tuple(types)) => Pattern::Product(
                members
                    .iter()
                    .zip(types)
                    .map(|(member, ty)| {
                        self.tested(
                            ModuleSite { module, span },
                            member,
                            *ty,
                            PatternTests { next, tests },
                        )
                    })
                    .collect::<Result<_, _>>()?,
            ),
            (t::Pattern::As(local, pattern), _) => Pattern::As(
                *local,
                Box::new(self.tested(
                    ModuleSite { module, span },
                    pattern,
                    ty,
                    PatternTests { next, tests },
                )?),
            ),
            _ => convert_pattern(pattern),
        })
    }

    /// A clause's literal tests and its written guard as one guard, the
    /// tests first.
    fn joined(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        tests: Vec<Expr>,
        guard: Option<Expr>,
    ) -> Option<Expr> {
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let mut conditions = tests.into_iter().chain(guard);
        let mut joined = conditions.next()?;
        for condition in conditions {
            let both = ExprKind::Connective(Connective::And, Box::new(joined), Box::new(condition));
            joined = Expr {
                module,
                span,
                ty: bool_ty,
                kind: both,
            };
        }
        Some(joined)
    }

    fn body(
        &mut self,
        module: ModuleId,
        body: &t::Body,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Body, PassError> {
        Ok(Body {
            bindings: body
                .bindings
                .iter()
                .map(|binding| {
                    Ok(Binding {
                        pattern: convert_pattern(&binding.pattern),
                        value: self.expr(module, &binding.value, substitution)?,
                    })
                })
                .collect::<Result<_, PassError>>()?,
            result: self.expr(module, &body.result, substitution)?,
        })
    }

    fn expr(
        &mut self,
        module: ModuleId,
        expression: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Expr, PassError> {
        let ty = self.site_type(&expression.ty, substitution)?;
        let span = expression.span;
        let kind = match &expression.kind {
            t::ExprKind::Block(body) => {
                ExprKind::Block(Box::new(self.body(module, body, substitution)?))
            }
            t::ExprKind::Local(local) => ExprKind::Local(*local),
            t::ExprKind::Function(name) => {
                let key = FunctionKey {
                    name: *name,
                    signature: ty.into_signature()?,
                    instance: Instance::Written,
                };
                self.request_from(key.clone(), (module, span))?;
                ExprKind::Function(key, Callable)
            }
            t::ExprKind::Constructor(name) => {
                if matches!(ty.kind(), TypeKind::Function(_)) {
                    ExprKind::ConstructorFunction(*name, Callable)
                } else {
                    ExprKind::Construct(*name, Vec::new())
                }
            }
            t::ExprKind::Construct(name, fields) => ExprKind::Construct(
                *name,
                fields
                    .iter()
                    .map(|e| self.expr(module, e, substitution))
                    .collect::<Result<_, _>>()?,
            ),
            t::ExprKind::Literal(literal) => return self.literal(module, span, literal, ty),
            t::ExprKind::Numeral(numeral) => return self.numeral(module, span, numeral, ty),
            t::ExprKind::Record(fields) => ExprKind::Record(
                fields
                    .iter()
                    .map(|(name, value)| Ok((*name, self.expr(module, value, substitution)?)))
                    .collect::<Result<_, PassError>>()?,
            ),
            t::ExprKind::Update(base, fields) => ExprKind::Update(
                Box::new(self.expr(module, base, substitution)?),
                fields
                    .iter()
                    .map(|(name, value)| Ok((*name, self.expr(module, value, substitution)?)))
                    .collect::<Result<_, PassError>>()?,
            ),
            t::ExprKind::Tuple(members) => ExprKind::Tuple(
                members
                    .iter()
                    .map(|e| self.expr(module, e, substitution))
                    .collect::<Result<_, _>>()?,
            ),
            t::ExprKind::Lambda(patterns, body) => ExprKind::Lambda(
                expression.site,
                patterns.iter().map(convert_pattern).collect(),
                Box::new(self.expr(module, body, substitution)?),
                Callable,
            ),
            t::ExprKind::Call(head, arguments) => {
                let arguments = arguments
                    .iter()
                    .map(|e| self.expr(module, e, substitution))
                    .collect::<Result<_, _>>()?;
                let head = self.expr(module, head, substitution)?;
                match head.kind {
                    ExprKind::Function(key, _) => ExprKind::DirectCall(key, arguments),
                    ExprKind::ConstructorFunction(name, _) => ExprKind::Construct(name, arguments),
                    // Nullary constructors may be written with `()`.
                    ExprKind::Construct(name, fields) if fields.is_empty() => {
                        ExprKind::Construct(name, arguments)
                    }
                    _ => ExprKind::Invoke(Box::new(head), arguments, Callable),
                }
            }
            // A bare read through a bound is the owner's field where it has one.
            t::ExprKind::Method(
                t::Target::Bound {
                    owner,
                    member,
                    bare: true,
                },
                arguments,
            ) if self
                .field_type(self.site_type(owner, substitution)?, *member)?
                .is_some() =>
            {
                let [receiver] = arguments.as_slice() else {
                    return Err(error("a field is read off one value"));
                };
                let receiver = self.expr(module, receiver, substitution)?;
                ExprKind::Project(Box::new(receiver), *member)
            }
            t::ExprKind::Method(target, arguments) => {
                let name = self.target_name(target, substitution)?;
                let arguments = arguments
                    .iter()
                    .map(|e| self.expr(module, e, substitution))
                    .collect::<Result<Vec<_>, _>>()?;
                self.method_call(module, span, ty, name, arguments)?
            }
            // Only once the operator's method is known, here, is it known
            // to be `Bool`'s: a generic `a & b` is the connective where `a`
            // is `Bool`, and a call of its method elsewhere.
            t::ExprKind::Connective(target, left, right) => {
                let name = self.target_name(target, substitution)?;
                let left = self.expr(module, left, substitution)?;
                let right = self.expr(module, right, substitution)?;
                let connective = if name == self.prelude.bool_and {
                    Some(Connective::And)
                } else if name == self.prelude.bool_or {
                    Some(Connective::Or)
                } else {
                    None
                };
                match connective {
                    Some(connective) => {
                        ExprKind::Connective(connective, Box::new(left), Box::new(right))
                    }
                    None => self.method_call(module, span, ty, name, vec![left, right])?,
                }
            }
            // Only once the value's type is known, here, is it known to be a
            // `Str`, whose splice is the text itself rather than its literal.
            t::ExprKind::Spliced(target, value) => {
                let value = self.expr(module, value, substitution)?;
                if value.ty == Type::named(self.prelude.str_, Vec::new()) {
                    return Ok(value);
                }
                let name = self.target_name(target, substitution)?;
                self.method_call(module, span, ty, name, vec![value])?
            }
            t::ExprKind::Project(receiver, field) => {
                ExprKind::Project(Box::new(self.expr(module, receiver, substitution)?), *field)
            }
            t::ExprKind::Widen(value) => {
                let value = self.expr(module, value, substitution)?;
                if value.ty == ty {
                    return Ok(value);
                }
                ExprKind::Widen(Box::new(value))
            }
            // A row for each choice of alternatives, its literals tested
            // as a clause's are, before nothing.
            t::ExprKind::Is(value, pattern) => {
                let value = self.expr(module, value, substitution)?;
                let mut next = self.test_locals;
                let mut rows = Vec::new();
                for row in t::Pattern::rows(std::slice::from_ref(pattern)) {
                    let mut tests = Vec::new();
                    let pattern = self.tested(
                        ModuleSite { module, span },
                        &row[0],
                        value.ty,
                        PatternTests {
                            next: &mut next,
                            tests: &mut tests,
                        },
                    )?;
                    rows.push(GuardedPattern {
                        pattern,
                        guard: self.joined(module, span, tests, None),
                    });
                }
                self.test_locals = next;
                ExprKind::Is(Box::new(value), rows)
            }
            t::ExprKind::Match(value, arms) => {
                let value = self.expr(module, value, substitution)?;
                let mut specialized = Vec::with_capacity(arms.len());
                for arm in arms {
                    let guard = arm
                        .guard
                        .as_ref()
                        .map(|guard| self.expr(module, guard, substitution))
                        .transpose()?;
                    let mut next = self.test_locals;
                    let mut rows = Vec::new();
                    for row in t::Pattern::rows(std::slice::from_ref(&arm.pattern)) {
                        let mut tests = Vec::new();
                        let pattern = self.tested(
                            ModuleSite { module, span },
                            &row[0],
                            value.ty,
                            PatternTests {
                                next: &mut next,
                                tests: &mut tests,
                            },
                        )?;
                        rows.push(GuardedPattern {
                            pattern,
                            guard: self.joined(module, span, tests, guard.clone()),
                        });
                    }
                    self.test_locals = next;
                    let body = self.expr(module, &arm.body, substitution)?;
                    specialized.push(Arm { rows, body });
                }
                ExprKind::Match(Box::new(value), specialized)
            }
            t::ExprKind::If(condition, yes, no) => ExprKind::If(
                Box::new(self.expr(module, condition, substitution)?),
                Box::new(self.expr(module, yes, substitution)?),
                Box::new(self.expr(module, no, substitution)?),
            ),
            t::ExprKind::Try(value) => {
                ExprKind::Try(Box::new(self.expr(module, value, substitution)?))
            }
            t::ExprKind::Return(value) => {
                ExprKind::Return(Box::new(self.expr(module, value, substitution)?))
            }
        };
        Ok(Expr {
            module,
            span,
            ty,
            kind,
        })
    }

    /// A site's type at this specialization. A type variable nothing pinned
    /// -- the element of `[]` in `[].len()` -- is `Nat`, as in Ori: no value
    /// of it is ever built, so which type it is cannot be seen. A row's
    /// rest nothing pinned holds no tags instead.
    fn site_type(
        &self,
        template: &Ty,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Type, PassError> {
        let mut free = Vec::new();
        ordinary_variables(template, &mut free);
        free.retain(|variable| !substitution.contains_key(variable));
        if free.is_empty() {
            return substitute_type(template, substitution, self.symbols);
        }
        let mut defaulted = substitution.clone();
        for variable in free {
            defaulted.insert(variable, Type::named(self.prelude.nat, Vec::new()));
        }
        substitute_type(template, &defaulted, self.symbols)
    }

    /// The type of `owner`'s field `name`, where it is a record having it
    /// or a declared type whose record does.
    fn field_type(&self, owner: Type, name: Symbol) -> Result<Option<Type>, PassError> {
        let fields = match owner.kind() {
            TypeKind::Record(fields) => fields.clone(),
            TypeKind::Named(owner, arguments) => {
                let Some(wrapper) = self.data.get(owner).and_then(|data| data.wrapper.as_ref())
                else {
                    return Ok(None);
                };
                let data = &self.data[owner];
                let variables: HashMap<_, _> = data
                    .parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied())
                    .collect();
                let TypeKind::Record(fields) =
                    surface_type(&wrapper.field, &variables, self.symbols)?.kind()
                else {
                    return Ok(None);
                };
                fields.clone()
            }
            _ => return Ok(None),
        };
        let field = fields
            .into_iter()
            .find(|(field, _)| *field == name)
            .map(|(_, ty)| ty);
        Ok(field)
    }

    /// The method `target` calls, as specialized here.
    fn target_name(
        &self,
        target: &t::Target,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Symbol, PassError> {
        match target {
            t::Target::Direct(name) => Ok(*name),
            t::Target::Bound { owner, member, .. } => {
                let owner = self.site_type(owner, substitution)?;
                self.implementation(owner, *member)
            }
        }
    }

    /// A call of method `name` on `arguments`, the receiver first, answering
    /// `ty`.
    fn method_call(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        ty: Type,
        name: Symbol,
        arguments: Vec<Expr>,
    ) -> Result<ExprKind, PassError> {
        let key = if let Some((receiver, rest)) = arguments.split_first() {
            let types: Vec<_> = rest.iter().map(|arg| arg.ty).collect();
            self.method_key(name, receiver.ty, &types, ty)?
        } else {
            FunctionKey {
                name,
                signature: Signature {
                    parameters: Vec::new(),
                    result: ty,
                },
                instance: Instance::Written,
            }
        };
        self.request_at(key.clone(), (module, span))?;
        Ok(ExprKind::DirectCall(key, arguments))
    }

    /// Which method of `owner` is its `member`.
    fn implementation(&self, owner: Type, member: Symbol) -> Result<Symbol, PassError> {
        if self.is_structural(member, std::slice::from_ref(&owner)) {
            return Ok(member);
        }
        let TypeKind::Named(name, _) = owner.kind() else {
            return Err(error(
                "a `where` bound is met only by a declared type's methods",
            ));
        };
        self.members
            .get(&(*name, member))
            .copied()
            .ok_or_else(|| error("a type does not have a member a `where` bound asks of it"))
    }

    /// Fix what a definition's bounds determine: once an owner is known, its
    /// member's implementation says the types of the member's other
    /// positions, which may be all that says what a variable is. The bound's
    /// shape and the implementation's signature are met from both sides, so
    /// a position either one knows fixes the other's. Runs until nothing
    /// more is determined; a bound still open then names a variable nothing
    /// determines, which is refused rather than guessed.
    fn discharge(
        &self,
        bounds: &[InferredBound],
        substitution: &mut HashMap<TypeVariable, Type>,
    ) -> Result<(), String> {
        let mut open: Vec<&InferredBound> = bounds.iter().collect();
        loop {
            let before = substitution.len();
            let mut waiting = Vec::new();
            for bound in open {
                let Ok(owner) = substitute_type(&bound.owner, substitution, self.symbols) else {
                    waiting.push(bound);
                    continue;
                };
                // A field read: what the owner's field is, the bound answers.
                let field = if bound.bare {
                    self.field_type(owner, bound.member)
                        .map_err(|failure| failure.message)?
                } else {
                    None
                };
                if let Some(field) = field {
                    let View::Function(_, result) = bound.ty.view() else {
                        return Err("a field bound reads a value".to_owned());
                    };
                    match_type(&result, field, substitution).map_err(|failure| failure.message)?;
                    continue;
                }
                let target = self
                    .implementation(owner, bound.member)
                    .map_err(|failure| failure.message)?;
                // A record's or a tuple's own member takes two of it: the
                // owner says all there is.
                if self.is_structural(target, std::slice::from_ref(&owner)) {
                    continue;
                }
                let scheme = self
                    .definitions
                    .get(&target)
                    .map(|function| &function.scheme)
                    .ok_or("a bound's implementation has no scheme")?;
                let View::Function(parameters, result) = scheme.ty.view() else {
                    continue;
                };
                let result = &result;
                // The implementation at this owner: fixed by its receiver,
                // or for a member of the type, by what it answers where
                // that is the type itself. A member answering the type
                // inside something else, as `from_nat` answers a `Result`
                // of it, is fixed by meeting the bound, which names the
                // owner where the member does.
                let mut fixed = HashMap::default();
                if bound.associated {
                    if match_type(result, owner, &mut fixed).is_err() {
                        fixed.clear();
                    }
                } else if parameters
                    .first()
                    .is_some_and(|receiver| match_type(receiver, owner, &mut fixed).is_err())
                {
                    continue;
                }
                while meet(
                    &bound.ty,
                    &scheme.ty,
                    BoundSubstitutions {
                        known: substitution,
                        fixed: &mut fixed,
                    },
                    self.symbols,
                ) {}
                if substitute_type(&bound.ty, substitution, self.symbols).is_err() {
                    waiting.push(bound);
                }
            }
            if waiting.is_empty() {
                return Ok(());
            }
            if substitution.len() == before {
                return Err(format!(
                    "nothing determines the types a `where` bound's member `{}` takes here",
                    self.symbols.text(waiting[0].member)
                ));
            }
            open = waiting;
        }
    }

    /// A numeral at its type here: elaborated by checking where that type
    /// was known there, and here where it was generic.
    fn numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: &t::Numeral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        if let Some(scale) = numeral.scale {
            let float = match ty.kind() {
                TypeKind::Named(name, arguments) if arguments.is_empty() => {
                    self.prelude.floats.iter().find(|float| float.ty == *name)
                }
                _ => None,
            }
            .ok_or_else(|| located(module, span, "a decimal numeral is an `F32` or an `F64`"))?;
            let literal =
                crate::blessed::decimal(numeral.magnitude.clone(), scale, numeral.sign, float);
            return self.literal(module, span, &literal, ty);
        }
        self.natural_numeral(
            module,
            span,
            IntegerLiteral {
                magnitude: numeral.magnitude.clone(),
                sign: numeral.sign,
                notation: numeral.notation,
            },
            ty,
        )
    }

    /// A numeral with no point, `magnitude` negated or not and written as
    /// a character literal or not, at `ty`, which must be one a numeral can
    /// be.
    fn natural_numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: IntegerLiteral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let kind = match ty.kind() {
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.nat =>
            {
                Some(NumeralType::Nat)
            }
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.int =>
            {
                Some(NumeralType::Int)
            }
            TypeKind::Named(name, arguments) if arguments.is_empty() => self
                .prelude
                .words
                .iter()
                .find(|word| word.ty == *name)
                .map(NumeralType::Word),
            _ => None,
        }
        .ok_or_else(|| {
            let message = match ty.kind() {
                TypeKind::Named(name, _) => {
                    format!("a numeral cannot be a `{}`", self.symbols.spelling(*name))
                }
                _ => "a numeral cannot be of this type".to_owned(),
            };
            located(module, span, &message)
                .note("a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`")
        })?;
        if numeral.notation == Notation::Character {
            crate::blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(|failure| failure.advise(located(module, span, &failure.to_string())))?;
        }
        let literal = crate::blessed::numeral(numeral, kind, self.prelude)
            .map_err(|failure| located(module, span, &failure.to_string()))?;
        self.literal(module, span, &literal, ty)
    }

    /// `low <= high` at `ty`: the `le` view of what `ty`'s `cmp` answers.
    fn at_most(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        low: Expr,
        high: Expr,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let cmp = self
            .prelude
            .cmp
            .ok_or_else(|| error("a range is tested with `cmp`, which nothing declares"))?;
        let order = Type::named(self.prelude.order, Vec::new());
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let target = self
            .implementation(ty, cmp)
            .map_err(|_| located(module, span, "a range is tested with its type's `cmp`"))?;
        let compare = self.method_key(target, ty, std::slice::from_ref(&ty), order)?;
        self.request_at(compare.clone(), (module, span))?;
        let view = self.method_key(self.prelude.order_le, order, &[], bool_ty)?;
        self.request(view.clone());
        let compared = Expr {
            module,
            span,
            ty: order,
            kind: ExprKind::DirectCall(compare, vec![low, high]),
        };
        Ok(Expr {
            module,
            span,
            ty: bool_ty,
            kind: ExprKind::DirectCall(view, vec![compared]),
        })
    }

    fn method_key(
        &self,
        name: Symbol,
        receiver: Type,
        arguments: &[Type],
        result: Type,
    ) -> Result<FunctionKey, PassError> {
        let mut parameters = Vec::with_capacity(arguments.len() + 1);
        parameters.push(receiver);
        parameters.extend_from_slice(arguments);
        let signature = Signature { parameters, result };
        if self.is_structural(name, &signature.parameters) {
            return Ok(FunctionKey {
                name,
                signature,
                instance: Instance::Written,
            });
        }
        let scheme = self
            .definitions
            .get(&name)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("method target has no inferred scheme"))?;
        let mut substitution = HashMap::default();
        match_signature(&scheme.ty, &signature, &mut substitution)?;
        Ok(FunctionKey {
            name,
            signature,
            instance: Instance::Written,
        })
    }

    fn literal(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        literal: &LiteralExpr,
        expected: Type,
    ) -> Result<Expr, PassError> {
        let kind = match literal {
            LiteralExpr::Narrowed {
                from_nat,
                written,
                notation,
            } => {
                let value = self.narrowed(
                    module,
                    span,
                    Conversion {
                        from_nat: *from_nat,
                        written,
                        notation: *notation,
                    },
                    expected,
                )?;
                return self.literal(module, span, &value, expected);
            }
            LiteralExpr::Natural(magnitude) => ExprKind::Natural(magnitude.clone()),
            LiteralExpr::Bytes(bytes) => ExprKind::Bytes(bytes.clone()),
            LiteralExpr::Construct(constructor, fields) => {
                let field_types = self.constructor_fields(*constructor, expected)?;
                if fields.len() != field_types.len() {
                    return Err(error(
                        "literal constructor arity does not match its declaration",
                    ));
                }
                ExprKind::Construct(
                    *constructor,
                    fields
                        .iter()
                        .zip(field_types)
                        .map(|(field, ty)| self.literal(module, span, field, ty))
                        .collect::<Result<_, _>>()?,
                )
            }
            LiteralExpr::Call(function, arguments) => {
                let scheme = self
                    .definitions
                    .get(function)
                    .map(|function| &function.scheme)
                    .ok_or_else(|| error("literal helper has no inferred scheme"))?;
                let signature = scheme_result(scheme, expected, self.symbols)?;
                if arguments.len() != signature.parameters.len() {
                    return Err(error("literal helper arity does not match its declaration"));
                }
                let key = FunctionKey {
                    name: *function,
                    signature,
                    instance: Instance::Written,
                };
                self.request(key.clone());
                let arguments = arguments
                    .iter()
                    .zip(&key.signature.parameters)
                    .map(|(argument, ty)| self.literal(module, span, argument, *ty))
                    .collect::<Result<_, _>>()?;
                ExprKind::DirectCall(key, arguments)
            }
        };
        Ok(Expr {
            module,
            span,
            ty: expected,
            kind,
        })
    }

    /// The literal building what `from_nat` answers `Ok` with for the
    /// number `written` at `expected`, refused where it answers `Err`.
    fn narrowed(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        Conversion {
            from_nat,
            written,
            notation,
        }: Conversion<'_>,
        expected: Type,
    ) -> Result<LiteralExpr, PassError> {
        let name = match expected.kind() {
            TypeKind::Named(name, _) => self.symbols.spelling(*name).to_string(),
            _ => "its type".to_owned(),
        };
        let scheme = self
            .definitions
            .get(&from_nat)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("`from_nat` has no inferred scheme"))?;
        let ok = match scheme.ty.view() {
            View::Function([_], result) => match result.view() {
                View::Named(result, [ok, _]) if result == self.prelude.result => Some(*ok),
                _ => None,
            },
            _ => None,
        }
        .ok_or_else(|| {
            located(
                module,
                span,
                &format!("`{name}.from_nat` must take a `Nat` and answer a `Result` for a `{name}` to take numerals"),
            )
        })?;
        let mut substitution = HashMap::default();
        match_type(&ok, expected, &mut substitution)?;
        let key = FunctionKey {
            name: from_nat,
            signature: substitute_type(&scheme.ty, &substitution, self.symbols)?
                .into_signature()?,
            instance: Instance::Written,
        };
        let member_name = format!("{name}.from_nat");
        match self
            .narrowings
            .evaluate(&key, &member_name, written)
            .map_err(|error| match error.at {
                Some(_) => error,
                None => error.placed(module, span),
            })? {
            Narrowed::Value(value) => Ok(value),
            Narrowed::Rejected(rejected_value) => {
                let failure = crate::blessed::LiteralElaborationError::TooLarge {
                    written: written.clone(),
                    notation,
                    name,
                    result: rejected_value,
                };
                Err(failure.advise(located(module, span, &failure.to_string())))
            }
        }
    }

    fn constructor_fields(
        &self,
        constructor: Symbol,
        result: Type,
    ) -> Result<Vec<Type>, PassError> {
        let (declared_owner, fields) = self
            .constructors
            .get(&constructor)
            .ok_or_else(|| error("constructor declaration is missing"))?;
        let TypeKind::Named(owner, arguments) = result.kind() else {
            return Err(error("constructor result is not a named type"));
        };
        if owner != declared_owner {
            return Err(error("constructor result has the wrong owner"));
        }
        let data = &self.data[owner];
        if data.parameters.len() != arguments.len() {
            return Err(error("type specialization has the wrong arity"));
        }
        let variables: HashMap<_, _> = data
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect();
        fields
            .iter()
            .map(|field| surface_type(field, &variables, self.symbols))
            .collect()
    }
}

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
                    return Err(error("a concrete tag row lacks a tag its use holds"));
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
            "`_` cannot stand for a type here: it is allowed only in a function's signature",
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
