//! [`type_check`] runs polymorphic inference and resolves methods.
//!
//! Algorithm W keeps unsigned recursive groups monomorphic until the
//! whole group is checked.
//! Tag rows use Rémy's unification. A signature's result row is rigid
//! in the body, and callers may widen it.
//! Structural `where` bounds defer member selection until specialization.

#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use crate::literal::{Notation, Sign};
use crate::warnings::VisibleOwner;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

use super::blessed::{self, LiteralExpr, PreludeIds};
use super::context::Context;
use super::diagnostic::{Advised, Diagnostic, PassError, Unplaced, counted, given};
use super::hir as h;
use super::pass_errors::PassErrors;
use super::{ModuleId, Symbol, Symbols};
use crate::declarations as n;
use crate::diagnostic::ModuleSite;

pub(crate) use effects::{CALLBACK_HELP, CALLBACK_NOTE, wrong_arrow};
pub(crate) use equations::{Equations, Instance};
pub use ty::{Ty, TypeVariable, View};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferredScheme {
    pub variables: Vec<TypeVariable>,
    pub ty: Ty,
    pub bounds: Vec<InferredBound>,
}

/// The receiver is the first parameter of a method's type.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferredBound {
    pub owner: Ty,
    pub member: Symbol,
    pub ty: Ty,
    pub reach: Reach,
    pub numeral: Option<NumeralOperation>,
}

pub(crate) const FUNCTION_USE_NOTE: &str = "a function can only be called or passed as an argument";

const UNDECLARED_CONSTRUCTOR: &str = "a constructor has no declared type";

pub(crate) const NUMERAL_NOTE: &str = "a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`";

pub(crate) const DECIMAL_NOTE: &str = "a numeral with a decimal point is an `F32` or an `F64`";

/// The name `inspect` replaced, so a call or a declaration of it is told what to write.
pub(crate) const RETIRED_TO_STR: &str = "to_str";

pub(crate) const TO_STR_NOTE: &str =
    "`to_str` is now `inspect`, which writes a value as source does, a `Str` in quotes";

pub(crate) const TO_STR_HELP: &str =
    "call `inspect()`, or splice the value into a string to insert its text: `\"${…}\"`";

const NEVER_RETURNS_HELP: &str =
    "end the body with a call that never returns, such as `host.exit!(0)`";

const UNIT_BLOCK_NOTE: &str = "a block ending in a binding or an early-return line returns `{}`";

/// Dense site IDs allow a vector in place of a hash table.
#[derive(Debug)]
struct SiteMap<T> {
    first: u32,
    found: Vec<Option<T>>,
}

impl<T> Default for SiteMap<T> {
    fn default() -> Self {
        Self {
            first: 0,
            found: Vec::new(),
        }
    }
}

impl<T> SiteMap<T> {
    fn at(&self, site: h::SiteId) -> Option<usize> {
        let at = usize::try_from(site.0.checked_sub(self.first)?).ok()?;
        (at < self.found.len()).then_some(at)
    }

    fn get(&self, site: h::SiteId) -> Option<&T> {
        self.found[self.at(site)?].as_ref()
    }

    fn insert(&mut self, site: h::SiteId, value: T) {
        if self.found.is_empty() {
            self.first = site.0;
        } else if site.0 < self.first {
            let before = usize::try_from(self.first - site.0).expect("a site fits");
            self.found
                .splice(0..0, std::iter::repeat_with(|| None).take(before));
            self.first = site.0;
        }
        let at = usize::try_from(site.0 - self.first).expect("a site fits");
        if at >= self.found.len() {
            self.found.resize_with(at + 1, || None);
        }
        self.found[at] = Some(value);
    }
}

impl<T> FromIterator<(h::SiteId, T)> for SiteMap<T> {
    fn from_iter<I: IntoIterator<Item = (h::SiteId, T)>>(items: I) -> Self {
        let mut map = Self::default();
        for (site, value) in items {
            map.insert(site, value);
        }
        map
    }
}

// Later passes receive typed HIR without looking up inference side tables.
#[derive(Default)]
struct Facts {
    values: HashMap<Symbol, InferredScheme>,
    expressions: SiteMap<Ty>,
    clauses: HashMap<h::SiteId, ClauseSignature>,
    literals: SiteMap<LiteralExpr>,
    methods: HashMap<h::SiteId, Symbol>,
    projections: HashMap<h::SiteId, Symbol>,
    widenings: HashMap<h::SiteId, Ty>,
    /// The constructor each word several types own was chosen to be.
    chosen: HashMap<h::SiteId, Symbol>,
    bound_sites: HashMap<h::SiteId, BoundMember>,
    deferred_numerals: SiteMap<crate::typed::Numeral>,
    /// These conversions wait until the numeral's type is known.
    narrowed: Vec<crate::typed::Written>,
    unshown: HashMap<h::SiteId, String>,
    unsigned_members: HashMap<(Symbol, Symbol), Symbol>,
    visible_owners: HashSet<VisibleOwner>,
    builds: HashMap<h::SiteId, builders::Build>,
}

mod builders;
mod cause;
mod circular;
mod comparison;
mod component_bounds;
mod components;
mod declared;
mod effects;
mod elaborate;
mod environment;
mod equations;
mod failures;
mod joins;
mod parameter_counts;
mod pending;
mod precedence;
mod private_fields;
mod render;
mod ty;
mod unify;
mod unimported;

use cause::{Callee, Cause, Collection, TypedSpan};
use circular::Untyped;
use component_bounds::{ComponentUse, RequiredBound};
use components::{RequiredMembers, binary_member, components, names_used, unary_member};
use joins::{Join, JoinConstraint, JoinKind, PendingJoinInput};
use render::{TypeNames, TypePair, show, show_pair};

/// `ty` as a program writes it.
pub(crate) fn written(ty: Ty, symbols: &Symbols) -> String {
    show(ty, &TypeNames::new(symbols))
}
/// A definition's inferred type as a signature writes it, with its variables
/// named `a`, `b`, … in the order they appear and its bounds in a `where`.
#[must_use]
pub fn written_scheme(scheme: &InferredScheme, symbols: &Symbols) -> String {
    let mut names = TypeNames::new(symbols);
    let quantified: Vec<Ty> = scheme
        .variables
        .iter()
        .map(|variable| variable.to_type())
        .collect();
    let mut appearing = |ty: Ty| {
        appearance(ty, &quantified, &mut names.letters);
    };
    appearing(scheme.ty);
    for bound in &scheme.bounds {
        appearing(bound.owner);
        appearing(bound.ty);
    }
    let shown = show(scheme.ty, &names);
    let bounds: Vec<String> = scheme
        .bounds
        .iter()
        .map(|bound| {
            let owner = show(bound.owner, &names);
            let member = symbols.text(bound.member);
            format!("{owner}.{member} : {}", show(bound.ty, &names))
        })
        .collect();
    if bounds.is_empty() {
        shown
    } else {
        format!("{shown} where {}", bounds.join(", "))
    }
}

/// The quantified variables in `ty`, in the order a reader meets them.
fn appearance(ty: Ty, quantified: &[Ty], seen: &mut Vec<Ty>) {
    if quantified.contains(&ty) && !seen.contains(&ty) {
        seen.push(ty);
    }
    // A row's tail is written `*`, so it needs no letter.
    let tail = match ty.view() {
        View::Variants(_, tail) | View::Record(_, tail) => tail,
        _ => None,
    };
    for part in ty.parts() {
        if Some(part) != tail {
            appearance(part, quantified, seen);
        }
    }
}

use private_fields::FieldUse;
use unify::{Infer, Mismatch, Scheme, free_scheme, free_variables, substitute};
use unimported::SuspectTag;

/// Checks a program and elaborates it into typed HIR.
///
/// # Errors
/// Reports declaration, effect, type, arity, method or numeral errors.
pub fn type_check(
    program: n::Program,
    cx: &mut Context,
) -> Result<crate::typed::Program, Diagnostic> {
    type_check_after(program, cx, Environment::default(), &HashMap::default())
        .map(|inferred| inferred.program)
}

/// Later inference variables continue numbering after this environment's.
#[derive(Default, Serialize, Deserialize)]
pub(crate) struct Environment {
    infer: Infer,
    #[serde(serialize_with = "crate::sorted::map")]
    values: HashMap<Symbol, Scheme>,
    /// Generalization only needs to inspect open schemes for free variables.
    #[serde(serialize_with = "crate::sorted::set")]
    open: HashSet<Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    constructors: HashMap<Symbol, Scheme>,
    #[serde(serialize_with = "crate::sorted::map")]
    methods: HashMap<Symbol, Vec<MethodImpl>>,
    #[serde(serialize_with = "crate::sorted::map")]
    fields: HashMap<Symbol, Vec<FieldImpl>>,
    /// Each type that wraps a record, with its constructor, so an update can
    /// copy the fields of a wrapped record.
    #[serde(serialize_with = "crate::sorted::map")]
    record_wrappers: HashMap<Symbol, Symbol>,
    /// Each function whose written signature pairs two values of one
    /// shape, so a call with one record builds it a field at a time.
    #[serde(serialize_with = "crate::sorted::set")]
    pairings: HashSet<Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    bounds: HashMap<Symbol, Vec<Bound>>,
    #[serde(serialize_with = "crate::sorted::maps")]
    variable_names: HashMap<Symbol, HashMap<Symbol, u32>>,
    /// A partial signature constrains inference while leaving its holes open.
    #[serde(serialize_with = "crate::sorted::map")]
    partial: HashMap<Symbol, h::SignatureDecl>,
    /// A definition's site is its signature or first clause.
    #[serde(serialize_with = "crate::sorted::map")]
    defined: HashMap<Symbol, ModuleSite>,
}

impl std::fmt::Debug for Environment {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Environment")
            .field("values", &self.values.len())
            .field("constructors", &self.constructors.len())
            .field("methods", &self.methods.len())
            .field("fields", &self.fields.len())
            .finish_non_exhaustive()
    }
}

impl Environment {
    pub(crate) fn forget(&mut self, forgotten: &HashSet<Symbol>) {
        let kept = |name: &Symbol| !forgotten.contains(name);
        self.values.retain(|name, _| kept(name));
        self.open.retain(kept);
        for implementations in self.methods.values_mut() {
            implementations.retain(|method| kept(&method.target));
        }
        self.bounds.retain(|name, _| kept(name));
        self.pairings.retain(kept);
        self.variable_names.retain(|name, _| kept(name));
        self.partial.retain(|name, _| kept(name));
        self.defined.retain(|name, _| kept(name));
    }

    /// Snapshots store resolved types.
    pub(crate) fn close(&mut self) {
        let infer = &self.infer;
        let close = |scheme: &mut Scheme| scheme.ty = infer.resolve(scheme.ty);
        self.values.values_mut().for_each(close);
        self.constructors.values_mut().for_each(close);
        for method in self.methods.values_mut().flatten() {
            close(&mut method.scheme);
        }
        for field in self.fields.values_mut().flatten() {
            close(&mut field.scheme);
        }
        for bound in self.bounds.values_mut().flatten() {
            bound.owner = infer.resolve(bound.owner);
            bound.ty = infer.resolve(bound.ty);
        }
    }
}

pub(crate) struct Inferred {
    pub(crate) environment: Environment,
    pub(crate) program: crate::typed::Program,
    pub(crate) visible_constructors: HashMap<ModuleId, HashSet<Symbol>>,
}

pub(crate) fn type_check_after(
    mut program: n::Program,
    cx: &mut Context,
    environment: Environment,
    earlier: &HashMap<Symbol, n::Data>,
) -> Result<Inferred, Diagnostic> {
    cx.report(declared::check(&program, &cx.target, &cx.symbols))?;
    let dbg_shown = cx.host.as_ref().and_then(|host| host.dbg_shown);
    cx.report(effects::check(&program, &cx.symbols, dbg_shown))?;

    let checker = cx.report(Checker::declare_program(
        environment,
        &program,
        earlier,
        &cx.symbols,
        &cx.prelude,
        &cx.sites,
    ))?;
    let inferred = checker.infer().map_err(|errors| {
        errors.map(|error| {
            let text = cx.source(error.at.module).text();
            precedence::add_hint(error, &program, text)
        })
    });
    let (environment, facts) = cx.report(inferred)?;
    cx.warnings.keep_imports(&facts.visible_owners);
    let visible_constructors = std::mem::take(&mut program.visible_constructors);
    let program = elaborate::finish(program, facts, &cx.prelude, &mut cx.sites);
    Ok(Inferred {
        environment,
        program,
        visible_constructors,
    })
}

#[derive(Clone, Copy, Debug)]
struct UnsignedMethod {
    name: Symbol,
    owner: Symbol,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct MethodImpl {
    owner: Symbol,
    target: Symbol,
    scheme: Scheme,
    #[serde(rename = "bound")]
    source: MethodSource,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "bool", into = "bool")]
enum MethodSource {
    Definition,
    Bound,
}

impl From<bool> for MethodSource {
    fn from(bound: bool) -> Self {
        if bound { Self::Bound } else { Self::Definition }
    }
}

impl From<MethodSource> for bool {
    fn from(source: MethodSource) -> Self {
        source == MethodSource::Bound
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
struct Bound {
    owner: Ty,
    member: Symbol,
    ty: Ty,
    reach: Reach,
    through: Option<Symbol>,
    numeral: Option<NumeralOperation>,
    /// The source site lets later uses point back to the inferred bound.
    origin: Option<ModuleSite>,
}

/// The numeral syntax determines the operation, independent of names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum NumeralOperation {
    Natural,
    Decimal,
    Negation,
}

impl Bound {
    fn substituted(&self, replacements: &HashMap<u32, Ty>) -> Self {
        Self {
            owner: substitute(self.owner, replacements),
            member: self.member,
            ty: substitute(self.ty, replacements),
            reach: self.reach,
            through: self.through,
            numeral: self.numeral,
            origin: self.origin,
        }
    }
}

#[derive(Clone, Copy)]
enum Finish<'t> {
    /// The rest of the definition may still resolve pending requirements.
    Binding,
    /// Signed clauses must resolve every requirement with rigid variables.
    Signed,
    /// Pending requirements on generalized variables become bounds.
    Unsigned(&'t [Ty], &'t HashSet<Symbol>),
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct FieldImpl {
    owner: Symbol,
    scheme: Scheme,
}

#[derive(Clone, Debug)]
struct PendingMethod {
    /// A requirement inherited from another operation has no site of its own.
    site: Option<h::SiteId>,
    module: ModuleId,
    span: super::ast::Span,
    name: Symbol,
    receiver: Ty,
    arguments: Vec<Ty>,
    result: Ty,
    reach: Reach,
    resolved: bool,
    required_by: Option<Requirement>,
    parent_requirement: Option<usize>,
    numeral: Option<NumeralOperation>,
    origin: Option<ModuleSite>,
    /// The type whose block the read is written in, whose own fields a read
    /// of a value of no known type means.
    block: Option<Symbol>,
    /// The numeral's default explains why the receiver lacks a member.
    defaulted: Option<Defaulted>,
    places: Option<Places>,
    /// A missing `inspect` leaves an expectation operand unshown.
    shown: Option<usize>,
}

#[derive(Clone, Debug)]
struct Places {
    receiver: super::ast::Span,
    /// Operators have no explicit member name.
    member: Option<super::ast::Span>,
    arguments: Vec<super::ast::Span>,
}

#[derive(Clone)]
struct ClauseSignature {
    signature: crate::typed::Signature,
    bounds: Vec<InferredBound>,
}

struct BoundMember {
    owner: Ty,
    member: Symbol,
}

struct BoundSite {
    site: h::SiteId,
    binding: BoundMember,
}

struct TypedSite {
    site: h::SiteId,
    ty: Ty,
}

/// A value returned at `site` whose row has a body's rest: it is widened
/// to `expected` if that rest closes.
struct RestFlow {
    site: h::SiteId,
    module: ModuleId,
    span: super::ast::Span,
    actual: Ty,
    expected: Ty,
}

struct ClauseType {
    site: h::SiteId,
    ty: Ty,
    bounds: Vec<Bound>,
}

#[derive(Clone, Copy, Debug)]
struct ExpressionSite {
    site: h::SiteId,
    span: super::ast::Span,
}

struct ClauseExpectation<'a> {
    function: &'a Ty,
    join: Option<usize>,
}

struct ClauseJoin {
    join: usize,
    marks: Marks,
}

struct MethodName<'a> {
    receiver: &'a h::Expr,
    name: Symbol,
    member: Option<super::ast::Span>,
}

struct MethodCall {
    receiver: Ty,
    name: Symbol,
    arguments: Vec<Ty>,
    reach: Reach,
    places: Option<Places>,
}

#[derive(Clone, Copy)]
struct WrittenCall<'a> {
    site: h::SiteId,
    span: super::ast::Span,
    head: &'a h::Expr,
    arguments: &'a [h::Expr],
    argument_types: &'a [Ty],
}

struct SuppliedArguments<'a> {
    name: Option<&'a str>,
    argument_count: usize,
}

#[derive(Clone, Copy, Debug)]
struct Requirement {
    definition: Symbol,
    through: Option<Symbol>,
    /// See [`Checker::requirement_repeats`].
    repeats: usize,
}

#[derive(Clone, Copy, Debug)]
struct Defaulted {
    written: ModuleSite,
    ty: Ty,
}

struct CallbackCounts {
    argument_count: usize,
    parameter_count: usize,
}

fn callback_counts(expected_type: &Ty, given: &Ty) -> Option<CallbackCounts> {
    match (expected_type.view(), given.view()) {
        (View::Function(expected_parameters, _), View::Function(actual_parameters, _))
            if expected_parameters.len() != actual_parameters.len() =>
        {
            Some(CallbackCounts {
                argument_count: expected_parameters.len(),
                parameter_count: actual_parameters.len(),
            })
        }
        _ => None,
    }
}

fn miscounted_callback(
    module: ModuleId,
    span: super::ast::Span,
    CallbackCounts {
        argument_count,
        parameter_count,
    }: CallbackCounts,
) -> PassError {
    let names = ["a", "b", "c", "d", "e", "f"];
    let shape = names
        .iter()
        .take(argument_count)
        .copied()
        .collect::<Vec<_>>()
        .join(", ");
    let error = PassError::at(
        module,
        span,
        format!(
            "this callback takes {}, but the call passes {}",
            counted(parameter_count, "parameter"),
            counted(argument_count, "argument")
        ),
    );
    if argument_count == 0 || argument_count > names.len() {
        return error;
    }
    error.help(format!(
        "write a lambda with {}: `|{shape}| …`",
        counted(argument_count, "parameter")
    ))
}

enum CallMismatch {
    Defect(&'static str),
    /// Argument positions include the receiver first.
    Argument {
        at: usize,
        parameter: Ty,
        /// These exclude the receiver's.
        parameters: &'static [Ty],
        reason: Mismatch,
    },
    Result {
        returned: Ty,
        reason: Mismatch,
    },
    /// The member has no parameters, so it belongs to its type.
    TypeMember,
    Count {
        parameter_count: usize,
        missing: Vec<String>,
        extra: Vec<String>,
    },
}

/// How a bound's member is reached from its owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Reach {
    Called,
    /// A field read, `v.name`, which never calls a method.
    Bare,
    /// An associated member, named through its type.
    Type,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TagPosition {
    Expression,
    Pattern,
}

#[derive(Clone, Debug)]
struct PendingTag {
    module: ModuleId,
    span: super::ast::Span,
    dual: h::Dual,
    fields: Option<Vec<Ty>>,
    /// Only expression fields can widen because pattern fields flow outward.
    field_sites: Vec<ExpressionSite>,
    position: TagPosition,
    result: Ty,
    resolved: bool,
}

impl PendingTag {
    const fn at(&self) -> ModuleSite {
        ModuleSite {
            module: self.module,
            span: self.span,
        }
    }
}

/// A record update whose copied value's type is not known yet, as a
/// lambda's parameter is until the call it is passed to is checked. It
/// waits, since a record wrapper is updated through the record it holds.
#[derive(Clone, Debug)]
struct PendingUpdate {
    at: ModuleSite,
    /// The copied value as written, with the type it has.
    base: TypedSpan,
    fields: Vec<(Symbol, h::Expr)>,
    /// An open record of the fields as they are written.
    shape: Ty,
    /// The record the update builds.
    result: Ty,
    resolved: bool,
}

#[derive(Clone, Copy, Debug)]
struct PendingBare {
    module: ModuleId,
    span: super::ast::Span,
    label: Symbol,
    ty: Ty,
}

#[derive(Clone, Debug)]
struct PendingClosing {
    module: ModuleId,
    span: super::ast::Span,
    ty: Ty,
    rows: Vec<CoverageRow<h::Pattern>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Coverage {
    Unconditional,
    Guarded,
}

#[derive(Clone, Debug)]
struct CoverageRow<P> {
    pattern: P,
    coverage: Coverage,
}

impl CoverageRow<h::Pattern> {
    const fn for_guard<T>(pattern: h::Pattern, guard: Option<&T>) -> Self {
        let coverage = if guard.is_some() {
            Coverage::Guarded
        } else {
            Coverage::Unconditional
        };
        Self { pattern, coverage }
    }
}

#[derive(Clone, Copy, Debug)]
struct Marks {
    methods: usize,
    numerals: usize,
    tags: usize,
    updates: usize,
    closings: usize,
    function_inputs: usize,
    join_inputs: usize,
}

#[derive(Clone, Debug)]
struct FunctionInputs {
    module: ModuleId,
    span: super::ast::Span,
    ty: Ty,
    types: Vec<Ty>,
}

#[derive(Clone, Debug)]
struct PendingNumeral {
    /// Only expressions record literal elaboration.
    site: Option<h::SiteId>,
    module: ModuleId,
    span: super::ast::Span,
    magnitude: num_bigint::BigUint,
    sign: Sign,
    scale: Option<u32>,
    notation: Notation,
    ty: Ty,
    resolved: bool,
}

fn first_order(ty: &h::Type) -> bool {
    !matches!(ty, h::Type::Function(..)) && ty.children().into_iter().all(first_order)
}

const fn names_a_function(kind: &h::ExprKind) -> bool {
    matches!(
        kind,
        h::ExprKind::Local(_)
            | h::ExprKind::Global(_)
            | h::ExprKind::Constructor(_)
            | h::ExprKind::Tag(_)
            | h::ExprKind::Associated(..)
            | h::ExprKind::Dual(_)
            | h::ExprKind::Lambda(..)
    )
}

fn has_hole(ty: &h::Type) -> bool {
    *ty == h::Type::Hole || ty.children().into_iter().any(has_hole)
}

fn passable(ty: &h::Type) -> bool {
    match ty {
        h::Type::Function(parameters, _, result) => {
            !parameters.is_empty() && parameters.iter().all(passable) && first_order(result)
        }
        other => first_order(other),
    }
}

struct Checker<'a> {
    program: &'a n::Program,
    earlier: &'a HashMap<Symbol, n::Data>,
    symbols: &'a Symbols,
    prelude: &'a PreludeIds,
    sites: &'a h::Sites,
    env: Environment,
    untyped: Untyped,
    names: TypeNames<'a>,
    work: InferenceWork<'a>,
}

#[derive(Default)]
struct InferenceWork<'a> {
    pending_methods: Vec<PendingMethod>,
    resolving_requirement: Option<usize>,
    pending_numerals: Vec<PendingNumeral>,
    pending_tags: Vec<PendingTag>,
    pending_updates: Vec<PendingUpdate>,
    pending_bare: Vec<PendingBare>,
    suspect_tags: Vec<SuspectTag>,
    pending_closings: Vec<PendingClosing>,
    joins: Vec<Join>,
    pending_join_inputs: Vec<Option<PendingJoinInput>>,
    current: Vec<Bound>,
    bound_sites: Vec<BoundSite>,
    /// The innermost result join comes last, and a guard has none.
    return_joins: Vec<Option<usize>>,
    /// The signature of the definition being checked.
    signature: Option<&'a h::SignatureDecl>,
    /// The type whose block holds the definition being checked.
    block: Option<Symbol>,
    causes: HashMap<ModuleSite, Cause>,
    clause_marks: Option<Marks>,
    prefixes: HashMap<h::SiteId, precedence::Prefix>,
    expression_types: Vec<TypedSite>,
    function_inputs: Vec<FunctionInputs>,
    component_uses: Vec<ComponentUse>,
    clause_types: Vec<ClauseType>,
    widenings: Vec<TypedSite>,
    rest_flows: Vec<RestFlow>,
    /// Top-level values, which are monomorphic: their uses across the
    /// program decide what their numerals and members are.
    held: HashSet<Symbol>,
    /// Every top-level value, with the type its own body gives it.
    values: HashMap<Symbol, Ty>,
    /// Members left waiting on a held value's types, settled once every
    /// definition is checked.
    held_methods: Vec<usize>,
    /// Record builders, by the site of their call.
    builds: Vec<(h::SiteId, builders::Build)>,
    checked: Facts,
}

mod calls;
mod expressions;
mod inference;
mod patterns;
mod rows;

/// Unify a field or method call with `scheme`. A mismatch says which
/// argument does not fit, as what was wanted and what was given.
fn apply_signature(
    infer: &mut Infer,
    pending: &PendingMethod,
    scheme: &Scheme,
    names: &TypeNames<'_>,
) -> Result<HashMap<u32, Ty>, CallMismatch> {
    let unify::Instantiation {
        ty: instantiated,
        replacements,
    } = infer.instantiated(scheme);
    let View::Function(parameters, result) = instantiated.view() else {
        return Err(CallMismatch::Defect("a method's type is not a function"));
    };
    // A member reached through its type takes no receiver; its answer is a
    // value of that type.
    let through_type = pending.reach == Reach::Type;
    let receiver = usize::from(!through_type);
    if parameters.len() < receiver {
        return Err(CallMismatch::TypeMember);
    }
    if parameters.len() != pending.arguments.len() + receiver {
        // What it takes beyond what it is passed is shown as far as what it
        // is passed says, as its receiver says what `a` is.
        let argument_types: Vec<&Ty> = std::iter::once(&pending.receiver)
            .skip(usize::from(through_type))
            .chain(&pending.arguments)
            .collect();
        let missing = infer.probe(|trial| {
            for (argument, parameter) in argument_types.iter().zip(parameters.iter()) {
                let _ = trial.unify(**argument, parameter);
            }
            parameters
                .iter()
                .skip(argument_types.len())
                .map(|parameter| show(trial.resolve(parameter), names))
                .collect()
        });
        let extra = argument_types
            .iter()
            .skip(parameters.len())
            .map(|argument| show(infer.resolve(*argument), names))
            .collect();
        return Err(CallMismatch::Count {
            parameter_count: parameters.len() - receiver,
            missing,
            extra,
        });
    }
    let given: Vec<&Ty> = if through_type {
        pending.arguments.iter().collect()
    } else {
        std::iter::once(&pending.receiver)
            .chain(&pending.arguments)
            .collect()
    };
    for (at, (argument, parameter)) in given.into_iter().zip(parameters.iter()).enumerate() {
        let at = at + usize::from(through_type);
        infer
            .unify(argument, parameter)
            .map_err(|reason| CallMismatch::Argument {
                at,
                parameter: *parameter,
                parameters: &parameters[usize::from(!through_type)..],
                reason,
            })?;
    }
    infer
        .unify(pending.result, result)
        .map_err(|reason| CallMismatch::Result {
            returned: result,
            reason,
        })?;
    Ok(replacements)
}

fn collect_pattern_locals(pattern: &h::Pattern, output: &mut Vec<h::LocalId>) {
    match pattern {
        h::Pattern::Bind(local) => output.push(*local),
        h::Pattern::As(local, inner) => {
            output.push(*local);
            collect_pattern_locals(inner, output);
        }
        // Every alternative binds the same locals.
        h::Pattern::Or(alternatives) => collect_pattern_locals(&alternatives[0], output),
        _ => {
            for part in pattern.parts() {
                collect_pattern_locals(part, output);
            }
        }
    }
}

/// The test a pattern makes that only a clause can, `range`, `string` or
/// `list's end`, wherever in it one is.
fn test_in(pattern: &h::Pattern) -> Option<&'static str> {
    match pattern {
        h::Pattern::Range(..) => Some("range"),
        h::Pattern::String(_) => Some("string"),
        h::Pattern::Ending(..) => Some("list's end"),
        _ => pattern.parts().find_map(test_in),
    }
}

fn component_name_set(monotypes: &HashMap<Symbol, Ty>) -> HashSet<Symbol> {
    monotypes.keys().copied().collect()
}

/// A call of `name` passed `handed` arguments, where those `missing`,
/// of these types, are wanted too: its argument list, where it is written,
/// says which, and the help writes the call with them, as rustc does.
fn missing_arguments(
    error: PassError,
    module: ModuleId,
    parenthesized: Option<super::ast::Span>,
    SuppliedArguments {
        name,
        argument_count,
    }: SuppliedArguments<'_>,
    missing: &[String],
) -> PassError {
    let types: Vec<String> = missing.iter().map(|ty| format!("`{ty}`")).collect();
    let label = match &types[..] {
        [one] => format!("an argument of type {one} is missing"),
        [init @ .., last] => format!(
            "{} arguments of types {} and {last} are missing",
            missing.len(),
            init.join(", ")
        ),
        [] => unreachable!("an argument is missing"),
    };
    let error = match parenthesized {
        Some(span) => error.also(module, span, label),
        None => error.label(label),
    };
    let Some(name) = name else {
        return error;
    };
    let written: Vec<String> = (argument_count > 0)
        .then(|| "…".to_owned())
        .into_iter()
        .chain(missing.iter().map(|ty| format!("/* {ty} */")))
        .collect();
    let them = if missing.len() == 1 {
        "the argument"
    } else {
        "the arguments"
    };
    error.help(format!("provide {them}: `{name}({})`", written.join(", ")))
}

/// A call passed arguments beyond those it takes, these at their places
/// and of their types: each is pointed at.
pub(crate) fn extra_arguments(
    error: PassError,
    module: ModuleId,
    extra: &[(super::ast::Span, String)],
) -> PassError {
    let error = extra.iter().fold(error, |error, (span, ty)| {
        // A type not yet known, as a numeral's, says nothing.
        let label = if ty == "_" {
            "unexpected argument".to_owned()
        } else {
            format!("unexpected argument of type `{ty}`")
        };
        error.also(module, *span, label)
    });
    error.help(if extra.len() == 1 {
        "remove the extra argument"
    } else {
        "remove the extra arguments"
    })
}

fn miscounted_fields(
    constructor: &str,
    expected: usize,
    written: usize,
    position: TagPosition,
) -> Unplaced {
    let error = Unplaced::from(format!(
        "constructor `{constructor}` takes {}, but {} given",
        counted(expected, "field"),
        given(written)
    ));
    match (position, expected) {
        (TagPosition::Expression, _) => error,
        (TagPosition::Pattern, 0) => error.help(format!("remove the parentheses: `{constructor}`")),
        (TagPosition::Pattern, _) => error.help(format!(
            "write a pattern for each field: `{constructor}({})`",
            vec!["_"; expected].join(", ")
        )),
    }
}

#[cfg(test)]
mod tests;
