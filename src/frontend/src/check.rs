//! [`type_check`] infers the type of every definition and finds the method that
//! each call uses.
//!
//! Inference is Algorithm W. Definitions without a signature that may call each
//! other are inferred together, and each has a single type until the whole
//! group is checked.
//!
//! The tags of a variant type and the fields of a record form a row, and rows
//! are unified by Rémy's method. While a body is checked, a row in the result
//! of its signature is closed, so the body can only return what is written
//! there. A caller may ask for a wider row. Specialization then builds each
//! returned value in the caller's row, or widens it.
//!
//! When a member is required by a structural `where` bound, specialization
//! chooses the method.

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
use super::diagnostic::{Diagnostic, PassError};
use super::hir as h;
use super::{ModuleId, Symbol, Symbols};
use crate::declarations as n;
use crate::diagnostic::ModuleSite;
use faun_diagnostics::PassErrors;
use faun_diagnostics::methods::MemberKind;
use faun_diagnostics::operators::Prefix;

pub(crate) use equations::{Equations, Instance};
pub use ty::{Ty, TypeVariable, View};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferredScheme {
    pub variables: Vec<TypeVariable>,
    pub ty: Ty,
    pub bounds: Vec<InferredBound>,
}

/// The first parameter of a method's type is its receiver.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferredBound {
    pub owner: Ty,
    pub member: Symbol,
    pub ty: Ty,
    pub reach: Reach,
    pub numeral: Option<NumeralOperation>,
}

const LEAVING_GUARD: &str = "a guard returns early";
const UNDECLARED_CONSTRUCTOR: &str = "a constructor has no declared type";

/// A map from sites to values. The IDs of sites are dense, so a vector is
/// enough and no hash table is needed.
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

// What inference found at each site and for each definition.
// `elaborate::finish` copies it into the typed HIR, so that later passes don't
// need these tables.
#[derive(Default)]
struct Facts {
    values: HashMap<Symbol, InferredScheme>,
    expressions: SiteMap<Ty>,
    clauses: HashMap<h::SiteId, ClauseSignature>,
    literals: SiteMap<LiteralExpr>,
    methods: HashMap<h::SiteId, Symbol>,
    projections: HashMap<h::SiteId, Symbol>,
    bound_sites: HashMap<h::SiteId, BoundMember>,
    deferred_numerals: SiteMap<crate::typed::Numeral>,
    /// Numerals to evaluate with their type's `from_nat` once that function has
    /// been checked.
    narrowed: Vec<crate::typed::Written>,
    deciding_uses: HashMap<Symbol, ModuleSite>,
    unsigned_members: HashMap<(Symbol, Symbol), Symbol>,
    visible_owners: HashSet<VisibleOwner>,
}

mod builders;
mod cause;
mod circular;
mod comparison;
mod component_bounds;
mod components;
mod conversions;
mod declared;
mod effects;
mod elaborate;
mod environment;
mod equations;
mod failures;
mod joins;
mod labels;
mod parameter_counts;
mod pending;
mod precedence;
mod private_fields;
mod render;
mod survey;
mod ty;
mod unify;
mod unimported;
mod written;

use cause::{Callee, Cause, TypedSpan};
use circular::Untyped;
use component_bounds::{ComponentUse, RequiredBound};
use components::{RequiredMembers, binary_member, components, names_used, unary_member};
use joins::{Join, JoinConstraint, JoinKind, PendingJoinInput};
pub(crate) use labels::Labels;
use render::{TypeNames, TypePair, show, show_mismatch, show_pair};
use survey::Survey;
pub use survey::{Member, Surveyed};
pub(crate) use survey::{Selected, survey};

/// Returns `ty` as Faun code, such as `List(Nat)`.
pub(crate) fn written(ty: Ty, symbols: &Symbols) -> String {
    show(ty, &TypeNames::new(symbols))
}
/// Returns a definition's inferred type as a signature would write it.
///
/// The type variables are named `a`, `b` and so on in the order they appear,
/// and any bounds follow in a `where`.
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
        format!("{shown} where {}", bounds.join(" & "))
    }
}

/// Adds the quantified variables in `ty` to `seen`, in the order they are
/// printed.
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
use unify::{Infer, Mismatch, Scheme, free_scheme, free_variables, replaced, substitute};
use unimported::{SuspectTag, SuspectWord};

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

/// What is known about the definitions that have been checked. Checking more
/// definitions can continue from here, and numbers its new inference variables
/// after these.
#[derive(Default, Serialize, Deserialize)]
pub(crate) struct Environment {
    infer: Infer,
    #[serde(serialize_with = "crate::sorted::map")]
    values: HashMap<Symbol, Scheme>,
    /// The values whose types have free variables. Generalization only has to
    /// look at these to find the variables it can't quantify.
    #[serde(serialize_with = "crate::sorted::set")]
    open: HashSet<Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    constructors: HashMap<Symbol, Scheme>,
    #[serde(serialize_with = "crate::sorted::map")]
    methods: HashMap<Symbol, Vec<MethodImpl>>,
    #[serde(serialize_with = "crate::sorted::map")]
    fields: HashMap<Symbol, Vec<FieldImpl>>,
    /// For each type that wraps a record, its constructor. An update uses it to
    /// copy the fields of a wrapped record.
    #[serde(serialize_with = "crate::sorted::map")]
    record_wrappers: HashMap<Symbol, Symbol>,
    #[serde(serialize_with = "crate::sorted::map")]
    bounds: HashMap<Symbol, Vec<Bound>>,
    #[serde(serialize_with = "crate::sorted::maps")]
    variable_names: HashMap<Symbol, HashMap<Symbol, u32>>,
    /// The signatures that contain a `_`. They constrain inference, which finds
    /// the type for each `_`.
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
        self.variable_names.retain(|name, _| kept(name));
        self.partial.retain(|name, _| kept(name));
        self.defined.retain(|name, _| kept(name));
    }

    /// The types of a constructor's fields in its declared type at `arguments`.
    pub(crate) fn field_types(&self, constructor: Symbol, arguments: &[Ty]) -> Vec<Ty> {
        let View::Function(fields, result) = self.constructors[&constructor].ty.view() else {
            return Vec::new();
        };
        let View::Named(_, parameters) = result.view() else {
            unreachable!("a constructor returns its declared type")
        };
        let argument = |leaf| {
            let at = parameters.iter().position(|parameter| *parameter == leaf)?;
            Some(arguments[at])
        };
        fields
            .iter()
            .map(|field| replaced(field, &argument))
            .collect()
    }

    /// Replaces every type by its resolved form, because a snapshot doesn't
    /// store what inference variables are bound to.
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

    let (checker, errors) = Checker::declare_program(environment, &program, earlier, cx);
    cx.report(errors.finish())?;
    cx.report(checker.validate_literal_protocols(&program))?;
    let inferred = checker.infer().map_err(|errors| {
        errors.map(|error| {
            let text = cx.source(error.at.module).text();
            precedence::add_hint(error, &program, text)
        })
    });
    let (environment, facts) = cx.report(inferred)?;
    cx.warnings.keep_imports(&facts.visible_owners);
    let visible_constructors = std::mem::take(&mut program.visible_constructors);
    let program = elaborate::finish(program, facts, cx);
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
    /// The place that led to an inferred bound, so that an error in a later use
    /// can point to it.
    origin: Option<ModuleSite>,
}

/// What a numeral requires of its type: `5` is natural, `1.5` is a decimal, and
/// `-5` needs a negation. This comes from the syntax, whatever the type's
/// methods are called.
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
    /// Each clause of a signed definition must resolve all its requirements,
    /// with the signature's type variables held rigid.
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
    /// The type whose block contains this read. If the receiver's type is
    /// unknown, `value.name` is taken to read this type's own field `name`.
    block: Option<Symbol>,
    /// Set if the receiver got its type from a numeral's default, so that an
    /// error about a missing member can say so.
    defaulted: Option<Defaulted>,
    places: Option<Places>,
}

impl PendingMethod {
    const fn at(&self) -> ModuleSite {
        ModuleSite {
            module: self.module,
            span: self.span,
        }
    }

    /// Whether the program writes the member's name. It does not write the name
    /// of the method that an operator calls.
    fn names_member(&self) -> bool {
        let places = self.places.as_ref();
        self.reach == Reach::Bare || places.is_some_and(|places| places.member.is_some())
    }

    fn member_kind(&self) -> MemberKind {
        match self.reach {
            Reach::Bare => MemberKind::Field,
            Reach::Type if self.names_member() => MemberKind::Member,
            Reach::Called | Reach::Type => MemberKind::Method,
        }
    }

    /// The module whose code uses the member. For a bound, this is the module of
    /// the definition that has the bound, and not the module that calls it.
    fn reader(&self) -> ModuleId {
        self.origin.map_or(self.module, |origin| origin.module)
    }
}

#[derive(Clone, Debug)]
struct Places {
    receiver: super::ast::Span,
    /// Operators have no explicit member name.
    member: Option<super::ast::Span>,
    same_operands: bool,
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
    span: super::ast::Span,
    head: &'a h::Expr,
    arguments: &'a [h::Expr],
    argument_types: &'a [Ty],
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

enum CallMismatch {
    Defect(&'static str),
    /// `at` counts the receiver as position 0.
    Argument {
        at: usize,
        parameter: Ty,
        /// The parameters after the receiver.
        parameters: &'static [Ty],
        reason: Mismatch,
    },
    Result {
        returned: Ty,
        reason: Mismatch,
    },
    /// The member has no parameter for a receiver, so it's reached through its
    /// type.
    TypeMember,
    Count {
        parameter_count: usize,
        missing: Vec<String>,
        extra: Vec<String>,
    },
}

/// The way that code reaches a bound's member.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Reach {
    Called,
    /// A field read, `v.name`, which never calls a method.
    Bare,
    /// A member reached through its type, such as `a.zero`.
    Type,
}

/// An update such as `{count: 1, *fields}` where the type of `fields` isn't
/// known yet. For example, `fields` may be a lambda's parameter while the call
/// that takes the lambda is being checked.
///
/// The update waits for the type, because a type that wraps a record can only
/// be copied inside its own constructor.
#[derive(Clone, Debug)]
struct PendingUpdate {
    at: ModuleSite,
    /// The place of the copied value in the source, and its type.
    base: TypedSpan,
    /// The constructor whose only argument is this update. The update may copy
    /// a value that this constructor built.
    constructor: Option<Symbol>,
    fields: Vec<(Symbol, h::Expr)>,
    /// An open record of the fields that the update writes.
    shape: Ty,
    result: Ty,
    resolved: bool,
}

#[derive(Clone, Copy, Debug)]
struct PendingBare {
    module: ModuleId,
    span: super::ast::Span,
    label: Symbol,
    identity: Option<Ty>,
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
    updates: usize,
    closings: usize,
    function_inputs: usize,
    join_inputs: usize,
}

#[derive(Clone, Debug)]
struct HeldUse {
    value: Symbol,
    at: ModuleSite,
    unknown: Vec<u32>,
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
    /// Absent for a numeral that isn't an expression, such as one in a pattern.
    /// Only expressions have their literals recorded.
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
    cx: &'a Context,
    symbols: &'a Symbols,
    prelude: &'a PreludeIds,
    sites: &'a h::Sites,
    /// The modules of the package that is being checked.
    package: &'a [ModuleId],
    env: Environment,
    untyped: Untyped,
    names: TypeNames<'a>,
    work: InferenceWork<'a>,
    /// Present only in a survey, which carries on after an error.
    survey: Option<Survey>,
}

#[derive(Default)]
struct InferenceWork<'a> {
    pending_methods: Vec<PendingMethod>,
    resolving_requirement: Option<usize>,
    pending_numerals: Vec<PendingNumeral>,
    /// The lengths of `pending_methods` and `pending_numerals` when the current
    /// component began. Later entries belong to the component.
    component_methods: usize,
    component_numerals: usize,
    /// Numerals of earlier components that are still unresolved, because later
    /// uses of a top-level value may decide their types.
    held_numerals: Vec<usize>,
    pending_updates: Vec<PendingUpdate>,
    /// The updates that are the only argument of a constructor, with that
    /// constructor.
    constructed_updates: HashMap<h::SiteId, Symbol>,
    pending_bare: Vec<PendingBare>,
    suspect_tags: Vec<SuspectTag>,
    suspect_words: Vec<SuspectWord>,
    pending_closings: Vec<PendingClosing>,
    joins: Vec<Join>,
    pending_join_inputs: Vec<Option<PendingJoinInput>>,
    current: Vec<Bound>,
    bound_sites: Vec<BoundSite>,
    /// The result joins of the enclosing functions, innermost last. A guard has
    /// `None`, because it can't return early.
    return_joins: Vec<Option<usize>>,
    /// The signature of the definition being checked.
    signature: Option<&'a h::SignatureDecl>,
    /// The type whose block contains the definition being checked.
    block: Option<Symbol>,
    causes: HashMap<ModuleSite, Cause>,
    clause_marks: Option<Marks>,
    prefixes: HashMap<h::SiteId, Prefix>,
    expression_types: Vec<TypedSite>,
    function_inputs: Vec<FunctionInputs>,
    component_uses: Vec<ComponentUse>,
    clause_types: Vec<ClauseType>,
    /// The type of the signed definition being checked, with the rows in its
    /// result open to callers. The body is checked against closed rows.
    opened: Option<Ty>,
    /// The top-level values without a signature. They aren't generic, so their
    /// uses across the whole program decide the types of their numerals and
    /// members.
    held: HashSet<Symbol>,
    /// The type variables that were still unknown in each held value when the
    /// last component ended.
    undecided: HashMap<Symbol, Vec<u32>>,
    /// The uses of held values in this component that were checked while part
    /// of the value's type was unknown.
    held_uses: Vec<HeldUse>,
    /// The type that each held value gets from its own body.
    values: HashMap<Symbol, Ty>,
    /// Members whose types depend on a held value. They are settled once every
    /// definition is checked.
    held_methods: Vec<usize>,
    /// The rigid variable for each `*` in a signature that also has a `_`. They
    /// are quantified when the component is generalized.
    partial_rests: HashSet<u32>,
    checked: Facts,
}

mod calls;
mod expressions;
mod inference;
mod patterns;
mod rows;

/// Unifies the use of a field or method with `scheme`. If an argument doesn't
/// fit, the error has its position and the type that was wanted.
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
    // A member reached through its type has no receiver, so every parameter is
    // an argument.
    let through_type = pending.reach == Reach::Type;
    let receiver = usize::from(!through_type);
    if parameters.len() < receiver {
        return Err(CallMismatch::TypeMember);
    }
    if parameters.len() != pending.arguments.len() + receiver {
        // Show the types of the missing parameters. Unify the given arguments
        // first, on trial, so that a parameter of type `a` is shown as what the
        // receiver says `a` is.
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

fn component_name_set(monotypes: &HashMap<Symbol, Ty>) -> HashSet<Symbol> {
    monotypes.keys().copied().collect()
}

#[cfg(test)]
mod tests;
