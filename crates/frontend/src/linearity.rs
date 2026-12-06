//! Check that each resource is consumed exactly once.
//!
//! A target routine marks the type of its consumed argument as a resource, such
//! as an open file. Types containing resources carry them too. Record fields
//! are tracked separately. Calls and returns transfer ownership, and `?`
//! performs no implicit cleanup.
//!
//! Infer parameter contracts over the first-order call graph. Every returning
//! path must agree on whether it lends or takes each parameter. A path ending
//! at a call returning `[]` must consume its own resources but does not
//! constrain the joining paths.
//!
//! A successful pattern can move resources into bindings. A failed match
//! restores the scrutinee and can rule out resources held only by the tested
//! case.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::RefCell;

use crate::context::Context;
use crate::diagnostic::{Diagnostic, ModuleSite as Place, SiteLabel};
use crate::first_order::{self as d, ExprKind};
use crate::hir::LocalId;
use crate::platform::Platform;
use crate::specialize::{Connective, FunctionKey, Pattern, Type, TypeKind, surface_type};
use crate::{Symbol, Symbols};

mod shapes;

/// Check resource use across the program.
///
/// # Errors
/// Returns the first dropped, duplicated, or unconsumed resource at its source
/// site.
pub(crate) fn check(
    program: &d::Program,
    declared: &crate::typed::Program,
    cx: &Context,
    platform: &Platform,
) -> Result<(), Diagnostic> {
    let facts = Facts::of(program, declared, cx, platform);
    if facts.resources.is_empty() {
        return Ok(());
    }
    let settled = settle(&facts);
    for at in 0..program.functions.len() {
        let mut found = Vec::new();
        facts.walk(at, &settled, Some(&mut found));
        if let Some(first) = found.into_iter().next() {
            return Err(facts.diagnostic(first));
        }
    }
    Ok(())
}

/// Join each round's information with the previous contracts. The finite
/// lattice guarantees a fixed point.
fn settle(facts: &Facts<'_>) -> Vec<Vec<Contract>> {
    let mut contracts = facts.given();
    loop {
        let learned: Vec<Vec<Contract>> = facts
            .contracts(&contracts)
            .into_iter()
            .zip(&contracts)
            .map(|(learned, known)| {
                learned
                    .into_iter()
                    .zip(known)
                    .map(|(learned, known)| known.and(learned))
                    .collect()
            })
            .collect();
        if learned == contracts {
            break;
        }
        contracts = learned;
    }
    contracts
        .into_iter()
        .map(|each| {
            each.into_iter()
                .map(|contract| match contract {
                    Contract::Unknown => Contract::Lent,
                    known => known,
                })
                .collect()
        })
        .collect()
}

/// Include resource declarations even when no call reaches them.
fn resources(
    declared: &crate::typed::Program,
    symbols: &Symbols,
    platform: &Platform,
) -> HashSet<Symbol> {
    declared
        .functions
        .iter()
        .filter_map(|function| {
            let crate::typed::Definition::External(provider) = function.definition else {
                return None;
            };
            let routine = platform.routine(symbols.text(provider))?;
            let crate::check::View::Function(parameters, _) = function.scheme.ty.view() else {
                unreachable!("every definition has a function scheme")
            };
            match parameters.first().map(|ty| ty.view()) {
                Some(crate::check::View::Named(resource, _))
                    if routine.effect == crate::platform::ResourceEffect::Consume =>
                {
                    Some(resource)
                }
                _ => None,
            }
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Contract {
    /// Every observed path delegates ownership to an unresolved callee or
    /// carries no resource.
    Unknown,
    /// The caller retains ownership.
    Lent,
    /// The function consumes or returns the resource.
    Taken,
    /// Returning paths disagree on ownership.
    Disagrees,
}

impl Contract {
    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, other) | (other, Self::Unknown) => other,
            (same, other) if same == other => same,
            _ => Self::Disagrees,
        }
    }
}

struct Facts<'a> {
    program: &'a d::Program,
    cx: &'a Context,
    resources: HashSet<Symbol>,
    functions: HashMap<&'a FunctionKey, usize>,
    constructors: HashMap<Symbol, (Symbol, Vec<crate::hir::Type>)>,
    /// The consumed parameter of each target routine.
    uses_up: Vec<Option<usize>>,
    carries: RefCell<HashMap<Type, bool>>,
    list_nil: Symbol,
    list_cons: Symbol,
}

impl<'a> Facts<'a> {
    fn of(
        program: &'a d::Program,
        declared: &crate::typed::Program,
        cx: &'a Context,
        platform: &Platform,
    ) -> Self {
        let prelude = &cx.prelude;
        let uses_up = program
            .functions
            .iter()
            .map(|function| {
                let d::Definition::External(provider) = function.definition else {
                    return None;
                };
                let routine = platform.routine(cx.symbols.text(provider))?;
                (routine.effect == crate::platform::ResourceEffect::Consume).then_some(0)
            })
            .collect();
        let mut constructors = HashMap::default();
        for (owner, data) in &program.data {
            for constructor in &data.constructors {
                constructors.insert(constructor.name, (*owner, constructor.fields.clone()));
            }
            if let Some(wrapper) = &data.wrapper {
                constructors.insert(wrapper.constructor, (*owner, vec![wrapper.field.clone()]));
            }
        }
        Self {
            program,
            cx,
            resources: resources(declared, &cx.symbols, platform),
            functions: program
                .functions
                .iter()
                .enumerate()
                .map(|(at, function)| (&function.key, at))
                .collect(),
            constructors,
            uses_up,
            carries: RefCell::default(),
            list_nil: prelude.list_nil,
            list_cons: prelude.list_cons,
        }
    }

    fn given(&self) -> Vec<Vec<Contract>> {
        self.program
            .functions
            .iter()
            .zip(&self.uses_up)
            .map(|(function, uses_up)| {
                let count = function.key.signature.parameters.len();
                (0..count)
                    .map(|at| match (&function.definition, uses_up) {
                        (d::Definition::External(_), Some(taken)) if *taken == at => {
                            Contract::Taken
                        }
                        (d::Definition::External(_), _) => Contract::Lent,
                        (d::Definition::Body(_), _) => Contract::Unknown,
                    })
                    .collect()
            })
            .collect()
    }

    fn contracts(&self, known: &[Vec<Contract>]) -> Vec<Vec<Contract>> {
        (0..self.program.functions.len())
            .map(|at| {
                let function = &self.program.functions[at];
                let takes_any = function
                    .key
                    .signature
                    .parameters
                    .iter()
                    .any(|p| self.carries(*p));
                if matches!(function.definition, d::Definition::External(_)) || !takes_any {
                    known[at].clone()
                } else {
                    self.walk(at, known, None)
                }
            })
            .collect()
    }

    fn walk(
        &self,
        at: usize,
        known: &[Vec<Contract>],
        mut found: Option<&mut Vec<ResourceError>>,
    ) -> Vec<Contract> {
        let function = &self.program.functions[at];
        let d::Definition::Body(clauses) = &function.definition else {
            return known[at].clone();
        };
        let parameters = &function.key.signature.parameters;
        let mut contracts = vec![Contract::Unknown; parameters.len()];
        let mut paths: Vec<Path> = Vec::new();
        for clause in clauses {
            let mut walk = Walk::new(self, known, at, place(result_expr(&clause.body.result)));
            walk.clause(clause, parameters);
            paths.append(&mut walk.paths);
            if let Some(found) = found.as_deref_mut() {
                found.append(&mut walk.errors);
            }
        }
        for path in &paths {
            for (parameter, contract) in contracts.iter_mut().enumerate() {
                *contract = contract.and(path.contract(parameter));
            }
        }
        if let Some(found) = found {
            for (parameter, contract) in contracts.iter().enumerate() {
                if *contract == Contract::Disagrees {
                    found.push(self.disagreement(at, parameter, &paths));
                }
            }
        }
        contracts
    }

    fn disagreement(&self, function: usize, parameter: usize, paths: &[Path]) -> ResourceError {
        // Prefer a path that consumes only part of the parameter.
        let partly = paths.iter().find(|path| path.partly.contains(&parameter));
        let paths = partly.map_or(paths, std::slice::from_ref);
        let taken = paths.iter().find_map(|path| {
            path.taken
                .iter()
                .find(|entry| entry.parameter == parameter)
                .map(|entry| entry.site)
        });
        let kept = paths
            .iter()
            .find_map(|path| path.kept.contains(&parameter).then_some(path.end));
        let name = self.name(function);
        let resource = self.program.functions[function]
            .key
            .signature
            .parameters
            .get(parameter)
            .and_then(|ty| self.resource_in(*ty));
        let resource = self.called(resource, "resource");
        let label = if taken.is_some() {
            "consumed here".to_owned()
        } else {
            "not consumed here".to_owned()
        };
        let kind = if partly.is_some() {
            Disagreement::PartialParameter
        } else {
            Disagreement::BetweenPaths
        };
        let Advice { message, help } = disagreeing(name, &resource, parameter, kind);
        ResourceError {
            at: taken.or_else(|| kept.map(|end| end.site)),
            message,
            label,
            also: kept
                .filter(|_| taken.is_some())
                .map(|end| end.unconsumed(name)),
            help: Some(help.to_owned()),
        }
    }

    fn is_resource(&self, ty: Type) -> bool {
        matches!(ty.kind(), TypeKind::Named(name, _) if self.resources.contains(name))
    }

    /// Search transitively through fields. A cycle alone proves nothing, and a
    /// failed search can cache every visited type as resource-free.
    fn carries(&self, ty: Type) -> bool {
        if let Some(&known) = self.carries.borrow().get(&ty) {
            return known;
        }
        let mut waiting = vec![ty];
        let mut seen = HashSet::default();
        let mut found = false;
        while let Some(next) = waiting.pop() {
            if let Some(&known) = self.carries.borrow().get(&next) {
                found |= known;
                if found {
                    break;
                }
                continue;
            }
            if !seen.insert(next) {
                continue;
            }
            match next.kind() {
                TypeKind::Named(name, _) if self.resources.contains(name) => {
                    found = true;
                    break;
                }
                TypeKind::Named(..) => waiting.extend(self.fields_of_every(next)),
                TypeKind::Function(..) => {}
                TypeKind::Variants(tags) => {
                    waiting.extend(tags.iter().flat_map(|(_, fields)| fields.iter().copied()));
                }
                TypeKind::Record(fields) => waiting.extend(fields.iter().map(|(_, f)| *f)),
                TypeKind::Tuple(members) => waiting.extend(members.iter().copied()),
            }
        }
        let mut known = self.carries.borrow_mut();
        if found {
            known.insert(ty, true);
        } else {
            known.extend(seen.into_iter().map(|each| (each, false)));
        }
        found
    }

    fn fields_of_every(&self, ty: Type) -> Vec<Type> {
        let TypeKind::Named(name, _) = ty.kind() else {
            return Vec::new();
        };
        let Some(data) = self.program.data.get(name) else {
            return Vec::new();
        };
        data.constructors
            .iter()
            .map(|each| each.name)
            .chain(data.wrapper.as_ref().map(|wrapper| wrapper.constructor))
            .flat_map(|constructor| self.fields(constructor, ty).unwrap_or_default())
            .collect()
    }

    /// Pair each subpattern with the corresponding field or list part type.
    fn parts<'p>(&self, pattern: &'p Pattern, ty: Type) -> Vec<TypedPart<'p>> {
        match (pattern, ty.kind()) {
            (Pattern::Constructor(constructor, patterns), _) => patterns
                .iter()
                .zip(self.fields(*constructor, ty).unwrap_or_default())
                .map(|(pattern, ty)| TypedPart { pattern, ty })
                .collect(),
            (Pattern::Product(patterns), TypeKind::Tuple(members)) => patterns
                .iter()
                .zip(members.iter().copied())
                .map(|(pattern, ty)| TypedPart { pattern, ty })
                .collect(),
            (Pattern::List(elements, rest), TypeKind::Named(_, arguments)) => {
                let element = arguments.first().copied();
                elements
                    .iter()
                    .filter_map(|pattern| {
                        Some(TypedPart {
                            pattern,
                            ty: element?,
                        })
                    })
                    .chain(rest.as_deref().map(|pattern| TypedPart { pattern, ty }))
                    .collect()
            }
            (Pattern::Split(split), TypeKind::Named(_, arguments)) => {
                let element = arguments.first().copied();
                std::iter::once(TypedPart {
                    pattern: &split.front,
                    ty,
                })
                .chain(split.last.iter().filter_map(|pattern| {
                    Some(TypedPart {
                        pattern,
                        ty: element?,
                    })
                }))
                .collect()
            }
            _ => Vec::new(),
        }
    }

    fn record_fields(&self, ty: Type) -> Option<Vec<(Symbol, Type)>> {
        match ty.kind() {
            TypeKind::Record(fields) => Some(fields.clone()),
            TypeKind::Named(name, _) if !self.resources.contains(name) => {
                let wrapper = self.program.data.get(name)?.wrapper.as_ref()?;
                match self.fields(wrapper.constructor, ty)?.as_slice() {
                    [field] => match field.kind() {
                        TypeKind::Record(fields) => Some(fields.clone()),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn others_carry(&self, ty: Type, field: Symbol) -> bool {
        self.record_fields(ty).is_some_and(|fields| {
            fields
                .iter()
                .any(|(each, ty)| *each != field && self.carries(*ty))
        })
    }

    fn constructors_of(&self, ty: Type) -> Option<Vec<Symbol>> {
        match ty.kind() {
            TypeKind::Variants(tags) => Some(tags.iter().map(|(tag, _)| *tag).collect()),
            TypeKind::Named(name, _) if !self.resources.contains(name) => {
                let data = self.program.data.get(name)?;
                Some(
                    data.constructors
                        .iter()
                        .map(|each| each.name)
                        .chain(data.wrapper.as_ref().map(|wrapper| wrapper.constructor))
                        .collect(),
                )
            }
            _ => None,
        }
    }

    fn fields(&self, constructor: Symbol, ty: Type) -> Option<Vec<Type>> {
        match ty.kind() {
            TypeKind::Variants(tags) => tags
                .iter()
                .find(|(tag, _)| *tag == constructor)
                .map(|(_, fields)| fields.clone()),
            TypeKind::Named(name, arguments) => {
                let (owner, fields) = self.constructors.get(&constructor)?;
                let data = self.program.data.get(name).filter(|_| owner == name)?;
                let variables: HashMap<_, _> = data
                    .parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied())
                    .collect();
                fields
                    .iter()
                    .map(|field| surface_type(field, &variables, &self.cx.symbols).ok())
                    .collect()
            }
            _ => None,
        }
    }

    fn name(&self, function: usize) -> &str {
        self.spelled(self.program.functions[function].key.name)
    }

    fn spelled(&self, name: Symbol) -> &str {
        self.cx.symbols.spelling(name)
    }

    fn called(&self, resource: Option<Symbol>, otherwise: &str) -> String {
        resource.map_or_else(
            || otherwise.to_owned(),
            |resource| format!("`{}`", self.spelled(resource)),
        )
    }

    fn resource_in(&self, ty: Type) -> Option<Symbol> {
        let mut waiting = vec![ty];
        let mut seen = HashSet::default();
        while let Some(ty) = waiting.pop() {
            if !self.carries(ty) || !seen.insert(ty) {
                continue;
            }
            match ty.kind() {
                TypeKind::Named(name, _) if self.resources.contains(name) => return Some(*name),
                TypeKind::Named(..) => waiting.extend(self.fields_of_every(ty)),
                TypeKind::Variants(tags) => {
                    waiting.extend(tags.iter().flat_map(|(_, f)| f.iter().copied()));
                }
                TypeKind::Record(fields) => waiting.extend(fields.iter().map(|(_, f)| *f)),
                TypeKind::Tuple(members) => waiting.extend(members.iter().copied()),
                TypeKind::Function(..) => {}
            }
        }
        None
    }

    fn diagnostic(&self, error: ResourceError) -> Diagnostic {
        let mut diagnostic = match error.at {
            Some(Place { module, span }) => self.cx.diagnostic(module, span, error.message),
            None => Diagnostic::new(error.message),
        };
        diagnostic = diagnostic.label(error.label);
        if let Some(SiteLabel { site, text }) = error.also {
            let location = self.cx.location(site.module, site.span);
            diagnostic = diagnostic.secondary_at(location, text);
        }
        if let Some(help) = error.help {
            diagnostic = diagnostic.help(help);
        }
        diagnostic
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Origin {
    Parameter(usize),
    /// A call or constructor created the resource at this site.
    Created(Place, Created),
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Created {
    resource: Option<Symbol>,
    by: Creation,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Creation {
    Built,
    Call(Symbol),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaving {
    Return,
    PropagateError,
    /// Execution stopped at a branch that cannot return, such as a call
    /// returning `[]`.
    Ending,
}

struct ResourceSlot {
    origins: Vec<Origin>,
    state: State,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Available,
    Gone(Place),
    Unknown,
    /// A failed test, absent binding, or separately tracked fields leave this
    /// slot empty.
    Empty,
}

struct Outcome {
    on_true: Vec<State>,
    fails: Vec<State>,
    apart: Apart,
}

impl Outcome {
    fn alike(states: Vec<State>) -> Self {
        Self {
            on_true: states.clone(),
            fails: states,
            apart: Apart::default(),
        }
    }
}

struct TypedPart<'a> {
    pattern: &'a Pattern,
    ty: Type,
}

struct ScrutineeState {
    slot: usize,
    state: State,
}

struct PartBinding {
    local: LocalId,
    slot: usize,
}

#[derive(Default)]
struct Apart {
    took: Vec<ScrutineeState>,
    parts: Vec<usize>,
    bound: Vec<PartBinding>,
}

impl Apart {
    fn and(mut self, other: Self) -> Self {
        self.took.extend(other.took);
        self.parts.extend(other.parts);
        self.bound.extend(other.bound);
        self
    }

    /// Restore the scrutinees and release their parts after a failed condition.
    fn undone(&self, mut states: Vec<State>) -> Vec<State> {
        for saved in &self.took {
            states[saved.slot] = saved.state;
        }
        for part in &self.parts {
            states[*part] = State::Empty;
        }
        states
    }
}

struct Path {
    end: PathEnd,
    taken: Vec<Consumption>,
    kept: Vec<usize>,
    /// One field was consumed and another retained.
    partly: Vec<usize>,
}

#[derive(Clone, Copy)]
struct PathEnd {
    site: Place,
    kind: Leaving,
}

impl PathEnd {
    fn unconsumed(self, name: &str) -> SiteLabel {
        let text = match self.kind {
            Leaving::PropagateError => "not consumed before this `?` returns early".into(),
            Leaving::Return => format!("not consumed before `{name}` returns"),
            Leaving::Ending => "not consumed before this call, which never returns".into(),
        };
        SiteLabel {
            site: self.site,
            text,
        }
    }
}

struct Consumption {
    parameter: usize,
    site: Place,
}

struct DroppedResource {
    site: Place,
    resource: Created,
}

#[derive(Clone, Copy)]
enum Disagreement {
    PartialParameter,
    BetweenPaths,
}

struct Advice {
    message: String,
    help: &'static str,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum BranchFlow {
    #[default]
    Continues,
    Exits,
}

struct BranchState {
    slots: Vec<State>,
    flow: BranchFlow,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WalkContext {
    Body,
    Guard,
}

impl Path {
    fn contract(&self, parameter: usize) -> Contract {
        let taken = self.taken.iter().any(|entry| entry.parameter == parameter);
        let kept = self.kept.contains(&parameter);
        match (taken, kept) {
            (true, true) => Contract::Disagrees,
            (true, false) => Contract::Taken,
            (false, true) => Contract::Lent,
            (false, false) => Contract::Unknown,
        }
    }
}

struct ResourceError {
    at: Option<Place>,
    message: String,
    label: String,
    also: Option<SiteLabel>,
    help: Option<String>,
}

struct Walk<'f, 'a> {
    facts: &'f Facts<'a>,
    known: &'f [Vec<Contract>],
    function: usize,
    slots: Vec<ResourceSlot>,
    locals: HashMap<LocalId, usize>,
    paths: Vec<Path>,
    errors: Vec<ResourceError>,
    /// Guards may lend a resource but cannot take it.
    context: WalkContext,
    /// Use the result site to diagnose ownership from a clause head.
    return_site: Option<Place>,
    /// An early return ends the branch's ownership state.
    flow: BranchFlow,
    destructured: HashSet<Place>,
    /// Track record fields independently so reading one leaves the others.
    fields: HashMap<usize, Vec<(Symbol, usize)>>,
}

mod bindings;
mod branches;
mod consumption;

fn ordinal(index: usize) -> String {
    const WORDS: [&str; 10] = [
        "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth",
        "tenth",
    ];
    WORDS
        .get(index)
        .map_or_else(|| format!("{}th", index + 1), |word| (*word).to_owned())
}

fn disagreeing(name: &str, resource: &str, parameter: usize, kind: Disagreement) -> Advice {
    let ordinal = ordinal(parameter);
    match kind {
        Disagreement::PartialParameter => Advice {
            message: format!(
                "`{name}` consumes one {resource} in its {ordinal} parameter and not another"
            ),
            help: "consume all of them, or none and leave them to the caller",
        },
        Disagreement::BetweenPaths => Advice {
            message: format!(
                "`{name}` consumes the {resource} in its {ordinal} parameter on some paths and not others"
            ),
            help: "consume it on every path, or on none and leave it to the caller",
        },
    }
}

fn creation_label(created: Created, resource: &str) -> String {
    match created.by {
        Creation::Built | Creation::Call(_) => format!("this {resource} is created here"),
    }
}

fn is_local(expr: &d::Expr) -> bool {
    match &expr.kind {
        ExprKind::Local(_) => true,
        ExprKind::Project(receiver, _) => is_local(receiver),
        _ => false,
    }
}

const fn place(expr: &d::Expr) -> Place {
    Place {
        module: expr.module,
        span: expr.span,
    }
}

/// Use the final expression's span for a block result.
fn result_expr(expr: &d::Expr) -> &d::Expr {
    match &expr.kind {
        ExprKind::Block(body) => result_expr(&body.result),
        ExprKind::If(_, yes, no) if leaves(no) => result_expr(yes),
        ExprKind::If(_, yes, no) if leaves(yes) => result_expr(no),
        _ => expr,
    }
}

fn leaves(expr: &d::Expr) -> bool {
    match &expr.kind {
        ExprKind::Return(_) => true,
        ExprKind::Block(body) => leaves(&body.result),
        _ => false,
    }
}
