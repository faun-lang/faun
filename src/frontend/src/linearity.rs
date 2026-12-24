//! Check that each resource is consumed exactly once.
//!
//! A target's routine `close!` or `release!` consumes what it is passed, which makes that type a
//! resource, such as a handle of something open. Types containing resources carry them too, as
//! a file does. Record fields are tracked separately. Calls and returns transfer ownership, and `?`
//! performs no implicit cleanup.
//!
//! A lambda may lend what it captures but never consume it, since its callee
//! may call it any number of times.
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
use std::collections::VecDeque;

use crate::blessed::PreludeIds;
use crate::diagnostic::{ModuleSite as Place, PassError};
use crate::first_order::{self as d, ExprKind};
use crate::hir::LocalId;
use crate::specialize::{Connective, FunctionKey, Instance, Pattern, Type, TypeKind};
use crate::{ModuleId, Symbol, Symbols};

/// Whether the target routine called `name` consumes its first argument:
/// one that closes a handle, or gives up a claim on an object of a library.
fn consumes(name: &str) -> bool {
    matches!(name, "close!" | "release!" | "pack")
}

mod errors;
mod shapes;

use errors::{Disagreement, GoneBy, JoinKind, ResourceError};

/// Check resource use across the program.
///
/// # Errors
/// Returns the first dropped, duplicated, or unconsumed resource at its source
/// site.
pub(crate) fn check(
    program: &d::Program,
    declared: &crate::typed::Program,
    symbols: &Symbols,
    prelude: &PreludeIds,
    opaque: &HashSet<Symbol>,
    package: &[ModuleId],
) -> Result<(), PassError> {
    let facts = Facts::of(program, declared, symbols, prelude, opaque);
    if facts.resources.is_empty() {
        return Ok(());
    }
    let settled = settle(&facts);
    // A lambda is blamed before the definition that calls it again.
    let (lambdas, written): (Vec<_>, Vec<_>) =
        (0..program.functions.len()).partition(|&at| program.functions[at].captured > 0);
    for at in lambdas.into_iter().chain(written) {
        let mut found = Vec::new();
        facts.walk(at, &settled, Some(&mut found));
        if let Some(first) = found.into_iter().next() {
            return Err(facts.traced_to_package(first, at, package));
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
fn resources(declared: &crate::typed::Program, symbols: &Symbols) -> HashSet<Symbol> {
    declared
        .functions
        .iter()
        .filter_map(|function| {
            let crate::typed::Definition::External(provider) = function.definition else {
                return None;
            };
            let crate::check::View::Function(parameters, _) = function.scheme.ty.view() else {
                unreachable!("every definition has a function scheme")
            };
            match parameters.first().map(|ty| ty.view()) {
                Some(crate::check::View::Named(resource, _))
                    if consumes(symbols.text(provider)) =>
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
    symbols: &'a Symbols,
    opaque: &'a HashSet<Symbol>,
    resources: HashSet<Symbol>,
    functions: HashMap<&'a FunctionKey, usize>,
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
        symbols: &'a Symbols,
        prelude: &PreludeIds,
        opaque: &'a HashSet<Symbol>,
    ) -> Self {
        let uses_up = program
            .functions
            .iter()
            .map(|function| {
                let d::Definition::External(provider) = function.definition else {
                    return None;
                };
                consumes(symbols.text(provider)).then_some(0)
            })
            .collect();
        Self {
            program,
            symbols,
            opaque,
            resources: resources(declared, symbols),
            functions: program
                .functions
                .iter()
                .enumerate()
                .map(|(at, function)| (&function.key, at))
                .collect(),
            uses_up,
            carries: RefCell::default(),
            list_nil: prelude.list_nil,
            list_cons: prelude.list_cons,
        }
    }

    /// Mark the package's nearest call that reaches the function `at`, where
    /// the error is in the code of a dependency.
    fn traced_to_package(&self, error: PassError, at: usize, package: &[ModuleId]) -> PassError {
        if package.contains(&error.at.module) {
            return error;
        }
        let mut reached = HashSet::from_iter([at]);
        let mut waiting = VecDeque::from([at]);
        while let Some(callee) = waiting.pop_front() {
            for (caller, function) in self.program.functions.iter().enumerate() {
                let Some(call) = call_of(function, &self.program.functions[callee].key) else {
                    continue;
                };
                if package.contains(&call.module) {
                    return error.also(call.module, call.span, "this call leads there");
                }
                if reached.insert(caller) {
                    waiting.push_back(caller);
                }
            }
        }
        error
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
        mut found: Option<&mut Vec<PassError>>,
    ) -> Vec<Contract> {
        let function = &self.program.functions[at];
        if matches!(function.definition, d::Definition::External(_)) {
            return known[at].clone();
        }
        let parameters = &function.key.signature.parameters;
        let mut contracts = vec![Contract::Unknown; parameters.len()];
        let (paths, mut errors) = self.paths(at, known);
        if let Some(found) = found.as_deref_mut() {
            found.append(&mut errors);
        }
        for path in &paths {
            for (parameter, contract) in contracts.iter_mut().enumerate() {
                *contract = contract.and(path.contract(parameter));
            }
        }
        if let Some(found) = found {
            for (parameter, contract) in contracts.iter().enumerate() {
                let taken = paths.iter().find_map(|path| path.taken_at(parameter));
                if parameter < function.captured
                    && let Some(site) = taken
                {
                    let resource = self.called(self.resource_in(parameters[parameter]));
                    found.push(ResourceError::ConsumedCapture { resource }.at(site));
                } else if *contract == Contract::Disagrees {
                    found.push(self.disagreement(at, parameter, &paths));
                }
            }
        }
        contracts
    }

    /// The ways through a function, and what is wrong along them.
    fn paths(&self, at: usize, known: &[Vec<Contract>]) -> (Vec<Path>, Vec<PassError>) {
        let function = &self.program.functions[at];
        let d::Definition::Body(clauses) = &function.definition else {
            return (Vec::new(), Vec::new());
        };
        let mut paths = Vec::new();
        let mut errors = Vec::new();
        for clause in clauses {
            let parameters_site = Place {
                module: clause.body.result.module,
                span: clause.parameters_span,
            };
            let mut walk = Walk::new(self, known, at, parameters_site);
            walk.clause(clause, &function.key.signature.parameters);
            paths.append(&mut walk.paths);
            errors.append(&mut walk.errors);
        }
        (paths, errors)
    }

    fn disagreement(&self, function: usize, parameter: usize, paths: &[Path]) -> PassError {
        // Prefer a path that consumes only part of the parameter.
        let partly = paths.iter().find(|path| path.partly.contains(&parameter));
        let paths = partly.map_or(paths, std::slice::from_ref);
        let taken = paths.iter().find_map(|path| path.taken_at(parameter));
        let kept = paths
            .iter()
            .find_map(|path| path.kept.contains(&parameter).then_some(path.end));
        let resource = self.program.functions[function]
            .key
            .signature
            .parameters
            .get(parameter)
            .and_then(|ty| self.resource_in(*ty));
        let kind = if partly.is_some() {
            Disagreement::PartialParameter
        } else {
            Disagreement::BetweenPaths
        };
        let error = ResourceError::UnevenParameter {
            function: self.name(function).to_owned(),
            parameter,
            resource: self.called(resource),
            kind,
            consumed: taken.is_some(),
            kept: kept.filter(|_| taken.is_some()),
        };
        error.at(taken.unwrap_or_else(|| kept.unwrap_or(paths[0].end).site))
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
        let fields = ty.fields_of(constructor, &self.program.data, self.symbols);
        fields.ok().flatten()
    }

    fn name(&self, function: usize) -> &str {
        self.spelled(self.program.functions[function].key.name)
    }

    fn spelled(&self, name: Symbol) -> &str {
        self.symbols.spelling(name)
    }

    fn called(&self, resource: Option<Symbol>) -> String {
        resource.map_or_else(
            || "resource".to_owned(),
            |resource| format!("`{}`", self.spelled(resource)),
        )
    }

    /// What to call the resource a value of `ty` holds. A program knows the
    /// host's own type around one, such as a file, and not what is inside.
    fn resource_in(&self, ty: Type) -> Option<Symbol> {
        let mut waiting = vec![ty];
        let mut seen = HashSet::default();
        while let Some(ty) = waiting.pop() {
            if !self.carries(ty) || !seen.insert(ty) {
                continue;
            }
            match ty.kind() {
                TypeKind::Named(name, _)
                    if self.resources.contains(name) || self.opaque.contains(name) =>
                {
                    return Some(*name);
                }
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

struct Consumption {
    parameter: usize,
    site: Place,
}

#[derive(Clone, Copy)]
struct LambdaParameter {
    lambda: usize,
    parameter: usize,
}

struct DroppedResource {
    site: Place,
    resource: Created,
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
    fn taken_at(&self, parameter: usize) -> Option<Place> {
        self.taken
            .iter()
            .find(|entry| entry.parameter == parameter)
            .map(|entry| entry.site)
    }

    fn contract(&self, parameter: usize) -> Contract {
        let taken = self.taken_at(parameter).is_some();
        let kept = self.kept.contains(&parameter);
        match (taken, kept) {
            (true, true) => Contract::Disagrees,
            (true, false) => Contract::Taken,
            (false, true) => Contract::Lent,
            (false, false) => Contract::Unknown,
        }
    }
}

struct Walk<'f, 'a> {
    facts: &'f Facts<'a>,
    known: &'f [Vec<Contract>],
    function: usize,
    slots: Vec<ResourceSlot>,
    locals: HashMap<LocalId, usize>,
    paths: Vec<Path>,
    errors: Vec<PassError>,
    /// Guards may lend a resource but cannot take it.
    context: WalkContext,
    parameters_site: Place,
    /// An early return ends the branch's ownership state.
    flow: BranchFlow,
    destructured: HashSet<Place>,
    /// The lambda's parameter that consumed the argument at each site.
    taken_by_lambda: HashMap<Place, LambdaParameter>,
    /// Track record fields independently so reading one leaves the others.
    fields: HashMap<usize, Vec<(Symbol, usize)>>,
}

mod bindings;
mod branches;
mod consumption;

fn call_of(function: &d::Function, sought: &FunctionKey) -> Option<Place> {
    let d::Definition::Body(clauses) = &function.definition else {
        return None;
    };
    let mut call = None;
    for expression in clauses.iter().flat_map(d::Clause::exprs) {
        expression.for_each_within(&mut |inner| {
            if call.is_none()
                && matches!(&inner.kind, ExprKind::DirectCall(key, _) if key == sought)
            {
                call = Some(place(inner));
            }
        });
    }
    call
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
