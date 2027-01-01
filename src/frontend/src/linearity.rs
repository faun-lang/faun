//! Checks that each resource is consumed exactly once.
//!
//! A resource is a type that a routine of the target is declared to consume, such as
//! the handle of something open: `close! : Handle => Nat where Consumes(Handle)`. A type that contains a resource, such as a file, is
//! checked too, and the fields of a record are tracked separately. Calls and
//! returns pass a resource on. `?` closes nothing when it returns early.
//!
//! A lambda may lend the resources it captures but never consume them, because
//! the function that receives the lambda may call it any number of times.
//!
//! The check runs on specialized code, where every call names its function. For
//! each parameter, it infers whether the function takes the resource or the
//! caller only lends it. Every path that returns must agree. A path that ends
//! in a call returning `[]` never returns, so it doesn't have to agree with the
//! others, but it must still consume its own resources.
//!
//! A pattern that matches can move resources into the names it binds. If the
//! match fails, the value holds what it held before. When only the tested case
//! could hold a resource, a failed match shows that there is none.
//!
//! The module [`sharing`] checks what tasks that run at the same time may each
//! use.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::RefCell;
use std::collections::VecDeque;

use crate::blessed::PreludeIds;
use crate::diagnostic::{ModuleSite as Place, PassError};
use crate::first_order::{self as d, ExprKind};
use crate::hir::LocalId;
use crate::specialize::{Connective, FunctionKey, Instance, Pattern, Type, TypeKind};
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::functions::{state_that_leaves, worker_with_resource};
use faun_diagnostics::resources::{
    Disagreement, Extent, GoneBy, JoinKind, Leaving, Owner, PathEnd, Resource, ResourceError,
};

mod closing;
mod settling;
mod shapes;
mod sharing;

/// Checks how the whole program uses resources.
///
/// # Errors
/// Returns the first resource that is dropped, used twice or never consumed. If
/// a dependency's code is at fault, the error marks the call that leads to it.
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
    facts.reject_captured_by_worker(package)?;
    facts.reject_state_that_leaves(package)?;
    let settled = settling::settle(&facts);
    // A resource can enter a body through a parameter or be produced by
    // an expression inside it. Only those bodies need the path walk.
    let mut functions: Vec<_> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(at, function)| {
            let used = !settled[at].is_empty()
                || function
                    .clauses()
                    .iter()
                    .flat_map(d::Clause::exprs)
                    .any(|expr| expr.any(|inner| facts.carries(inner.ty)));
            used.then_some(at)
        })
        .collect();
    // Check lambdas first, so that a fault in a lambda is reported there and not
    // in the definition that calls it. Check the package's functions before a
    // library's, so that the error points to the program.
    functions.sort_by_key(|&at| {
        let function = &program.functions[at];
        let is_lambda = function.captured > 0;
        (!is_lambda, !package.contains(&function.site.module))
    });
    for at in functions {
        let mut found = Vec::new();
        facts.walk(at, &settled, Some(&mut found));
        if let Some(first) = found.into_iter().next() {
            return Err(facts.worded(first, at, package));
        }
    }
    facts.reject_shared_by_tasks(package)
}

/// Returns every type that a routine consumes, even if the program never calls the
/// routine. One that contains another of them is only consumed for what it contains.
fn resources(declared: &crate::typed::Program) -> HashSet<Symbol> {
    let consumed: HashSet<Symbol> = declared
        .functions
        .iter()
        .filter_map(|function| {
            let consumed = function.marks().consumes;
            if consumed == 0 {
                return None;
            }
            let crate::check::View::Function(parameters, _) = function.scheme.ty.view() else {
                unreachable!("every definition has a function scheme")
            };
            let mut parameters = parameters.iter().enumerate();
            let (_, consumed) = parameters.find(|(at, _)| consumed & (1 << at) != 0)?;
            match consumed.view() {
                crate::check::View::Named(resource, _) => Some(resource),
                _ => None,
            }
        })
        .collect();
    let contains = |name: &Symbol| {
        let data = &declared.data[name];
        let fields = data.constructors.iter().flat_map(|each| &each.fields);
        fields.into_iter().any(|field| {
            let mut found = false;
            named_in(field, &mut |inner| {
                found |= inner != *name && consumed.contains(&inner);
            });
            found
        })
    };
    consumed
        .iter()
        .copied()
        .filter(|name| !contains(name))
        .collect()
}

/// Passes each type that `ty` names to `found`.
fn named_in(ty: &crate::hir::Type, found: &mut impl FnMut(Symbol)) {
    use crate::hir::Type as T;
    match ty {
        T::Named(name, arguments) => {
            found(*name);
            for each in arguments {
                named_in(each, found);
            }
        }
        T::Tuple(members) => {
            for each in members {
                named_in(each, found);
            }
        }
        _ => {}
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Contract {
    /// No path has decided yet. Each one either holds no resource or passes it
    /// to a function whose own contract is unknown.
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
    declared: &'a crate::typed::Program,
    symbols: &'a Symbols,
    result: Symbol,
    ok: Symbol,
    opaque: &'a HashSet<Symbol>,
    resources: HashSet<Symbol>,
    functions: HashMap<&'a FunctionKey, usize>,
    /// For each function, a bit for each parameter that it consumes if it's a target's
    /// routine.
    uses_up: Vec<u32>,
    /// What the target says of functions with a body.
    marked: HashMap<Symbol, crate::hir::Marks>,
    /// The first close method declared for each spelling, before checking its type.
    close_methods: HashMap<&'a str, &'a crate::typed::Function>,
    carries: RefCell<HashMap<Type, bool>>,
    list_nil: Symbol,
    list_cons: Symbol,
}

impl<'a> Facts<'a> {
    fn of(
        program: &'a d::Program,
        declared: &'a crate::typed::Program,
        symbols: &'a Symbols,
        prelude: &PreludeIds,
        opaque: &'a HashSet<Symbol>,
    ) -> Self {
        let mut close_methods = HashMap::default();
        for function in &declared.functions {
            if let Some(owner) = symbols.spelling(function.name).strip_suffix(".close!") {
                close_methods.entry(owner).or_insert(function);
            }
        }
        let marked = declared.marked();
        let uses_up = program
            .functions
            .iter()
            .map(|function| {
                let marks = marked.get(&function.key.name).copied();
                let marks = marks.unwrap_or_else(|| function.definition.marks());
                marks.consumes
            })
            .collect();
        Self {
            program,
            declared,
            symbols,
            result: prelude.result,
            ok: prelude.result_ok,
            opaque,
            resources: resources(declared),
            close_methods,
            functions: program
                .functions
                .iter()
                .enumerate()
                .map(|(at, function)| (&function.key, at))
                .collect(),
            uses_up,
            marked,
            carries: RefCell::default(),
            list_nil: prelude.list_nil,
            list_cons: prelude.list_cons,
        }
    }

    /// Gives an error its place, in the function `at`. An error in a
    /// dependency's code marks the nearest call in the package that leads to
    /// the function.
    fn worded(&self, found: Found, at: usize, package: &[ModuleId]) -> PassError {
        if package.contains(&found.at.module) {
            return found.error.at(found.at);
        }
        match self.package_call(at, package) {
            Some((call, callee)) => found.error.at_call(call, self.name(callee)),
            None => found.error.at(found.at),
        }
    }

    /// Whoever lent a resource to a function closes it, perhaps while a worker
    /// that runs the function still uses it.
    fn reject_captured_by_worker(&self, package: &[ModuleId]) -> Result<(), PassError> {
        for (at, function) in self.program.functions.iter().enumerate() {
            let Some(provider) = function.definition.provider() else {
                continue;
            };
            let parameters = &function.key.signature.parameters;
            if self.symbols.text(provider) == "start_worker!"
                && parameters.iter().any(|ty| self.carries(*ty))
            {
                let call = self.package_call(at, package);
                let Place { module, span } = call.map_or(function.site, |(call, _)| call);
                return Err(worker_with_resource().at(module, span));
            }
        }
        Ok(())
    }

    /// A type that holds something wrapped is of a state that tasks share, which
    /// is only where the function it was passed to runs. Whatever leaves that is
    /// wrapped, as a task's result is, or packed for another thread.
    fn reject_state_that_leaves(&self, package: &[ModuleId]) -> Result<(), PassError> {
        let external = |function: &d::Function| {
            let provider = function.definition.provider()?;
            Some(self.symbols.text(provider))
        };
        let functions = &self.program.functions;
        let wrap = functions
            .iter()
            .find(|&each| external(each) == Some("wrap"));
        let Some(wrapped) = wrap.map(|wrap| wrap.key.signature.result) else {
            return Ok(());
        };
        let leaves = |ty: &Type| self.contains(*ty, |each| each == wrapped);
        for (at, function) in functions.iter().enumerate() {
            let is_way_out = matches!(external(function), Some("wrap" | "pack" | "start_worker!"));
            if is_way_out && function.key.signature.parameters.iter().any(leaves) {
                let call = self.package_call(at, package);
                let Place { module, span } = call.map_or(function.site, |(call, _)| call);
                return Err(state_that_leaves().at(module, span));
            }
        }
        Ok(())
    }

    /// The package's nearest call that reaches the function `at`, and what it
    /// calls.
    fn package_call(&self, at: usize, package: &[ModuleId]) -> Option<(Place, usize)> {
        let mut reached = HashSet::from_iter([at]);
        let mut waiting = VecDeque::from([at]);
        while let Some(callee) = waiting.pop_front() {
            for (caller, function) in self.program.functions.iter().enumerate() {
                let Some(call) = call_of(function, &self.program.functions[callee].key) else {
                    continue;
                };
                if package.contains(&call.module) {
                    return Some((call, callee));
                }
                if reached.insert(caller) {
                    waiting.push_back(caller);
                }
            }
        }
        None
    }

    /// Whether the target says what the function does with its arguments, so that the
    /// checker does not read its body.
    fn is_trusted(&self, function: &d::Function) -> bool {
        function.definition.provider().is_some() || self.marked.contains_key(&function.key.name)
    }

    fn given(&self) -> Vec<Vec<Contract>> {
        self.program
            .functions
            .iter()
            .zip(&self.uses_up)
            .map(|(function, uses_up)| {
                let parameters = &function.key.signature.parameters;
                // An absent contract means Lent at the call. Keep plain
                // functions out of the fixed point, including its cycle search.
                if *uses_up == 0 && !parameters.iter().any(|&ty| self.carries(ty)) {
                    return Vec::new();
                }
                let mut contracts = vec![Contract::Unknown; parameters.len()];
                if self.is_trusted(function) {
                    contracts.fill(Contract::Lent);
                    for (at, contract) in contracts.iter_mut().enumerate().take(32) {
                        if uses_up & (1 << at) != 0 {
                            *contract = Contract::Taken;
                        }
                    }
                }
                contracts
            })
            .collect()
    }

    fn contracts(&self, known: &[Vec<Contract>]) -> Vec<Vec<Contract>> {
        known
            .iter()
            .enumerate()
            .map(|(at, row)| {
                if row.is_empty() {
                    Vec::new()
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
        mut found: Option<&mut Vec<Found>>,
    ) -> Vec<Contract> {
        let function = &self.program.functions[at];
        if self.is_trusted(function) {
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
                if parameter < function.captured
                    && let Some(taken) = first_taken(&paths, parameter)
                {
                    let error = ResourceError::CapturedByLambda {
                        resource: self.called(self.resource_in(parameters[parameter])),
                        by: self.gone_by(taken.by),
                    };
                    found.push(Found {
                        at: taken.site,
                        error,
                    });
                } else if *contract == Contract::Disagrees {
                    found.push(self.disagreement(at, parameter, &paths));
                }
            }
        }
        contracts
    }

    /// Walks every clause of a function. Returns its paths and the errors along
    /// them.
    fn paths(&self, at: usize, known: &[Vec<Contract>]) -> (Vec<Path>, Vec<Found>) {
        let function = &self.program.functions[at];
        let clauses = function.clauses();
        let mut paths = Vec::new();
        let mut errors = Vec::new();
        for (index, clause) in clauses.iter().enumerate() {
            let parameters_site = Place {
                module: clause.body.result.module,
                span: clause.parameters_span,
            };
            let mut walk = Walk::new(self, known, at, parameters_site);
            let parameters = &function.key.signature.parameters;
            walk.clause(clause, &clauses[..index], parameters);
            walk.complete_errors();
            paths.append(&mut walk.paths);
            errors.append(&mut walk.errors);
        }
        (paths, errors)
    }

    fn disagreement(&self, function: usize, parameter: usize, paths: &[Path]) -> Found {
        // Prefer a path that consumes only part of the parameter.
        let partly = paths.iter().find(|path| path.partly.contains(&parameter));
        let paths = partly.map_or(paths, std::slice::from_ref);
        let taken = first_taken(paths, parameter);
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
        } else if taken.is_none_or(|taken| taken.by.is_final()) {
            Disagreement::BetweenPaths
        } else {
            Disagreement::Dropped
        };
        let error = ResourceError::UnevenParameter {
            function: self.owner(function),
            parameter,
            resource: self.called(resource),
            kind,
            by: self.gone_by(taken.map_or(Went::Moving, |taken| taken.by)),
            left: kept,
        };
        let at = taken.map_or_else(|| kept.unwrap_or(paths[0].end).site, |taken| taken.site);
        Found { at, error }
    }

    fn owner(&self, function: usize) -> Owner {
        self.owner_of(&self.program.functions[function].key)
    }

    fn owner_of(&self, function: &FunctionKey) -> Owner {
        match function.instance {
            Instance::Lambda(_) => Owner::Lambda,
            _ => Owner::Function(self.spelled(function.name).to_owned()),
        }
    }

    fn gone_by(&self, went: Went) -> GoneBy {
        match went {
            Went::Closing => GoneBy::Closing,
            Went::Passing(callee) => GoneBy::Passing {
                callee: self.spelled(callee).to_owned(),
            },
            Went::Moving => GoneBy::Moving,
            Went::Return => GoneBy::Return,
            Went::Pattern => GoneBy::Pattern,
        }
    }

    fn is_resource(&self, ty: Type) -> bool {
        matches!(ty.kind(), TypeKind::Named(name, _) if self.resources.contains(name))
    }

    /// Whether a value of the type has in it one of a type that `is_it` says.
    fn contains(&self, ty: Type, is_it: impl Fn(Type) -> bool) -> bool {
        let mut waiting = vec![ty];
        let mut seen = HashSet::default();
        while let Some(next) = waiting.pop() {
            if is_it(next) {
                return true;
            }
            if seen.insert(next) {
                self.enqueue_parts(next, &mut waiting);
            }
        }
        false
    }

    fn enqueue_parts(&self, ty: Type, waiting: &mut Vec<Type>) {
        match ty.kind() {
            TypeKind::Named(name, _) => {
                if let Some(data) = self.program.data.get(name) {
                    for constructor in data.constructor_names() {
                        if let Some(fields) = self.fields(constructor, ty) {
                            waiting.extend(fields);
                        }
                    }
                }
            }
            TypeKind::Variants(tags) => {
                waiting.extend(tags.iter().flat_map(|(_, fields)| fields.iter().copied()));
            }
            TypeKind::Record(fields) => waiting.extend(fields.iter().map(|(_, ty)| *ty)),
            TypeKind::Tuple(members) => waiting.extend_from_slice(members),
            TypeKind::Function(..) => {}
        }
    }

    /// Returns whether a value of `ty` can contain a resource, looking through
    /// every field.
    ///
    /// A type that contains itself is only visited once. If the search finds
    /// nothing, no type that it visited contains a resource, so all of them are
    /// cached.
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
                _ => self.enqueue_parts(next, &mut waiting),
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

    /// Returns each subpattern with the type of the field, element or rest of a
    /// list that it matches.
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
                TypedPart::elements(elements, arguments)
                    .chain(rest.as_deref().map(|pattern| TypedPart { pattern, ty }))
                    .collect()
            }
            (Pattern::Split(split), TypeKind::Named(_, arguments)) => std::iter::once(TypedPart {
                pattern: &split.front,
                ty,
            })
            .chain(TypedPart::elements(&split.last, arguments))
            .collect(),
            _ => Vec::new(),
        }
    }

    fn record_fields(&self, ty: Type) -> Option<&'static [(Symbol, Type)]> {
        if self.is_resource(ty) {
            return None;
        }
        let record = match ty.kind() {
            TypeKind::Named(..) => ty.wrapped(&self.program.data, self.symbols).ok()??,
            _ => ty,
        };
        match record.kind() {
            TypeKind::Record(fields) => Some(fields),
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
                Some(self.program.data.get(name)?.constructor_names().collect())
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

    fn called(&self, resource: Option<Symbol>) -> Resource {
        resource.map_or(Resource::Unnamed, |resource| {
            Resource::Named(self.spelled(resource).to_owned())
        })
    }

    /// Returns the type to name in an error about a value of `ty`.
    ///
    /// If the resource is inside one of the host's own types, such as a file,
    /// that type is returned. A program doesn't know what is inside it.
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
                _ => self.enqueue_parts(ty, &mut waiting),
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
    /// This slot holds nothing. A test has ruled a resource out, the name isn't
    /// bound on this path, or the fields have slots of their own.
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

impl<'p> TypedPart<'p> {
    fn elements(patterns: &'p [Pattern], arguments: &[Type]) -> impl Iterator<Item = Self> {
        let element = arguments.first().copied();
        patterns.iter().filter_map(move |pattern| {
            Some(Self {
                pattern,
                ty: element?,
            })
        })
    }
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

    /// Returns `states` as they are after the condition fails. The tested
    /// values hold their resources again, and the parts taken from them hold
    /// nothing.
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
    /// Parameters of which one field was consumed and another kept.
    partly: Vec<usize>,
}

#[derive(Clone, Copy)]
struct Consumption {
    parameter: usize,
    site: Place,
    by: Went,
}

/// The way that a resource left its slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Went {
    Closing,
    /// Passed to this function, which closes or returns it.
    Passing(Symbol),
    /// Moved into another name or value.
    Moving,
    Return,
    Pattern,
}

impl Went {
    /// Returns whether nothing else in the function contains the resource now.
    const fn is_final(self) -> bool {
        matches!(self, Self::Closing | Self::Passing(_) | Self::Return)
    }
}

/// An error and its place. `Walk::complete_errors` fills in the parts that
/// depend on the whole walk.
struct Found {
    at: Place,
    error: ResourceError,
}

#[derive(Clone, Copy)]
struct LambdaParameter {
    lambda: usize,
    parameter: usize,
}

struct DroppedResource {
    slot: usize,
    site: Place,
    resource: Created,
}

/// A name bound to a value whose type has a `close!`, which an error can
/// suggest calling.
struct Closable {
    local: LocalId,
    ty: Type,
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

/// Returns where the paths close, pass on or return a parameter. If none does,
/// returns where one moves it.
fn first_taken(paths: &[Path], parameter: usize) -> Option<Consumption> {
    let taken = paths.iter().flat_map(|path| &path.taken);
    taken
        .filter(|entry| entry.parameter == parameter)
        .min_by_key(|entry| !entry.by.is_final())
        .copied()
}

struct Walk<'f, 'a> {
    facts: &'f Facts<'a>,
    known: &'f [Vec<Contract>],
    function: usize,
    slots: Vec<ResourceSlot>,
    locals: HashMap<LocalId, usize>,
    paths: Vec<Path>,
    errors: Vec<Found>,
    /// Guards may lend a resource but cannot take it.
    context: WalkContext,
    parameters_site: Place,
    /// Becomes `Exits` when a `return`, or a call that never returns, ends the
    /// branch.
    flow: BranchFlow,
    /// The way the resource at each site was consumed. A site that is missing
    /// only moved it.
    went: HashMap<Place, Went>,
    closable: HashMap<usize, Closable>,
    /// The sites that created a resource which some path closes or returns.
    settled: HashSet<Place>,
    /// The sites that created a value of which one path closes or returns a
    /// part and drops another.
    parted: HashSet<Place>,
    /// The lambda's parameter that consumed the argument at each site.
    taken_by_lambda: HashMap<Place, LambdaParameter>,
    /// The slots for the fields of each record, by the record's slot. With a
    /// slot per field, taking one leaves the others.
    fields: HashMap<usize, Vec<(Symbol, usize)>>,
}

mod bindings;
mod branches;
mod consumption;

fn call_of(function: &d::Function, sought: &FunctionKey) -> Option<Place> {
    let mut call = None;
    function.for_each_expr(|inner| {
        if call.is_none() && matches!(&inner.kind, ExprKind::DirectCall(key, _) if key == sought) {
            call = Some(place(inner));
        }
    });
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

/// Returns the expression to mark for the value of `expr`. For a block it's the
/// last line. For an `if` with a branch that returns early, it's in the other
/// branch.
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
