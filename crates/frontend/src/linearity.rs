//! Resources: what a program must use up exactly once.
//!
//! A resource is a value naming something outside the program that the
//! program is answerable for, such as an open file. A routine the target
//! declares as using up what it is handed first makes the type of that
//! argument a resource; nothing else does, and no syntax says so. A type
//! whose fields hold a resource carries one: a list of files, a result
//! holding one.
//!
//! What holds a resource must use it up exactly once on every way the
//! function goes on: hand it to something that uses it up, or answer it.
//! A name holding a record holds each field that holds a resource on its
//! own, so reading one field takes or lends that field alone, and a field
//! holding none is read freely.
//! Dropping one, using one after it is used up, or leaving by `?` while one
//! is held is refused. There is no destructor and no cleanup on `?`: a
//! hidden close would be an effect nobody wrote.
//!
//! What a function does with each resource it is handed is found from its
//! body rather than written: a parameter only looked at, on every way the
//! function goes on, is lent, and the caller still holds it; one used up or
//! answered on every way is taken. Ways that disagree are refused. Every
//! call names its callee, so each call site knows which it is. Functions
//! calling each other are worked out together, from knowing nothing of
//! each, until nothing more is learned.
//!
//! A test is two ways on, where it holds and where it fails. Where a
//! pattern names a part holding a resource, the value is taken apart there,
//! as a binding takes it; where it fails, the value is as it was, holding
//! none where the test shows it cannot. A branch of type `[]`
//! where the rest of its `if` or `is` answers never answers: it is a way the
//! function ends, as a `return` is, so it uses up what it holds there and has
//! no say in what the branches that answer agree on.
//!
//! This reads the first-order program, where every function value has
//! become the definition it was handed to and every type is known, so a
//! resource is never hidden behind a type variable or a callback.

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

/// Refuse a program that drops a resource, uses one twice, or leaves one
/// behind.
///
/// # Errors
/// The first such use, where it was written.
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

/// What every function does with each parameter it is handed, learned
/// round by round until a round learns nothing. What is learned is never
/// unlearned: each round joins what it finds with what was known, so a
/// contract only moves up from knowing nothing, and there are only so many
/// steps up. What is still unknown then is never taken, so it is lent.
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

/// Every type a routine uses up, as the program declares it, whether or not
/// anything reaches the declaration: a resource is one wherever a program
/// holds it, closed or not.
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

/// What a function does with one parameter's resources.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Contract {
    /// Nothing is known yet: every way it goes on so far hands it to
    /// something not yet known either, or holds none of it.
    Unknown,
    /// Only looked at: the caller still holds it.
    Lent,
    /// Used up or answered: the caller holds it no longer.
    Taken,
    /// Lent on one way the function goes on and taken on another.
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

/// What the whole program says: which types are resources, where each
/// function is, and how to read the source back for a diagnostic.
struct Facts<'a> {
    program: &'a d::Program,
    cx: &'a Context,
    resources: HashSet<Symbol>,
    /// Which function each key is.
    functions: HashMap<&'a FunctionKey, usize>,
    /// Each constructor's owner and fields, as its declaration says.
    constructors: HashMap<Symbol, (Symbol, Vec<crate::hir::Type>)>,
    /// Which parameter of each routine a target answers for is used up.
    uses_up: Vec<Option<usize>>,
    carries: RefCell<HashMap<Type, bool>>,
    /// A list's constructors, which a list pattern is written over.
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

    /// What is known before any body is read: what each routine a target
    /// answers for does with what it is handed.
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

    /// What each function does with each parameter, read from its body,
    /// given what each does as far as `known` says.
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

    /// Walk every clause of function `at`, every way it goes on: what it
    /// does with each parameter, and, where `found` is asked for, every
    /// use refused.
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

    /// Where a parameter is taken on one way and kept on another, or
    /// partly taken on one way: the first place it is taken, and the first
    /// way it is kept.
    fn disagreement(&self, function: usize, parameter: usize, paths: &[Path]) -> ResourceError {
        // A way that takes some of it and keeps the rest is the one to name.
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

    /// Whether a value of `ty` holds a resource anywhere in it: whether any
    /// type its values are built of is one. Asked as a search over those
    /// types, so a type reaching itself is answered by what else it reaches,
    /// whichever is asked first. A search finding none has seen everything
    /// each type it passed reaches, so each of those holds none either.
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

    /// Every field of every constructor of a named type, at its arguments.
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

    /// What each pattern within `pattern` is matched against, of a value of
    /// `ty`: a constructor's fields, a tuple's members, or a list's
    /// elements and the rest of it.
    fn parts<'p>(&self, pattern: &'p Pattern, ty: Type) -> Vec<(&'p Pattern, Type)> {
        match (pattern, ty.kind()) {
            (Pattern::Constructor(constructor, patterns), _) => patterns
                .iter()
                .zip(self.fields(*constructor, ty).unwrap_or_default())
                .collect(),
            (Pattern::Product(patterns), TypeKind::Tuple(members)) => {
                patterns.iter().zip(members.iter().copied()).collect()
            }
            (Pattern::List(elements, rest), TypeKind::Named(_, arguments)) => {
                let element = arguments.first().copied();
                elements
                    .iter()
                    .filter_map(|pattern| Some((pattern, element?)))
                    .chain(rest.as_deref().map(|rest| (rest, ty)))
                    .collect()
            }
            (Pattern::Split(split), TypeKind::Named(_, arguments)) => {
                let element = arguments.first().copied();
                std::iter::once((&split.front, ty))
                    .chain(
                        split
                            .last
                            .iter()
                            .filter_map(|pattern| Some((pattern, element?))),
                    )
                    .collect()
            }
            _ => Vec::new(),
        }
    }

    /// The fields of a record, or of a type wrapping one, which a value of
    /// `ty` has fields of.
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

    /// Whether a field of a value of `ty` other than `field` holds a
    /// resource.
    fn others_carry(&self, ty: Type, field: Symbol) -> bool {
        self.record_fields(ty).is_some_and(|fields| {
            fields
                .iter()
                .any(|(each, ty)| *each != field && self.carries(*ty))
        })
    }

    /// Every constructor of `ty`, where it is taken apart by constructors.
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

    /// The fields of `constructor`, of type `ty`, at that type's arguments.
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

    /// A function's name, as its program spells it.
    fn name(&self, function: usize) -> &str {
        self.spelled(self.program.functions[function].key.name)
    }

    /// A name as its program spells it, without its module's identity.
    fn spelled(&self, name: Symbol) -> &str {
        self.cx.symbols.spelling(name)
    }

    /// A resource type named as a program spells it, or `otherwise`.
    fn called(&self, resource: Option<Symbol>, otherwise: &str) -> String {
        resource.map_or_else(
            || otherwise.to_owned(),
            |resource| format!("`{}`", self.spelled(resource)),
        )
    }

    /// The first resource type a value of `ty` holds.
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

/// Where a held resource came from.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Origin {
    /// Some of what the function's parameter at this place was handed.
    Parameter(usize),
    /// Made here: answered by the call, or built by the constructor, written
    /// at this place.
    Created(Place, Created),
}

/// What made a resource, for saying which one is meant.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Created {
    /// The resource's type, the first one the value holds.
    resource: Option<Symbol>,
    by: Creation,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Creation {
    /// Built by a constructor.
    Built,
    /// Answered by this function.
    Call(Symbol),
}

/// How one way a function goes on ends.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaving {
    /// With what the function answers.
    Return,
    /// By `?`, with the error.
    PropagateError,
    /// Where a branch never answers, as a call answering `[]` does.
    Ending,
}

/// Something held that holds a resource: a local, or a part of a value
/// nothing names.
struct ResourceSlot {
    origins: Vec<Origin>,
    state: State,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Available,
    /// Used up, or answered, here.
    Gone(Place),
    /// Handed to a function nothing is known of yet.
    Unknown,
    /// Holding none: a test showed it is a value that holds no resource, or
    /// it is not there on this way, as what a test bound where it failed.
    /// A record whose fields are held each on its own holds none itself.
    Empty,
}

/// Where a condition holds and where it fails: the state of everything
/// held once it is worked out, each way.
struct Outcome {
    on_true: Vec<State>,
    fails: Vec<State>,
    /// What its tests took apart where they held.
    apart: Apart,
}

impl Outcome {
    /// A condition holding no test, alike either way.
    fn alike(states: Vec<State>) -> Self {
        Self {
            on_true: states.clone(),
            fails: states,
            apart: Apart::default(),
        }
    }
}

/// What tests took apart, where they held.
#[derive(Default)]
struct Apart {
    /// Each value taken apart, as it was before.
    took: Vec<(usize, State)>,
    /// What holds its parts.
    parts: Vec<usize>,
    /// The names bound to them, and what each is.
    bound: Vec<(LocalId, usize)>,
}

impl Apart {
    /// Both tests' parts.
    fn and(mut self, other: Self) -> Self {
        self.took.extend(other.took);
        self.parts.extend(other.parts);
        self.bound.extend(other.bound);
        self
    }

    /// `states`, as though the tests had not held: what they took apart
    /// whole again, and their parts held by none.
    fn undone(&self, mut states: Vec<State>) -> Vec<State> {
        for (whole, state) in &self.took {
            states[*whole] = *state;
        }
        for part in &self.parts {
            states[*part] = State::Empty;
        }
        states
    }
}

/// One way a function goes on, to its answer or out by `?`: which
/// parameters' resources it took, where, and which it kept.
struct Path {
    end: PathEnd,
    taken: Vec<Consumption>,
    kept: Vec<usize>,
    /// Parameters a record of which is held in part: a field used up and
    /// another still held.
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

/// A use refused: where, what is wrong, and where else to look.
struct ResourceError {
    at: Option<Place>,
    message: String,
    /// What is at `at`.
    label: String,
    /// Another place explaining it, and what is there.
    also: Option<SiteLabel>,
    help: Option<String>,
}

/// One clause, walked in the order it is written.
struct Walk<'f, 'a> {
    facts: &'f Facts<'a>,
    known: &'f [Vec<Contract>],
    function: usize,
    slots: Vec<ResourceSlot>,
    locals: HashMap<LocalId, usize>,
    paths: Vec<Path>,
    errors: Vec<ResourceError>,
    /// Whether a guard is being read, which may look and nothing more.
    context: WalkContext,
    /// Where the clause walked answers, for what its head is refused.
    return_site: Option<Place>,
    /// Whether the branch walked last left by `return`, so that nothing
    /// after it is held as it left things.
    flow: BranchFlow,
    /// Where a test took apart what it tested, which it holds no longer.
    destructured: HashSet<Place>,
    /// A named record's fields holding a resource, each held on its own,
    /// so that reading one leaves the others.
    fields: HashMap<usize, Vec<(Symbol, usize)>>,
}

mod bindings;
mod branches;
mod consumption;

/// A parameter's position as a word: `first` for nought.
fn ordinal(index: usize) -> String {
    const WORDS: [&str; 10] = [
        "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth",
        "tenth",
    ];
    WORDS
        .get(index)
        .map_or_else(|| format!("{}th", index + 1), |word| (*word).to_owned())
}

/// What a function taking its parameter's resource on some ways and not
/// others is told, or one taking some of what it holds and keeping the
/// rest, and how to mend it.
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

/// What is at the place `created` was made.
fn creation_label(created: Created, resource: &str) -> String {
    match created.by {
        Creation::Built | Creation::Call(_) => format!("this {resource} is created here"),
    }
}

/// Whether `expr` is a name, or a field read off one.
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

/// Where `expr` answers, as a reader finds it: the last line of a block,
/// and past a leaving line, the lines after it.
fn result_expr(expr: &d::Expr) -> &d::Expr {
    match &expr.kind {
        ExprKind::Block(body) => result_expr(&body.result),
        ExprKind::If(_, yes, no) if leaves(no) => result_expr(yes),
        ExprKind::If(_, yes, no) if leaves(yes) => result_expr(no),
        _ => expr,
    }
}

/// Whether `expr` never answers where it stands.
fn leaves(expr: &d::Expr) -> bool {
    match &expr.kind {
        ExprKind::Return(_) => true,
        ExprKind::Block(body) => leaves(&body.result),
        _ => false,
    }
}
