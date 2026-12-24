//! Reject tasks that may wait for one resource in the same way.
//!
//! The system tells one task that something came or that there is room. Of two that wait
//! for the same, only one would go on. So of the tasks that run at once, at most one may
//! read a resource and at most one may write to it.
//!
//! A target's `tasks` module says where: a function that waits passes the resource to
//! `task_reads!` or `task_writes!`. One function calls `task_start!` once for each of the
//! tasks that run at once, and `task_start_each!` once for any number of them.
//!
//! What a function reads and writes is known by its parameters, and by where in each it
//! lies, so that tasks may use different fields of a record. Nothing else can name the
//! same resource twice, since a value that has one is moved and never copied. A function
//! whose tasks wait for parts of two parameters has a [`Clash`], which each call checks
//! for its arguments.
//!
//! Where it is not known which element of a list a task uses, it may be any.

use std::collections::BTreeSet;

use super::{Facts, Found, Place, place};
use crate::diagnostic::PassError;
use crate::first_order::{self as d, ExprKind};
use crate::hir::LocalId;
use crate::specialize::{Pattern, Type, TypeKind};
use crate::{ModuleId, Symbol};
use faun_diagnostics::resources::{Resource, ResourceError};
use rustc_hash::FxHashMap as HashMap;

/// A place deeper in a value than this counts as all of what is there, and so do more
/// places than this in one function. A recursive type has no end of either.
const DEEPEST: usize = 8;
const MOST: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Field(Symbol),
    /// A constructor's field.
    Part(Symbol, usize),
    Member(usize),
    Element(usize),
    /// The rest of a list, or any one of its elements. Nothing follows it.
    From(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Parameter(usize),
    /// What an expression of the function made, by its number.
    Made(usize),
    /// Standard input, which every task can name.
    Input,
}

/// Where a resource is.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Spot {
    root: Root,
    path: Vec<Step>,
}

impl Spot {
    const fn whole(root: Root) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }

    fn at(mut self, step: Step) -> Self {
        if let Some(Step::From(start)) = self.path.last().copied() {
            let next = match step {
                Step::Element(more) if start + more < DEEPEST => Step::Element(start + more),
                Step::From(more) => Step::From((start + more).min(DEEPEST)),
                Step::Element(_) => Step::From(DEEPEST),
                _ => return self,
            };
            self.path.pop();
            self.path.push(next);
        } else if self.path.len() < DEEPEST {
            self.path.push(step);
        }
        self
    }

    /// Whether it is the other or a part of it.
    fn is_in(&self, other: &Self) -> bool {
        self.root == other.root && self.path.starts_with(&other.path)
    }

    fn is_inside(&self, other: &Self) -> bool {
        self != other && self.is_in(other)
    }

    /// Whether one is in the other, or may be.
    fn meets(&self, other: &Self) -> bool {
        self.root == other.root
            && self.path.iter().zip(&other.path).all(|pair| match pair {
                (Step::Element(at), Step::From(start)) | (Step::From(start), Step::Element(at)) => {
                    at >= start
                }
                (Step::From(_), Step::From(_)) => true,
                (one, other) => one == other,
            })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Way {
    Read,
    Write,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Wait {
    spot: Spot,
    way: Way,
    /// The type a program knows the resource by.
    known_as: Option<Symbol>,
}

/// What two tasks that run at once wait for in the same way. They are parts of two
/// parameters, which are one resource where a call passes it as both.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Clash {
    one: Spot,
    other: Spot,
    known_as: Option<Symbol>,
}

/// What a function may wait for, itself or in what it calls.
#[derive(Clone, Default, PartialEq, Eq)]
struct Summary {
    waits: BTreeSet<Wait>,
    clashes: BTreeSet<Clash>,
}

/// The resources in a value: where in it each is, and where that is from.
#[derive(Clone, Default)]
struct Held(Vec<Holding>);

#[derive(Clone)]
struct Holding {
    within: Vec<Step>,
    spot: Spot,
}

impl Held {
    fn whole(spot: Spot) -> Self {
        Self(vec![Holding {
            within: Vec::new(),
            spot,
        }])
    }

    fn and(&mut self, step: Step, part: Self) {
        self.0.extend(part.0.into_iter().map(|mut holding| {
            holding.within.insert(0, step);
            holding
        }));
    }

    fn at(self, step: Step) -> Self {
        Self(
            self.0
                .into_iter()
                .filter_map(|holding| holding.at(step))
                .collect(),
        )
    }

    fn follow(self, path: &[Step]) -> Self {
        path.iter().fold(self, |held, step| held.at(*step))
    }

    fn spots(self) -> impl Iterator<Item = Spot> {
        self.0.into_iter().map(|holding| holding.spot)
    }
}

impl Holding {
    fn at(mut self, step: Step) -> Option<Self> {
        let Some(first) = self.within.first_mut() else {
            self.spot = self.spot.at(step);
            return Some(self);
        };
        match (*first, step) {
            (Step::From(start), Step::Element(at)) if at >= start => {
                self.within.remove(0);
                self.spot = self.spot.at(Step::Element(at - start));
            }
            (Step::From(start), Step::From(from)) if from >= start => {
                self.within.remove(0);
                self.spot = self.spot.at(Step::From(from - start));
            }
            (Step::From(start), Step::From(from)) => *first = Step::From(start - from),
            (Step::Element(at), Step::From(from)) if at >= from => {
                *first = Step::Element(at - from);
            }
            (one, other) if one == other => {
                self.within.remove(0);
            }
            _ => return None,
        }
        Some(self)
    }
}

/// What the compiler knows by name in a target's `tasks`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Known {
    Waits(Way),
    Starts,
    StartsEach,
}

impl Facts<'_> {
    /// # Errors
    /// Returns the first call that runs tasks at once of which two may wait for one
    /// resource in the same way.
    pub(super) fn reject_shared_by_tasks(&self, package: &[ModuleId]) -> Result<(), PassError> {
        let functions = &self.program.functions;
        let known: Vec<Option<Known>> = functions
            .iter()
            .map(|function| self.known_to_tasks(function))
            .collect();
        if !known.contains(&Some(Known::Starts)) {
            return Ok(());
        }
        let callers = self.callers();
        let mut summaries = vec![Summary::default(); functions.len()];
        let mut waiting: BTreeSet<usize> = (0..functions.len()).collect();
        while let Some(at) = waiting.pop_first() {
            let mut look = Look::new(self, &known, &summaries);
            look.function(&functions[at]);
            let mut summary = look.summary;
            summary.waits.extend(summaries[at].waits.iter().cloned());
            summary
                .clashes
                .extend(summaries[at].clashes.iter().cloned());
            summary.shorten();
            if summary != summaries[at] {
                summaries[at] = summary;
                waiting.extend(&callers[at]);
            }
        }
        // A call in the package says more than one inside what it calls.
        let (own, others): (Vec<usize>, Vec<usize>) =
            (0..functions.len()).partition(|&at| package.contains(&functions[at].site.module));
        for at in own.into_iter().chain(others) {
            let mut look = Look::new(self, &known, &summaries);
            look.function(&functions[at]);
            if let Some(found) = look.found {
                return Err(self.worded(found, at, package));
            }
        }
        Ok(())
    }

    fn known_to_tasks(&self, function: &d::Function) -> Option<Known> {
        let name = self.symbols.text(function.key.name);
        let (_, name) = name
            .strip_prefix("Mfaun_targets_")?
            .split_once("_tasks$$")?;
        match name {
            "task_reads!" => Some(Known::Waits(Way::Read)),
            "task_writes!" => Some(Known::Waits(Way::Write)),
            "task_start!" => Some(Known::Starts),
            "task_start_each!" => Some(Known::StartsEach),
            _ => None,
        }
    }

    fn callers(&self) -> Vec<Vec<usize>> {
        let mut callers = vec![Vec::new(); self.program.functions.len()];
        for (at, function) in self.program.functions.iter().enumerate() {
            let d::Definition::Body(clauses) = &function.definition else {
                continue;
            };
            for expression in clauses.iter().flat_map(d::Clause::exprs) {
                expression.for_each_within(&mut |inner| {
                    if let ExprKind::DirectCall(callee, _) = &inner.kind
                        && let Some(&callee) = self.functions.get(callee)
                    {
                        callers[callee].push(at);
                    }
                });
            }
        }
        callers
    }
}

impl Summary {
    /// Ends a recursion over a recursive type: a place inside another that is there says
    /// nothing more, and too many become the whole of their parameters.
    fn shorten(&mut self) {
        if self.waits.len() > MOST {
            self.waits = std::mem::take(&mut self.waits)
                .into_iter()
                .map(|wait| Wait {
                    spot: Spot::whole(wait.spot.root),
                    ..wait
                })
                .collect();
        }
        if self.clashes.len() > MOST {
            self.clashes = std::mem::take(&mut self.clashes)
                .into_iter()
                .map(|clash| Clash {
                    one: Spot::whole(clash.one.root),
                    other: Spot::whole(clash.other.root),
                    ..clash
                })
                .collect();
        }
        let waits = self.waits.clone();
        self.waits.retain(|wait| {
            !waits
                .iter()
                .any(|other| other.way == wait.way && wait.spot.is_inside(&other.spot))
        });
        let clashes = self.clashes.clone();
        self.clashes.retain(|clash| {
            !clashes.iter().any(|other| {
                (&other.one, &other.other) != (&clash.one, &clash.other)
                    && clash.one.is_in(&other.one)
                    && clash.other.is_in(&other.other)
            })
        });
    }
}

/// One reading of a function, with what is known of those it calls.
struct Look<'l, 'a> {
    facts: &'l Facts<'a>,
    known: &'l [Option<Known>],
    summaries: &'l [Summary],
    locals: HashMap<LocalId, Held>,
    made: usize,
    /// What each task that the function starts waits for.
    tasks: Vec<(Place, Vec<Wait>)>,
    summary: Summary,
    found: Option<Found>,
}

impl<'l, 'a> Look<'l, 'a> {
    fn new(facts: &'l Facts<'a>, known: &'l [Option<Known>], summaries: &'l [Summary]) -> Self {
        Self {
            facts,
            known,
            summaries,
            locals: HashMap::default(),
            made: 0,
            tasks: Vec::new(),
            summary: Summary::default(),
            found: None,
        }
    }

    fn function(&mut self, function: &d::Function) {
        let d::Definition::Body(clauses) = &function.definition else {
            return;
        };
        for clause in clauses {
            let parameters = function.key.signature.parameters.iter();
            for (at, (pattern, ty)) in clause.patterns.iter().zip(parameters).enumerate() {
                if self.facts.carries(*ty) {
                    let held = Held::whole(Spot::whole(Root::Parameter(at)));
                    self.bind(pattern, *ty, held);
                }
            }
            if let Some(guard) = &clause.guard {
                self.value(guard);
            }
            self.block(&clause.body);
            let tasks = std::mem::take(&mut self.tasks);
            for (at, (site, waits)) in tasks.iter().enumerate() {
                for (_, earlier) in &tasks[..at] {
                    self.compare(*site, earlier, waits);
                }
            }
        }
    }

    /// Two tasks that wait for these run at once.
    fn compare(&mut self, site: Place, ones: &[Wait], others: &[Wait]) {
        for one in ones {
            for other in others.iter().filter(|other| other.way == one.way) {
                self.clash(
                    site,
                    &one.spot,
                    &other.spot,
                    one.known_as.or(other.known_as),
                );
            }
        }
    }

    fn clash(&mut self, site: Place, one: &Spot, other: &Spot, known_as: Option<Symbol>) {
        if one.meets(other) {
            self.found.get_or_insert_with(|| Found {
                at: site,
                error: ResourceError::SharedByTasks {
                    resource: match one.root {
                        Root::Input => Resource::StandardInput,
                        _ => self.facts.called(known_as),
                    },
                },
            });
        } else if let (Root::Parameter(first), Root::Parameter(second)) = (one.root, other.root)
            && first != second
        {
            let (one, other) = if one < other {
                (one, other)
            } else {
                (other, one)
            };
            self.summary.clashes.insert(Clash {
                one: one.clone(),
                other: other.clone(),
                known_as,
            });
        }
    }

    fn block(&mut self, block: &d::Body) -> Held {
        for binding in &block.bindings {
            let held = self.value(&binding.value);
            self.bind(&binding.pattern, binding.value.ty, held);
        }
        self.value(&block.result)
    }

    fn bind(&mut self, pattern: &Pattern, ty: Type, held: Held) {
        if held.0.is_empty() {
            return;
        }
        match pattern {
            Pattern::Bind(local) => {
                self.locals.insert(*local, held);
            }
            Pattern::As(local, pattern) => {
                self.locals.insert(*local, held.clone());
                self.bind(pattern, ty, held);
            }
            Pattern::Record(patterns) => {
                if let TypeKind::Record(fields) = ty.kind() {
                    for (name, pattern) in patterns {
                        if let Some((_, ty)) = fields.iter().find(|(each, _)| each == name) {
                            self.bind(pattern, *ty, held.clone().at(Step::Field(*name)));
                        }
                    }
                }
            }
            Pattern::Split(_) => {
                // Which elements are the last is not known.
                let anywhere: Vec<Holding> = held
                    .at(Step::From(0))
                    .spots()
                    .map(|spot| Holding {
                        within: Vec::new(),
                        spot,
                    })
                    .collect();
                for part in self.facts.parts(pattern, ty) {
                    self.bind(part.pattern, part.ty, Held(anywhere.clone()));
                }
            }
            _ => self.bind_parts(pattern, ty, &held),
        }
    }

    fn bind_parts(&mut self, pattern: &Pattern, ty: Type, held: &Held) {
        let parts = self.facts.parts(pattern, ty);
        for (at, part) in parts.into_iter().enumerate() {
            let step = match pattern {
                Pattern::Constructor(constructor, _) => Step::Part(*constructor, at),
                Pattern::List(elements, _) if at < elements.len() => Step::Element(at),
                Pattern::List(elements, _) => Step::From(elements.len()),
                _ => Step::Member(at),
            };
            self.bind(part.pattern, part.ty, held.clone().at(step));
        }
    }

    fn make(&mut self, ty: Type) -> Held {
        if !self.facts.carries(ty) {
            return Held::default();
        }
        self.made += 1;
        Held::whole(Spot::whole(Root::Made(self.made)))
    }

    /// What `values` hold, each at its step.
    fn parts<'e>(&mut self, values: impl Iterator<Item = (Step, &'e d::Expr)>) -> Held {
        let mut held = Held::default();
        for (step, value) in values {
            let part = self.value(value);
            held.and(step, part);
        }
        held
    }

    /// The step from a type with one constructor to the record it names.
    fn to_record(&self, ty: Type) -> Option<Step> {
        let TypeKind::Named(name, _) = ty.kind() else {
            return None;
        };
        let wrapper = self.facts.program.data.get(name)?.wrapper.as_ref()?;
        Some(Step::Part(wrapper.constructor, 0))
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each kind of expression")]
    fn value(&mut self, expr: &d::Expr) -> Held {
        match &expr.kind {
            ExprKind::Function(_, never)
            | ExprKind::ConstructorFunction(_, never)
            | ExprKind::Invoke(.., never)
            | ExprKind::Lambda(.., never) => never.absurd(),
            ExprKind::Natural(_) | ExprKind::Bytes(_) => Held::default(),
            ExprKind::Local(local) => self.locals.get(local).cloned().unwrap_or_default(),
            ExprKind::Construct(constructor, fields) => {
                let fields = fields.iter().enumerate();
                self.parts(fields.map(|(at, field)| (Step::Part(*constructor, at), field)))
            }
            ExprKind::List(elements, rest) => {
                let rest = rest
                    .as_deref()
                    .map(|rest| (Step::From(elements.len()), rest));
                let elements = elements.iter().enumerate();
                let elements = elements.map(|(at, element)| (Step::Element(at), element));
                self.parts(elements.chain(rest))
            }
            ExprKind::Tuple(members) => {
                let members = members.iter().enumerate();
                self.parts(members.map(|(at, member)| (Step::Member(at), member)))
            }
            ExprKind::Record(fields) => {
                let fields = fields.iter();
                self.parts(fields.map(|(name, field)| (Step::Field(*name), field)))
            }
            ExprKind::Update(base, fields) => {
                let wrapper = self.to_record(base.ty);
                let mut held = self.value(base);
                for (name, _) in fields {
                    let to = wrapper.into_iter().chain([Step::Field(*name)]);
                    let to: Vec<Step> = to.collect();
                    held.0.retain(|holding| !holding.within.starts_with(&to));
                }
                let values = fields.iter();
                let new = self.parts(values.map(|(name, field)| (Step::Field(*name), field)));
                match wrapper {
                    Some(step) => held.and(step, new),
                    None => held.0.extend(new.0),
                }
                held
            }
            ExprKind::Project(receiver, field) => {
                let held = self.value(receiver);
                let held = match self.to_record(receiver.ty) {
                    Some(step) => held.at(step),
                    None => held,
                };
                held.at(Step::Field(*field))
            }
            ExprKind::DirectCall(callee, written) => {
                let arguments: Vec<Held> = written.iter().map(|each| self.value(each)).collect();
                if let Some(&callee) = self.facts.functions.get(callee) {
                    self.call(expr, callee, written, &arguments);
                }
                self.make(expr.ty)
            }
            ExprKind::Connective(_, left, right) => {
                self.value(left);
                self.value(right);
                Held::default()
            }
            ExprKind::Widen(inner) => self.value(inner),
            ExprKind::Try(tried) => self.value(tried).at(Step::Part(self.facts.ok, 0)),
            ExprKind::Return(returned) => {
                self.value(returned);
                Held::default()
            }
            ExprKind::If(condition, yes, no) => {
                self.value(condition);
                let mut held = self.value(yes);
                held.0.extend(self.value(no).0);
                held
            }
            ExprKind::Is(value, rows) => {
                let held = self.value(value);
                for row in rows {
                    self.bind(&row.pattern, value.ty, held.clone());
                    if let Some(guard) = &row.guard {
                        self.value(guard);
                    }
                }
                Held::default()
            }
            ExprKind::Match(value, arms) => {
                let held = self.value(value);
                let mut result = Held::default();
                for arm in arms {
                    for row in &arm.rows {
                        self.bind(&row.pattern, value.ty, held.clone());
                        if let Some(guard) = &row.guard {
                            self.value(guard);
                        }
                    }
                    result.0.extend(self.value(&arm.body).0);
                }
                result
            }
            ExprKind::Block(block) => self.block(block),
        }
    }

    fn call(&mut self, expr: &d::Expr, callee: usize, written: &[d::Expr], arguments: &[Held]) {
        let site = place(expr);
        let known = self.known[callee];
        if let Some(Known::Waits(way)) = known {
            self.wait(way, written, arguments);
            return;
        }
        let summaries = self.summaries;
        let summary = &summaries[callee];
        for clash in &summary.clashes {
            for one in passed(&clash.one, arguments) {
                for other in passed(&clash.other, arguments) {
                    self.clash(site, &one, &other, clash.known_as);
                }
            }
        }
        let mut waits = Vec::new();
        let mut shared = Vec::new();
        for wait in &summary.waits {
            // The item of each task is its own.
            let is_item = wait.spot.root == Root::Parameter(0);
            let known_as = wait.known_as.or_else(|| match wait.spot.root {
                Root::Parameter(at) => self.known_as(written.get(at)?.ty),
                _ => None,
            });
            for spot in passed(&wait.spot, arguments) {
                let wait = Wait {
                    spot,
                    way: wait.way,
                    known_as,
                };
                self.note(&wait);
                if known == Some(Known::StartsEach) && !is_item {
                    shared.push(wait.clone());
                }
                waits.push(wait);
            }
        }
        self.compare(site, &shared, &shared);
        if matches!(known, Some(Known::Starts | Known::StartsEach)) {
            self.tasks.push((site, waits));
        }
    }

    /// The name of a type of the host, which is what a program knows of what is in it.
    fn known_as(&self, ty: Type) -> Option<Symbol> {
        match ty.kind() {
            TypeKind::Named(name, _)
                if self.facts.opaque.contains(name) && !self.facts.resources.contains(name) =>
            {
                Some(*name)
            }
            _ => None,
        }
    }

    /// The function itself waits for what it passes, or for standard input, which is no
    /// resource.
    fn wait(&mut self, way: Way, written: &[d::Expr], arguments: &[Held]) {
        let spots: Vec<Spot> = if written.iter().any(|each| self.facts.carries(each.ty)) {
            arguments.iter().cloned().flat_map(Held::spots).collect()
        } else {
            vec![Spot::whole(Root::Input)]
        };
        for spot in spots {
            self.note(&Wait {
                spot,
                way,
                known_as: None,
            });
        }
    }

    /// What it made itself no caller has.
    fn note(&mut self, wait: &Wait) {
        if !matches!(wait.spot.root, Root::Made(_)) {
            self.summary.waits.insert(wait.clone());
        }
    }
}

/// What a callee's `spot` is to its caller.
fn passed(spot: &Spot, arguments: &[Held]) -> Vec<Spot> {
    let Root::Parameter(at) = spot.root else {
        return vec![spot.clone()];
    };
    let argument = arguments.get(at).cloned().unwrap_or_default();
    argument.follow(&spot.path).spots().collect()
}
