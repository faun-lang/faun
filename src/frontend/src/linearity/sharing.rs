//! Reject tasks that may wait for one resource in the same way.
//!
//! The system tells one task that something came or that there is room. Of two that wait
//! for the same, only one would go on. So of the tasks that run at once, at most one may
//! read a resource and at most one may write to it.
//!
//! A target's routine that is declared `where Waits` waits for what is passed to it.
//! Two tasks that run at once may not call the same one with one resource.
//!
//! Tasks run at once where one function starts them, or has them from a call that starts
//! them: any call that takes or returns a type with a paused task in it. A function whose
//! type names none ends all that it starts. So a loop that starts one task each time, and
//! passes on those before it, runs what it starts at once with what it starts next.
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
use crate::hir::{LocalId, Waits};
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Wait {
    spot: Spot,
    /// The routine that waits.
    routine: Symbol,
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
    /// The part of these that is in tasks it starts.
    in_tasks: BTreeSet<Wait>,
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

/// What a call is to the tasks of a function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// The routine waits for what it is passed.
    Waits(Symbol),
    /// Everything that it waits for, it waits for in a task.
    Starts,
    /// Its type has a paused task in it, so what it starts may go on after it returns, or
    /// at once with what it is passed.
    Holds,
    Ends,
}

impl Facts<'_> {
    /// # Errors
    /// Returns the first call that runs tasks at once of which two may wait for one
    /// resource in the same way.
    pub(super) fn reject_shared_by_tasks(&self, package: &[ModuleId]) -> Result<(), PassError> {
        let functions = &self.program.functions;
        let Some(task) = self.paused_task() else {
            return Ok(());
        };
        let roles: Vec<Role> = functions
            .iter()
            .map(|function| self.role(function, task))
            .collect();
        if !roles.contains(&Role::Starts) {
            return Ok(());
        }
        let summaries = self.summaries(&roles);
        // A call in the package says more than one inside what it calls.
        let (own, others): (Vec<usize>, Vec<usize>) =
            (0..functions.len()).partition(|&at| package.contains(&functions[at].site.module));
        for at in own.into_iter().chain(others) {
            let mut look = Look::new(self, &roles, &summaries);
            look.function(&functions[at]);
            if let Some(found) = look.found {
                return Err(self.worded(found, at, package));
            }
        }
        Ok(())
    }

    /// What each function and the tasks it starts wait for.
    fn summaries(&self, roles: &[Role]) -> Vec<Summary> {
        let functions = &self.program.functions;
        let callers = self.callers();
        let mut summaries = vec![Summary::default(); functions.len()];
        let mut waiting: BTreeSet<usize> = (0..functions.len()).collect();
        while let Some(at) = waiting.pop_first() {
            let mut look = Look::new(self, roles, &summaries);
            look.function(&functions[at]);
            let mut summary = look.summary;
            summary.waits.extend(summaries[at].waits.iter().cloned());
            summary
                .in_tasks
                .extend(summaries[at].in_tasks.iter().cloned());
            summary
                .clashes
                .extend(summaries[at].clashes.iter().cloned());
            summary.shorten();
            if summary != summaries[at] {
                summaries[at] = summary;
                waiting.extend(&callers[at]);
            }
        }
        summaries
    }

    /// The name of the type of a paused task, which is what `resume_task!` takes. It has a
    /// parameter, the type of the answer that the task waits for.
    fn paused_task(&self) -> Option<Symbol> {
        self.program.functions.iter().find_map(|function| {
            let provider = function.definition.provider()?;
            if self.symbols.text(provider) != "resume_task!" {
                return None;
            }
            match function.key.signature.parameters[0].kind() {
                TypeKind::Named(name, _) => Some(*name),
                _ => None,
            }
        })
    }

    fn role(&self, function: &d::Function, task: Symbol) -> Role {
        let marked = self.marked.get(&function.key.name);
        let name = marked.map(|_| function.key.name);
        if let Some(provider) = name.or_else(|| function.definition.provider()) {
            let marks = marked
                .copied()
                .unwrap_or_else(|| function.definition.marks());
            let has_resource = || {
                let mut parameters = function.key.signature.parameters.iter();
                parameters.any(|ty| self.carries(*ty))
            };
            return match marks.waits {
                Waits::No => Role::Ends,
                // Any number of tasks may wait for a time, or print.
                Waits::As(_) if !has_resource() => Role::Ends,
                Waits::Yes | Waits::As(_) => Role::Waits(provider),
            };
        }
        let signature = &function.key.signature;
        if self.starts_task(function) {
            Role::Starts
        } else if signature
            .parameters
            .iter()
            .chain([&signature.result])
            .any(|ty| {
                self.contains(
                    *ty,
                    |each| matches!(each.kind(), TypeKind::Named(name, _) if *name == task),
                )
            })
        {
            Role::Holds
        } else {
            Role::Ends
        }
    }

    /// Whether it is what `tasks` made of a call of `start_task!`.
    fn starts_task(&self, function: &d::Function) -> bool {
        let [clause] = function.clauses() else {
            return false;
        };
        let ExprKind::DirectCall(callee, _) = &clause.body.result.kind else {
            return false;
        };
        self.functions.get(callee).is_some_and(|&callee| {
            let provider = self.program.functions[callee].definition.provider();
            provider.is_some_and(|name| self.symbols.text(name) == crate::tasks::START)
        })
    }

    fn callers(&self) -> Vec<Vec<usize>> {
        let mut callers = vec![Vec::new(); self.program.functions.len()];
        for (at, function) in self.program.functions.iter().enumerate() {
            function.for_each_expr(|inner| {
                if let ExprKind::DirectCall(callee, _) = &inner.kind
                    && let Some(&callee) = self.functions.get(callee)
                {
                    callers[callee].push(at);
                }
            });
        }
        callers
    }
}

impl Summary {
    /// Ends a recursion over a recursive type: a place inside another that is there says
    /// nothing more, and too many become the whole of their parameters.
    fn shorten(&mut self) {
        shorten(&mut self.waits);
        shorten(&mut self.in_tasks);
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

fn shorten(waits: &mut BTreeSet<Wait>) {
    if waits.len() > MOST {
        *waits = std::mem::take(waits)
            .into_iter()
            .map(|wait| Wait {
                spot: Spot::whole(wait.spot.root),
                ..wait
            })
            .collect();
    }
    let every = waits.clone();
    waits.retain(|wait| {
        !every
            .iter()
            .any(|other| other.routine == wait.routine && wait.spot.is_inside(&other.spot))
    });
}

/// One reading of a function, with what is known of those it calls.
struct Look<'l, 'a> {
    facts: &'l Facts<'a>,
    roles: &'l [Role],
    summaries: &'l [Summary],
    locals: HashMap<LocalId, Held>,
    made: usize,
    /// What the tasks wait for that each call so far has started.
    tasks: Vec<Vec<Wait>>,
    summary: Summary,
    found: Option<Found>,
}

impl<'l, 'a> Look<'l, 'a> {
    fn new(facts: &'l Facts<'a>, roles: &'l [Role], summaries: &'l [Summary]) -> Self {
        Self {
            facts,
            roles,
            summaries,
            locals: HashMap::default(),
            made: 0,
            tasks: Vec::new(),
            summary: Summary::default(),
            found: None,
        }
    }

    fn function(&mut self, function: &d::Function) {
        for clause in function.clauses() {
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
            self.tasks.clear();
        }
    }

    /// The call starts tasks that wait for these, at once with those started before.
    fn start(&mut self, site: Place, waits: Vec<Wait>) {
        for earlier in 0..self.tasks.len() {
            let clashing: Vec<(Wait, Wait)> = self.tasks[earlier]
                .iter()
                .flat_map(|one| waits.iter().map(move |other| (one, other)))
                .filter(|(one, other)| one.routine == other.routine)
                .map(|(one, other)| (one.clone(), other.clone()))
                .collect();
            for (one, other) in clashing {
                let known_as = one.known_as.or(other.known_as);
                self.clash(site, &one.spot, &other.spot, known_as);
            }
        }
        self.tasks.push(waits);
    }

    /// Looks at expressions of which only one is evaluated, so that what one starts is not
    /// at once with what another does.
    fn either<'e>(
        &mut self,
        ways: impl Iterator<Item = &'e d::Expr>,
        mut before: impl FnMut(&mut Self, usize),
    ) -> Held {
        let earlier = self.tasks.len();
        let mut started = Vec::new();
        let mut held = Held::default();
        for (at, way) in ways.enumerate() {
            before(self, at);
            held.0.extend(self.value(way).0);
            started.extend(self.tasks.drain(earlier..));
        }
        self.tasks.extend(started);
        held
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
                self.either([&**yes, &**no].into_iter(), |_, _| {})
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
                self.either(arms.iter().map(|arm| &arm.body), |look, at| {
                    for row in &arms[at].rows {
                        look.bind(&row.pattern, value.ty, held.clone());
                        if let Some(guard) = &row.guard {
                            look.value(guard);
                        }
                    }
                })
            }
            ExprKind::Block(block) => self.block(block),
        }
    }

    fn call(&mut self, expr: &d::Expr, callee: usize, written: &[d::Expr], arguments: &[Held]) {
        let site = place(expr);
        let role = self.roles[callee];
        if let Role::Waits(routine) = role {
            self.wait(routine, written, arguments);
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
        let waits = self.passed_waits(&summary.waits, written, arguments);
        self.summary.waits.extend(known_to_callers(&waits));
        let in_tasks = match role {
            Role::Starts => waits,
            _ => self.passed_waits(&summary.in_tasks, written, arguments),
        };
        self.summary.in_tasks.extend(known_to_callers(&in_tasks));
        if matches!(role, Role::Starts | Role::Holds) {
            self.start(site, in_tasks);
        }
    }

    /// What a callee waits for, as its caller knows it.
    fn passed_waits(
        &self,
        waits: &BTreeSet<Wait>,
        written: &[d::Expr],
        arguments: &[Held],
    ) -> Vec<Wait> {
        let mut found = Vec::new();
        for wait in waits {
            let known_as = wait.known_as.or_else(|| match wait.spot.root {
                Root::Parameter(at) => self.known_as(written.get(at)?.ty),
                _ => None,
            });
            found.extend(passed(&wait.spot, arguments).into_iter().map(|spot| Wait {
                spot,
                routine: wait.routine,
                known_as,
            }));
        }
        found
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
    fn wait(&mut self, routine: Symbol, written: &[d::Expr], arguments: &[Held]) {
        let spots: Vec<Spot> = if written.iter().any(|each| self.facts.carries(each.ty)) {
            arguments.iter().cloned().flat_map(Held::spots).collect()
        } else {
            vec![Spot::whole(Root::Input)]
        };
        let waits: Vec<Wait> = spots
            .into_iter()
            .map(|spot| Wait {
                spot,
                routine,
                known_as: None,
            })
            .collect();
        self.summary.waits.extend(known_to_callers(&waits));
    }
}

/// What a function made itself no caller has.
fn known_to_callers(waits: &[Wait]) -> impl Iterator<Item = Wait> {
    waits
        .iter()
        .filter(|wait| !matches!(wait.spot.root, Root::Made(_)))
        .cloned()
}

/// What a callee's `spot` is to its caller.
fn passed(spot: &Spot, arguments: &[Held]) -> Vec<Spot> {
    let Root::Parameter(at) = spot.root else {
        return vec![spot.clone()];
    };
    let argument = arguments.get(at).cloned().unwrap_or_default();
    argument.follow(&spot.path).spots().collect()
}
