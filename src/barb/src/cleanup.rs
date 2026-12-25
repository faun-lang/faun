//! Remove unused inert bindings and sink them into the branches that read them.
//!
//! Keep eager calls that reach external routines even when their values are
//! unused. Move sequence reads before writes when dependencies permit, so the
//! write can be the last use and reuse the buffer. An element read before a
//! write is not sunk past it, since the write would then copy the sequence.
//!
//! Clearing a slot before updating its element can also let the element reuse
//! its buffer. The rewrite requires that no remaining view retain the slot.

use std::cell::OnceCell;

use super::facts::Recognised;
use super::program::FunctionBody;
use super::terms::TermArena;
use rustc_hash::FxHashMap as HashMap;

use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation, TypeId,
    TypeShape, type_shape,
};

pub(super) fn cleanup(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut inert = Inert::of(program, &recognised);
    let mut rewrite = Rewrite {
        source: program,
        terms: TermArena::of(program.places().clone()),
        copied: HashMap::default(),
    };
    let mut bodies = vec![];
    // Treat every definition as a root, including those unreachable from entry.
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let body = if recognised.is_recognised(id) {
            // Protected equations need fresh pool references with their
            // structure preserved.
            rewrite.copy_body(body)
        } else {
            let count = program.params(id).len();
            let plan = plan_body(program, &mut inert, body, &mut Reads::at(count));
            let mut locals = (0..count).map(|at| Some(Atom(Local::at(at)))).collect();
            rewrite.body(plan, &mut locals, count)
        };
        bodies.push(FunctionBody::new(id, body));
    }
    program.replace_terms(rewrite.terms, bodies);
}

// Plans are per occurrence because the same expression ID can appear in
// multiple scopes.
struct PlannedBody {
    sunk: Vec<(usize, PlannedExpr)>,
    bindings: Vec<Option<PlannedExpr>>,
    order: Vec<usize>,
    emptied: Vec<Emptied>,
    tail: PlannedExpr,
}

struct Emptied {
    after: Option<usize>,
    sequence: Atom,
    place: Atom,
    replace: FnId,
    empty: Vec<CtorId>,
}

struct PlannedExpr {
    id: ExprId,
    arms: Vec<PlannedBody>,
}

type Emptying = Vec<(Option<(usize, usize)>, Emptied)>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    Unread,
    InArm {
        /// The tail uses the binding count as its site.
        site: usize,
        arm: usize,
    },
    Here,
}

impl Read {
    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unread, read) | (read, Self::Unread) => read,
            (read, other) if read == other => read,
            _ => Self::Here,
        }
    }
}

/// How the body being planned reads each local in scope.
///
/// The bodies around it have one entry a local between them, so entering an
/// arm costs what the arm reads, however many locals are in scope.
struct Reads {
    locals: Vec<LocalRead>,
    /// The level the next local takes.
    level: usize,
    body: u32,
    bodies: u32,
    /// The entries of the bodies around this one it has written over.
    replaced: Vec<(usize, LocalRead)>,
}

/// How `body` reads a local. No other body has read it since.
#[derive(Clone, Copy)]
struct LocalRead {
    body: u32,
    read: Read,
}

impl LocalRead {
    const NONE: Self = Self {
        body: u32::MAX,
        read: Read::Unread,
    };
}

/// The body an arm is in, to go back to.
#[derive(Clone, Copy)]
struct Outer {
    body: u32,
    level: usize,
    replaced: usize,
}

impl Reads {
    const fn at(level: usize) -> Self {
        Self {
            locals: vec![],
            level,
            body: 0,
            bodies: 0,
            replaced: vec![],
        }
    }

    fn add(&mut self, local: usize, read: Read) {
        if self.locals.len() <= local {
            self.locals.resize(local + 1, LocalRead::NONE);
        }
        let entry = &mut self.locals[local];
        if entry.body == self.body {
            entry.read = entry.read.and(read);
        } else {
            let body = self.body;
            let before = std::mem::replace(entry, LocalRead { body, read });
            self.replaced.push((local, before));
        }
    }

    /// How the last local in scope is read, which goes out of scope.
    fn pop(&mut self) -> Read {
        self.level -= 1;
        match self.locals.get(self.level) {
            Some(entry) if entry.body == self.body => entry.read,
            _ => Read::Unread,
        }
    }

    const fn enter(&mut self, fields: usize) -> Outer {
        let outer = Outer {
            body: self.body,
            level: self.level,
            replaced: self.replaced.len(),
        };
        self.bodies += 1;
        self.body = self.bodies;
        self.level += fields;
        outer
    }

    /// Leave an arm for the body it is in, answering the locals of that body
    /// or around it the arm read.
    fn leave(&mut self, outer: Outer) -> Vec<usize> {
        self.body = outer.body;
        self.level = outer.level;
        let replaced = self.replaced.split_off(outer.replaced);
        for &(local, before) in &replaced {
            self.locals[local] = before;
        }
        let read = replaced.into_iter().map(|(local, _)| local);
        read.filter(|&local| local < outer.level).collect()
    }
}

/// Which expressions may go unevaluated where nothing reads them.
pub(super) struct Inert {
    /// Indexed by definition: see [`super::calls::Graph::pure`].
    pub(super) pure: Vec<bool>,
    sequences: Vec<Option<SequenceOperation>>,
    known: HashMap<ExprId, bool>,
}

impl Inert {
    pub(super) fn of(program: &Program, recognised: &Recognised) -> Self {
        Self {
            pure: program.graph().pure(program, recognised),
            sequences: recognised.sequences.clone(),
            known: HashMap::default(),
        }
    }

    fn writes(&self, called: FnId) -> bool {
        matches!(
            self.sequences[called.index()],
            Some(
                SequenceOperation::Replace
                    | SequenceOperation::Append
                    | SequenceOperation::Prepend
                    | SequenceOperation::ReverseOnto
            )
        )
    }

    fn views(&self, called: FnId) -> bool {
        matches!(
            self.sequences[called.index()],
            Some(SequenceOperation::Drop | SequenceOperation::Take)
        )
    }

    pub(super) fn is(&mut self, program: &Program, id: ExprId) -> bool {
        if let Some(&known) = self.known.get(&id) {
            return known;
        }
        let inert = match program.expr(id) {
            Expr::Call(called, _) => self.pure[called.index()],
            Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
                program
                    .bindings(arm.body.bindings)
                    .iter()
                    .chain([&arm.body.tail])
                    .all(|&inner| self.is(program, inner))
            }),
            Expr::Atom(..) | Expr::Static(..) | Expr::Con(..) => true,
        };
        self.known.insert(id, inert);
        inert
    }
}

fn plan_body(program: &Program, inert: &mut Inert, body: Body, reads: &mut Reads) -> PlannedBody {
    let bindings = program.bindings(body.bindings);
    let base = reads.level;
    reads.level += bindings.len();
    let mut tail = plan_expr(program, inert, body.tail, reads, bindings.len(), None);
    let mut retained: Vec<Option<PlannedExpr>> = (0..bindings.len()).map(|_| None).collect();
    let mut sites = vec![None; bindings.len()];
    let mut writes = Writes::new(program, bindings, base);
    for (index, &id) in bindings.iter().enumerate().rev() {
        let read = match reads.pop() {
            Read::InArm { site, .. } if writes.follow(inert, id, site) => Read::Here,
            read => read,
        };
        match (read, inert.is(program, id)) {
            (Read::Unread, true) => {}
            (Read::InArm { site, arm }, true) => {
                sites[index] = Some(site);
                let planned = plan_expr(program, inert, id, reads, index, Some((site, arm)));
                let reader = reader(&mut retained, &mut tail, site);
                reader.arms[arm].sunk.push((base + index, planned));
            }
            _ => {
                sites[index] = Some(index);
                writes.add(inert, index);
                retained[index] = Some(plan_expr(program, inert, id, reads, index, None));
            }
        }
    }
    let (order, emptying) = Order::new(program, body, base, sites).planned(program, inert);
    let planned = PlannedBody {
        sunk: vec![],
        bindings: retained,
        order,
        emptied: vec![],
        tail,
    };
    planned.emptying(emptying)
}

/// The binding kept at `site`, or the tail after them all.
fn reader<'a>(
    retained: &'a mut [Option<PlannedExpr>],
    tail: &'a mut PlannedExpr,
    site: usize,
) -> &'a mut PlannedExpr {
    retained.get_mut(site).map_or(tail, |binding| {
        binding.as_mut().expect("a binding with arms is kept")
    })
}

/// The writes that a body keeps, found from the last to the first.
struct Writes<'a> {
    program: &'a Program,
    bindings: &'a [ExprId],
    base: usize,
    /// The index of each, and a sequence passed to it.
    found: Vec<(usize, Local)>,
}

impl<'a> Writes<'a> {
    const fn new(program: &'a Program, bindings: &'a [ExprId], base: usize) -> Self {
        Self {
            program,
            bindings,
            base,
            found: vec![],
        }
    }

    fn add(&mut self, inert: &Inert, index: usize) {
        if let Expr::Call(called, args) = self.program.expr(self.bindings[index])
            && inert.writes(called)
        {
            for &Atom(passed) in self.program.atoms(args) {
                self.found.push((index, self.viewed(inert, passed)));
            }
        }
    }

    /// Whether `id` reads an element of a sequence that is written after it
    /// and before `site`.
    fn follow(&self, inert: &Inert, id: ExprId, site: usize) -> bool {
        let read = match self.program.expr(id) {
            Expr::Call(called, args) if inert.views(called) => self.program.atoms(args)[0],
            Expr::Match(value, _) if selects(self.program, id) => value,
            _ => return false,
        };
        let sequence = self.viewed(inert, read.0);
        self.found
            .iter()
            .any(|&(write, written)| write < site && written == sequence)
    }

    /// The sequence that `local` is a view of, or itself.
    fn viewed(&self, inert: &Inert, local: Local) -> Local {
        let binding = local
            .index()
            .checked_sub(self.base)
            .and_then(|at| self.bindings.get(at));
        match binding.map(|&id| self.program.expr(id)) {
            Some(Expr::Call(called, args)) if inert.views(called) => {
                self.viewed(inert, self.program.atoms(args)[0].0)
            }
            _ => local,
        }
    }
}

/// Whether evaluating `id` only selects among values and builds small ones.
fn selects(program: &Program, id: ExprId) -> bool {
    match program.expr(id) {
        Expr::Atom(..) | Expr::Static(..) | Expr::Con(..) => true,
        Expr::Call(..) => false,
        Expr::Match(_, arms) => program.arms(arms).iter().all(|arm| {
            let bindings = program.bindings(arm.body.bindings).iter();
            bindings
                .chain([&arm.body.tail])
                .all(|&inner| selects(program, inner))
        }),
    }
}

impl PlannedBody {
    fn emptying(mut self, emptying: Emptying) -> Self {
        for (within, empty) in emptying {
            let Some((site, arm)) = within else {
                self.emptied.push(empty);
                continue;
            };
            let writer = reader(&mut self.bindings, &mut self.tail, site);
            writer.arms[arm].emptied.push(empty);
        }
        self
    }
}

fn plan_expr(
    program: &Program,
    inert: &mut Inert,
    id: ExprId,
    reads: &mut Reads,
    site: usize,
    within: Option<(usize, usize)>,
) -> PlannedExpr {
    let here = within.map_or(Read::Here, |(site, arm)| Read::InArm { site, arm });
    let mut children = vec![];
    match program.expr(id) {
        Expr::Atom(a) => reads.add(a.0.index(), here),
        Expr::Static(..) => {}
        Expr::Con(_, args) | Expr::Call(_, args) => {
            for &a in program.atoms(args) {
                reads.add(a.0.index(), here);
            }
        }
        Expr::Match(value, arms) => {
            reads.add(value.0.index(), here);
            for (index, arm) in program.arms(arms).iter().enumerate() {
                let in_arm = within.map_or(Read::InArm { site, arm: index }, |_| here);
                let outer = reads.enter(program.fields(arm.ctor).len());
                let plan = plan_body(program, inert, arm.body, reads);
                for captured in reads.leave(outer) {
                    reads.add(captured, in_arm);
                }
                children.push(plan);
            }
        }
    }
    PlannedExpr { id, arms: children }
}

#[derive(Clone, Copy)]
struct UpdatedBinding {
    index: usize,
    updated_local: usize,
}

#[derive(Clone, Copy)]
struct ReplacementSite {
    order: usize,
    binding: usize,
    expr: ExprId,
    arm: Option<Arm>,
}

struct ViewReads {
    last: usize,
    locals: Vec<usize>,
}

struct Order {
    bindings: Vec<ExprId>,
    tail: ExprId,
    base: usize,
    sites: Vec<Option<usize>>,
    /// The outer locals each binding reads, with those of what is sunk into
    /// it. Only a body that writes a sequence asks.
    reads: OnceCell<Vec<Vec<usize>>>,
    /// The same of the tail, which can be the rest of a long body.
    read_by_tail: OnceCell<Vec<usize>>,
}

impl Order {
    fn new(program: &Program, body: Body, base: usize, sites: Vec<Option<usize>>) -> Self {
        Self {
            bindings: program.bindings(body.bindings).to_vec(),
            tail: body.tail,
            base,
            sites,
            reads: OnceCell::new(),
            read_by_tail: OnceCell::new(),
        }
    }

    /// What the binding at `index` reads, or the tail after them all.
    fn reads(&self, program: &Program, index: usize) -> &[usize] {
        let tail = self.bindings.len();
        if index == tail {
            return self.read_by_tail.get_or_init(|| {
                let mut reads = vec![];
                free_reads(program, self.tail, self.base + tail, &mut reads);
                for (index, &id) in self.bindings.iter().enumerate() {
                    if self.sites[index] == Some(tail) {
                        free_reads(program, id, self.base + index, &mut reads);
                    }
                }
                reads
            });
        }
        let reads = self.reads.get_or_init(|| {
            let mut reads = vec![vec![]; tail];
            for (index, &id) in self.bindings.iter().enumerate() {
                if let Some(reads) = self.sites[index].and_then(|site| reads.get_mut(site)) {
                    free_reads(program, id, self.base + index, reads);
                }
            }
            reads
        });
        &reads[index]
    }

    fn tail_reads(&self, program: &Program, local: usize) -> bool {
        self.reads(program, self.bindings.len()).contains(&local)
    }

    /// Move dependent reads before a sequence write when possible so the write
    /// can reuse the buffer.
    fn reads_first(&self, program: &Program, inert: &mut Inert) -> Vec<usize> {
        let retained: Vec<usize> = (0..self.bindings.len())
            .filter(|&index| self.sites[index] == Some(index))
            .collect();
        let mut order = retained.clone();
        for &write in &retained {
            let Expr::Call(called, args) = program.expr(self.bindings[write]) else {
                continue;
            };
            if !inert.writes(called) {
                continue;
            }
            for &Atom(written) in program.atoms(args) {
                let written = written.index();
                let update = UpdatedBinding {
                    index: write,
                    updated_local: written,
                };
                if let Some(moved) = self.moved(program, inert, &order, update)
                    && !self.tail_reads(program, written)
                {
                    let at = order
                        .iter()
                        .position(|&index| index == write)
                        .expect("kept");
                    let rest = order[at..].iter().filter(|index| !moved.contains(index));
                    let mut reordered = order[..at].to_vec();
                    reordered.extend(order[at..].iter().filter(|index| moved.contains(index)));
                    reordered.extend(rest);
                    order = reordered;
                }
            }
        }
        order
    }

    fn moved(
        &self,
        program: &Program,
        inert: &mut Inert,
        order: &[usize],
        update: UpdatedBinding,
    ) -> Option<Vec<usize>> {
        let at = order.iter().position(|&index| index == update.index)?;
        let mut dependent_locals = vec![update.updated_local];
        let mut moved: Vec<usize> = vec![];
        let mut next = 0;
        loop {
            for &index in &order[at + 1..] {
                if !moved.contains(&index)
                    && self
                        .reads(program, index)
                        .iter()
                        .any(|r| dependent_locals.contains(r))
                {
                    moved.push(index);
                }
            }
            let Some(&index) = moved.get(next) else {
                break;
            };
            next += 1;
            let id = self.bindings[index];
            if !inert.is(program, id) || writes(program, inert, id, &dependent_locals) {
                return None;
            }
            if let Expr::Call(called, args) = program.expr(id)
                && inert.views(called)
                && program
                    .atoms(args)
                    .first()
                    .is_some_and(|a| dependent_locals.contains(&a.0.index()))
            {
                dependent_locals.push(self.base + index);
                if self.tail_reads(program, self.base + index) {
                    return None;
                }
            }
            self.needed(program, order, at, index, &mut moved)?;
        }
        (!moved.is_empty()).then_some(moved)
    }

    fn planned(&self, program: &Program, inert: &mut Inert) -> (Vec<usize>, Emptying) {
        let order = self.reads_first(program, inert);
        let tail = self.bindings.len();
        let mut emptied = vec![];
        for (at, write) in order.iter().copied().chain([tail]).enumerate() {
            let id = self.bindings.get(write).copied().unwrap_or(self.tail);
            if let Expr::Match(_, arms) = program.expr(id) {
                for (index, &arm) in program.arms(arms).iter().enumerate() {
                    let body = arm.body;
                    let ids = program.bindings(body.bindings).iter().chain([&body.tail]);
                    for &id in ids {
                        let empty = self.emptied(
                            program,
                            inert,
                            &order,
                            ReplacementSite {
                                order: at,
                                binding: write,
                                expr: id,
                                arm: Some(arm),
                            },
                        );
                        emptied.extend(empty.map(|empty| (Some((write, index)), empty)));
                    }
                }
            }
            let empty = self.emptied(
                program,
                inert,
                &order,
                ReplacementSite {
                    order: at,
                    binding: write,
                    expr: id,
                    arm: None,
                },
            );
            emptied.extend(empty.map(|empty| (None, empty)));
        }
        (order, emptied)
    }

    /// Clear the slot only once its view is dead, so the read element's buffer
    /// can be reused on update.
    fn emptied(
        &self,
        program: &Program,
        inert: &Inert,
        order: &[usize],
        site: ReplacementSite,
    ) -> Option<Emptied> {
        let call = |id: ExprId, operation| match program.expr(id) {
            Expr::Call(called, args) if inert.sequences[called.index()] == Some(operation) => {
                Some((called, program.atoms(args)))
            }
            _ => None,
        };
        let (replace, &[sequence, place, Atom(value)]) =
            call(site.expr, SequenceOperation::Replace)?
        else {
            return None;
        };
        if !self.written(program, inert, &site, value.index()) {
            return None;
        }
        let empty = empty_element(program, program.params(replace)[0])?;
        let read = order[..site.order].iter().rposition(|&index| {
            call(self.bindings[index], SequenceOperation::Drop)
                .is_some_and(|(_, args)| args == [sequence, place])
        })?;
        let view = self.run_read(program, inert, order, read..site.order);
        let local = sequence.0.index();
        let tail = self.bindings.len();
        let mut later = order[view.last + 1..].iter().copied().chain([tail]);
        let mut others =
            later.any(|index| index != site.binding && self.reads(program, index).contains(&local));
        let reads = self.reads(program, site.binding);
        others |= reads.iter().any(|r| view.locals.contains(r));
        (!others && !arm_reads(program, &site, local)).then_some(Emptied {
            after: site.arm.is_none().then(|| order[view.last]),
            sequence,
            place,
            replace,
            empty,
        })
    }

    fn written(
        &self,
        program: &Program,
        inert: &Inert,
        site: &ReplacementSite,
        value: usize,
    ) -> bool {
        let (start, bound) = site.arm.map_or((self.base, &self.bindings[..]), |arm| {
            let fields = program.fields(arm.ctor).len();
            (
                self.base + site.binding + fields,
                program.bindings(arm.body.bindings),
            )
        });
        let bound = value.checked_sub(start).and_then(|at| bound.get(at));
        bound.is_some_and(
            |&id| matches!(program.expr(id), Expr::Call(called, _) if inert.writes(called)),
        )
    }

    fn run_read(
        &self,
        program: &Program,
        inert: &Inert,
        order: &[usize],
        range: std::ops::Range<usize>,
    ) -> ViewReads {
        let read = range.start;
        let mut dependent_locals = vec![self.base + order[read]];
        let mut after = read;
        for (between, &index) in order.iter().enumerate().take(range.end).skip(read + 1) {
            if self
                .reads(program, index)
                .iter()
                .any(|r| dependent_locals.contains(r))
            {
                after = between;
                if let Expr::Call(called, _) = program.expr(self.bindings[index])
                    && inert.views(called)
                {
                    dependent_locals.push(self.base + index);
                }
            }
        }
        ViewReads {
            last: after,
            locals: dependent_locals,
        }
    }

    fn needed(
        &self,
        program: &Program,
        order: &[usize],
        at: usize,
        index: usize,
        moved: &mut Vec<usize>,
    ) -> Option<()> {
        for &read in self.reads(program, index) {
            let Some(site) = read.checked_sub(self.base).and_then(|at| self.sites[at]) else {
                continue;
            };
            if site == index || moved.contains(&site) {
                continue;
            }
            let place = order.iter().position(|&other| other == site)?;
            if place == at {
                return None;
            }
            if place > at {
                moved.push(site);
            }
        }
        Some(())
    }
}

fn arm_reads(program: &Program, site: &ReplacementSite, local: usize) -> bool {
    let mut other_arm_reads = vec![];
    if let Some(Arm { body, .. }) = site.arm {
        for &other in program.bindings(body.bindings).iter().chain([&body.tail]) {
            if other != site.expr {
                free_reads(program, other, local + 1, &mut other_arm_reads);
            }
        }
    }
    other_arm_reads.contains(&local)
}

fn empty_element(program: &Program, list: TypeId) -> Option<Vec<CtorId>> {
    let TypeShape::Sequence { mut element, .. } = type_shape(program, list) else {
        return None;
    };
    let mut empty = vec![];
    loop {
        match type_shape(program, element) {
            TypeShape::Sequence { empty: nothing, .. } => {
                empty.push(nothing);
                return Some(empty);
            }
            TypeShape::Wrapper { constructor, field } => {
                empty.push(constructor);
                element = field;
            }
            _ => return None,
        }
    }
}

fn free_reads(program: &Program, id: ExprId, limit: usize, out: &mut Vec<usize>) {
    let mut read = |Atom(local): Atom| {
        if local.index() < limit && !out.contains(&local.index()) {
            out.push(local.index());
        }
    };
    match program.expr(id) {
        Expr::Atom(a) => read(a),
        Expr::Static(..) => {}
        Expr::Con(_, args) | Expr::Call(_, args) => {
            program.atoms(args).iter().for_each(|&a| read(a));
        }
        Expr::Match(value, arms) => {
            read(value);
            for arm in program.arms(arms) {
                let body = arm.body;
                for &inner in program.bindings(body.bindings).iter().chain([&body.tail]) {
                    free_reads(program, inner, limit, out);
                }
            }
        }
    }
}

fn writes(program: &Program, inert: &Inert, id: ExprId, written: &[usize]) -> bool {
    match program.expr(id) {
        Expr::Call(called, args) => {
            inert.writes(called)
                && program
                    .atoms(args)
                    .iter()
                    .any(|a| written.contains(&a.0.index()))
        }
        Expr::Match(_, arms) => program.arms(arms).iter().any(|arm| {
            let body = arm.body;
            program
                .bindings(body.bindings)
                .iter()
                .chain([&body.tail])
                .any(|&inner| writes(program, inert, inner, written))
        }),
        Expr::Atom(..) | Expr::Static(..) | Expr::Con(..) => false,
    }
}

struct Rewrite<'a> {
    source: &'a Program,
    terms: TermArena,
    // Copying protected equations is context-free, unlike liveness rewriting.
    copied: HashMap<ExprId, ExprId>,
}

impl Rewrite<'_> {
    /// Write a body whose locals follow `locals`, which it leaves as they
    /// were.
    fn body(
        &mut self,
        mut plan: PlannedBody,
        locals: &mut Vec<Option<Atom>>,
        mut level: usize,
    ) -> Body {
        let start = locals.len();
        let sunk = plan.sunk.iter().map(|&(local, _)| local);
        let emptied = plan.emptied.iter().map(|empty| empty.sequence.0.index());
        let replaced: Vec<_> = sunk
            .chain(emptied)
            .filter(|&local| local < start)
            .map(|local| (local, locals[local]))
            .collect();
        let mut bindings = vec![];
        // Preserve the relative order of bindings sunk from the enclosing body.
        for (local, sunk) in plan.sunk.into_iter().rev() {
            let value = self.binding(sunk, locals, local, &mut bindings, &mut level);
            locals[local] = Some(value);
        }
        level = self.empty(&plan.emptied, None, locals, &mut bindings, level);
        for index in plan.order {
            let binding = plan.bindings[index]
                .take()
                .expect("an ordered binding is kept");
            let local = start + index;
            if locals.len() <= local {
                locals.resize(local + 1, None);
            }
            let value = self.binding(binding, locals, local, &mut bindings, &mut level);
            locals[local] = Some(value);
            level = self.empty(&plan.emptied, Some(index), locals, &mut bindings, level);
        }
        let tail_place = self.source.terms.place(plan.tail.id);
        locals.resize(start + plan.bindings.len(), None);
        let expr = self.expr(plan.tail, locals, start + plan.bindings.len(), level);
        locals.truncate(start);
        for (local, before) in replaced {
            locals[local] = before;
        }
        let tail = match expr {
            Expr::Atom(result) if result.0.index() + 1 == level && !bindings.is_empty() => {
                bindings.pop().expect("the last binding")
            }
            _ => self.terms.push_at(expr, tail_place),
        };
        self.terms.store_body(&bindings, tail)
    }

    fn binding(
        &mut self,
        plan: PlannedExpr,
        locals: &mut Vec<Option<Atom>>,
        visible: usize,
        bindings: &mut Vec<ExprId>,
        level: &mut usize,
    ) -> Atom {
        if let Expr::Atom(atom) = self.source.expr(plan.id) {
            return local(locals, atom);
        }
        let place = self.source.terms.place(plan.id);
        let expr = self.expr(plan, locals, visible, *level);
        bindings.push(self.terms.push_at(expr, place));
        let atom = Atom(Local::at(*level));
        *level += 1;
        atom
    }

    fn empty(
        &mut self,
        emptied: &[Emptied],
        after: Option<usize>,
        locals: &mut [Option<Atom>],
        bindings: &mut Vec<ExprId>,
        mut level: usize,
    ) -> usize {
        for empty in emptied.iter().filter(|empty| empty.after == after) {
            let mut element = None;
            for &ctor in empty.empty.iter().rev() {
                let args = self.terms.store_atoms(element.into_iter());
                bindings.push(self.terms.push(Expr::Con(ctor, args)));
                element = Some(Atom(Local::at(level)));
                level += 1;
            }
            let mut args = vec![local(locals, empty.sequence), local(locals, empty.place)];
            args.extend(element);
            let args = self.terms.store_atoms(args.into_iter());
            bindings.push(self.terms.push(Expr::Call(empty.replace, args)));
            locals[empty.sequence.0.index()] = Some(Atom(Local::at(level)));
            level += 1;
        }
        level
    }

    /// Write an expression that reads the first `visible` of `locals`.
    fn expr(
        &mut self,
        plan: PlannedExpr,
        locals: &mut Vec<Option<Atom>>,
        visible: usize,
        level: usize,
    ) -> Expr {
        match self.source.expr(plan.id) {
            Expr::Atom(a) => Expr::Atom(local(locals, a)),
            value @ Expr::Static(..) => value,
            Expr::Con(ctor, args) => Expr::Con(ctor, self.args(args, locals)),
            Expr::Call(called, args) => Expr::Call(called, self.args(args, locals)),
            Expr::Match(value, arms) => {
                let later = locals.split_off(visible);
                let mut found = vec![];
                for (arm, body) in self.source.arms(arms).iter().zip(plan.arms) {
                    let fields = self.source.fields(arm.ctor).len();
                    locals.extend((0..fields).map(|at| Some(Atom(Local::at(level + at)))));
                    found.push(Arm {
                        ctor: arm.ctor,
                        body: self.body(body, locals, level + fields),
                    });
                    locals.truncate(visible);
                }
                locals.extend(later);
                Expr::Match(local(locals, value), self.terms.store_arms(&found))
            }
        }
    }

    fn args(&mut self, args: Range, locals: &[Option<Atom>]) -> Range {
        self.terms
            .store_atoms(self.source.atoms(args).iter().map(|&a| local(locals, a)))
    }

    fn copy_body(&mut self, body: Body) -> Body {
        let bindings: Vec<_> = self
            .source
            .bindings(body.bindings)
            .iter()
            .map(|&id| self.copy_expr(id))
            .collect();
        let tail = self.copy_expr(body.tail);
        self.terms.store_body(&bindings, tail)
    }

    fn copy_expr(&mut self, id: ExprId) -> ExprId {
        if let Some(&copied) = self.copied.get(&id) {
            return copied;
        }
        let expr = match self.source.expr(id) {
            value @ (Expr::Atom(_) | Expr::Static(..)) => value,
            Expr::Con(ctor, args) => Expr::Con(ctor, self.copy_args(args)),
            Expr::Call(called, args) => Expr::Call(called, self.copy_args(args)),
            Expr::Match(value, arms) => {
                let arms: Vec<_> = self
                    .source
                    .arms(arms)
                    .iter()
                    .map(|arm| Arm {
                        ctor: arm.ctor,
                        body: self.copy_body(arm.body),
                    })
                    .collect();
                Expr::Match(value, self.terms.store_arms(&arms))
            }
        };
        let copied = self.terms.push_at(expr, self.source.terms.place(id));
        self.copied.insert(id, copied);
        copied
    }

    fn copy_args(&mut self, args: Range) -> Range {
        self.terms
            .store_atoms(self.source.atoms(args).iter().copied())
    }
}

fn local(locals: &[Option<Atom>], a: Atom) -> Atom {
    locals[a.0.index()].expect("a retained expression reads only live locals")
}
