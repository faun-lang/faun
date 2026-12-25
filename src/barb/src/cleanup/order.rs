//! Reads of a list, before the writes to it.

use std::cell::OnceCell;

use super::super::facts::{Recognised, SequenceOperation};
use super::super::index::{BitSet, Pool};
use super::super::inert::Inert;
use super::super::walk::{nested, operands};
use super::super::{Atom, Body, Expr, ExprId, Local, Program};
use super::{Fate, Position, Site};

/// What expressions do with the buffers of lists.
#[derive(Clone, Copy)]
pub(super) struct Lists<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
}

impl<'a> Lists<'a> {
    pub(super) const fn new(program: &'a Program, recognised: &'a Recognised) -> Self {
        Self {
            program,
            recognised,
        }
    }

    /// What `id` is passed where it writes a list: the list, among others.
    fn written(self, id: ExprId) -> &'a [Atom] {
        match self.program.expr(id) {
            Expr::Call(called, args)
                if self.recognised.sequences[called.index()]
                    .is_some_and(SequenceOperation::writes) =>
            {
                self.program.atoms(args)
            }
            _ => &[],
        }
    }

    /// The list whose buffer the result of `id` is a part of.
    fn viewed(self, id: ExprId) -> Option<Local> {
        match self.program.expr(id) {
            Expr::Call(called, args)
                if self.recognised.sequences[called.index()]
                    .is_some_and(SequenceOperation::views) =>
            {
                Some(self.program.atoms(args)[0].0)
            }
            _ => None,
        }
    }

    /// The list whose element `id` may read: it takes a view of it, or a match
    /// takes it apart and works nothing out.
    fn read(self, id: ExprId) -> Option<Local> {
        match self.program.expr(id) {
            Expr::Match(on, _)
                if nested(self.program, [id])
                    .all(|inner| !matches!(self.program.expr(inner), Expr::Call(..))) =>
            {
                Some(on.0)
            }
            _ => self.viewed(id),
        }
    }
}

/// A body being planned, and the level its first binding takes.
#[derive(Clone, Copy)]
pub(super) struct BodyAt<'a> {
    pub lists: Lists<'a>,
    pub bindings: &'a [ExprId],
    pub tail: ExprId,
    pub base: Local,
}

impl<'a> BodyAt<'a> {
    pub(super) fn new(lists: Lists<'a>, body: Body, base: Local) -> Self {
        Self {
            lists,
            bindings: lists.program.bindings(body.bindings),
            tail: body.tail,
            base,
        }
    }

    fn binding(self, position: Position) -> ExprId {
        self.bindings[position.index()]
    }

    fn local(self, position: Position) -> Local {
        self.base.offset(position.index())
    }

    /// The binding that `local` is, where it is one of this body's.
    fn position(self, local: Local) -> Option<Position> {
        let at = local.since(self.base)?;
        (at < self.bindings.len()).then(|| Position::at(at))
    }
}

/// The writes that a body keeps, found from the last to the first.
pub(super) struct Writes<'a> {
    body: BodyAt<'a>,
    found: Vec<Write>,
}

struct Write {
    at: Position,
    /// What it is passed, as a list that is not a view of another.
    list: Local,
}

impl<'a> Writes<'a> {
    pub(super) const fn new(body: BodyAt<'a>) -> Self {
        Self {
            body,
            found: vec![],
        }
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    pub(super) fn add(&mut self, at: Position) {
        for &Atom(passed) in self.body.lists.written(self.body.binding(at)) {
            let list = self.whole(passed);
            self.found.push(Write { at, list });
        }
    }

    /// Whether `id` reads a list that is written after it and before `site`.
    pub(super) fn come_between(&self, id: ExprId, site: Site) -> bool {
        !self.is_empty()
            && self.body.lists.read(id).is_some_and(|read| {
                let list = self.whole(read);
                self.found
                    .iter()
                    .any(|write| Site::Binding(write.at) < site && write.list == list)
            })
    }

    /// The list that `local` is a view of, or itself.
    fn whole(&self, local: Local) -> Local {
        self.body
            .position(local)
            .and_then(|at| self.body.lists.viewed(self.body.binding(at)))
            .map_or(local, |list| self.whole(list))
    }
}

/// The bindings that `fates` keeps, in the order they stand in.
pub(super) fn kept(fates: &Pool<Position, Fate>) -> impl Iterator<Item = Position> {
    fates
        .iter_enumerated()
        .filter(|&(_, &fate)| fate == Fate::Kept)
        .map(|(position, _)| position)
}

/// The bindings that `fates` keeps of `body`, with what reads a list put before
/// a write to it, where that makes the write the last use of the list.
pub(super) fn reads_first(
    body: BodyAt<'_>,
    fates: &Pool<Position, Fate>,
    inert: &mut Inert<'_>,
) -> Vec<Position> {
    let uses = Uses::new(body, fates);
    let mut order: Vec<_> = kept(fates).collect();
    for write in kept(fates) {
        for &Atom(list) in body.lists.written(body.binding(write)) {
            let at = order.iter().position(|&other| other == write);
            let from_write = &mut order[at.expect("every write is in the order")..];
            if let Some(first) = uses.before_write(from_write, list, inert) {
                from_write.sort_by_key(|&position| !first.contains(position));
            }
        }
    }
    order
}

/// The locals from outside each expression of a body that it reads, or that
/// what sinks into it does.
struct Uses<'a> {
    body: BodyAt<'a>,
    fates: &'a Pool<Position, Fate>,
    by_binding: Pool<Position, Vec<Local>>,
    /// Found only where asked for: a tail can hold the rest of a long body.
    by_tail: OnceCell<Vec<Local>>,
}

impl<'a> Uses<'a> {
    fn new(body: BodyAt<'a>, fates: &'a Pool<Position, Fate>) -> Self {
        let mut by_binding: Pool<Position, _> = fates.iter().map(|_| vec![]).collect();
        for (position, &fate) in fates.iter_enumerated() {
            let reader = match fate {
                Fate::Kept => Site::Binding(position),
                Fate::Sunk(arm) => arm.site,
                Fate::Dropped => continue,
            };
            if let Site::Binding(reader) = reader {
                by_binding[reader].extend(outer_reads(body, position));
            }
        }
        Self {
            body,
            fates,
            by_binding,
            by_tail: OnceCell::new(),
        }
    }

    fn by_tail(&self) -> &[Local] {
        self.by_tail.get_or_init(|| {
            let end = self.body.base.offset(self.body.bindings.len());
            let sunk = self
                .fates
                .iter_enumerated()
                .filter(|(_, fate)| matches!(fate, Fate::Sunk(arm) if arm.site == Site::Tail));
            outer_reads_at(self.body.lists.program, self.body.tail, end)
                .chain(sunk.flat_map(|(position, _)| outer_reads(self.body, position)))
                .collect()
        })
    }

    /// Which of `from_write`, a write to `list` and what follows it, to put
    /// before the write: all that reads `list` or a view of it, and what those
    /// need. `None` where nothing does, or where the write would not become
    /// the last use.
    fn before_write(
        &self,
        from_write: &[Position],
        list: Local,
        inert: &mut Inert<'_>,
    ) -> Option<BitSet<Position>> {
        let (&write, later) = from_write.split_first()?;
        let mut readers = self.readers(later, list)?;
        self.add_needed(&mut readers.found, write, later)?;
        let Readers { found, held } = readers;
        let last_use = later
            .iter()
            .all(|&position| !found.contains(position) || self.may_move(position, &held, inert))
            && !self.by_tail().iter().any(|read| held.contains(read));
        last_use.then_some(found)
    }

    /// What of `later` reads `list` or a view of it, if anything does.
    fn readers(&self, later: &[Position], list: Local) -> Option<Readers> {
        let mut found = BitSet::new(self.body.bindings.len());
        let mut held = vec![list];
        let mut any = false;
        // A view comes before what reads it.
        for &position in later {
            let mut reads = self.by_binding[position].iter();
            if !reads.any(|read| held.contains(read)) {
                continue;
            }
            any = true;
            found.insert(position);
            let viewed = self.body.lists.viewed(self.body.binding(position));
            if viewed.is_some_and(|list| held.contains(&list)) {
                held.push(self.body.local(position));
            }
        }
        any.then_some(Readers { found, held })
    }

    /// Add to `moved`, a part of `later`, what it needs, or return `None` where
    /// that is `write`.
    fn add_needed(
        &self,
        moved: &mut BitSet<Position>,
        write: Position,
        later: &[Position],
    ) -> Option<()> {
        // What a binding needs comes before it.
        for &position in later.iter().rev() {
            if !moved.contains(position) {
                continue;
            }
            let reads = self.by_binding[position].iter();
            for needed in reads.filter_map(|&read| self.body.position(read)) {
                if needed == write {
                    return None;
                }
                if self.fates[needed] == Fate::Kept {
                    moved.insert(needed);
                }
            }
        }
        Some(())
    }

    /// Whether the binding at `position` may run before a write to `held`,
    /// which it does not write itself.
    fn may_move(&self, position: Position, held: &[Local], inert: &mut Inert<'_>) -> bool {
        let Lists { program, .. } = self.body.lists;
        let id = self.body.binding(position);
        inert.is(id)
            && !nested(program, [id])
                .flat_map(|inner| self.body.lists.written(inner))
                .any(|written| held.contains(&written.0))
    }
}

/// What reads a list after a write to it.
struct Readers {
    found: BitSet<Position>,
    /// The list, and the views of it among them.
    held: Vec<Local>,
}

/// The locals from outside the binding at `position` that it reads.
fn outer_reads(body: BodyAt<'_>, position: Position) -> impl Iterator<Item = Local> {
    let id = body.binding(position);
    outer_reads_at(body.lists.program, id, body.local(position))
}

/// The locals below `level` that `id`, which stands there, reads.
fn outer_reads_at(program: &Program, id: ExprId, level: Local) -> impl Iterator<Item = Local> {
    nested(program, [id])
        .flat_map(|inner| operands(program, inner))
        .map(|atom| atom.0)
        .filter(move |&local| local < level)
}
