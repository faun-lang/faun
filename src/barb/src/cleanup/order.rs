//! Reads of a list, before the writes to it.

use std::cell::OnceCell;

use rustc_hash::FxHashMap as HashMap;

use super::super::facts::{Recognised, SequenceOperation};
use super::super::index::{BitSet, Pool};
use super::super::inert::Inert;
use super::super::walk::{nested, operands};
use super::super::{Body, Expr, ExprId, Local, Program};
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

    /// What the call `id` passes as the parameter that `which` picks for the
    /// operation called.
    fn passed(self, id: ExprId, which: fn(SequenceOperation) -> Option<usize>) -> Option<Local> {
        let Expr::Call(called, args) = self.program.expr(id) else {
            return None;
        };
        let at = which(self.recognised.sequences[called.index()]?)?;
        Some(self.program.atoms(args)[at].0)
    }

    /// The list that `id` writes.
    fn written(self, id: ExprId) -> Option<Local> {
        self.passed(id, SequenceOperation::written)
    }

    /// The list that the result of `id` is a run of.
    fn viewed(self, id: ExprId) -> Option<Local> {
        self.passed(id, SequenceOperation::viewed)
    }

    /// The list that `id` reads an element of, with little other work: it takes
    /// a run of the list, or it is a match that makes no call.
    fn element_read(self, id: ExprId) -> Option<Local> {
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
    lists: Lists<'a>,
    pub bindings: &'a [ExprId],
    pub tail: ExprId,
    base: Local,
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

    /// The list that `local` is a run of, however many times over, or itself.
    /// They share one buffer.
    fn whole(self, mut local: Local) -> Local {
        while let Some(at) = self.position(local)
            && let Some(list) = self.lists.viewed(self.binding(at))
        {
            local = list;
        }
        local
    }
}

/// The writes that a body keeps, found from the last to the first.
pub(super) struct Writes<'a> {
    body: BodyAt<'a>,
    found: Vec<Write>,
}

struct Write {
    at: Position,
    /// The [whole](BodyAt::whole) list.
    list: Local,
}

impl<'a> Writes<'a> {
    pub(super) const fn new(body: BodyAt<'a>) -> Self {
        Self {
            body,
            found: vec![],
        }
    }

    pub(super) fn add(&mut self, at: Position) {
        if let Some(list) = self.body.lists.written(self.body.binding(at)) {
            let list = self.body.whole(list);
            self.found.push(Write { at, list });
        }
    }

    /// Whether `id` reads an element of a list that is written after it and
    /// before `site`.
    pub(super) fn come_between(&self, id: ExprId, site: Site) -> bool {
        !self.found.is_empty()
            && self.body.lists.element_read(id).is_some_and(|read| {
                let list = self.body.whole(read);
                self.found
                    .iter()
                    .any(|write| Site::Binding(write.at) < site && write.list == list)
            })
    }

    /// The bindings that `fates` keeps, with what reads a list put before a
    /// write to it, where all of it can go there.
    pub(super) fn order(
        &self,
        fates: &Pool<Position, Fate>,
        inert: &mut Inert<'_>,
    ) -> Vec<Position> {
        let kept = fates.iter_enumerated();
        let kept = kept.filter(|&(_, &fate)| fate == Fate::Kept);
        let mut order: Vec<_> = kept.map(|(position, _)| position).collect();
        if self.found.is_empty() {
            return order;
        }
        let uses = Uses::new(self.body, fates);
        let mut places = Places::of(&order, fates.len());
        for write in self.found.iter().rev() {
            let at = places.0[write.at];
            // Most writes have no read to move, which costs only this.
            if !uses.readers(write.list).any(|reader| places.0[reader] > at) {
                continue;
            }
            if let Some(first) = uses.before_write(write, &order[at + 1..], inert) {
                // The sort is stable, so each half stays in order.
                order[at..].sort_by_key(|&position| !first.contains(position));
                places = Places::of(&order, fates.len());
            }
        }
        order
    }
}

/// What a kept binding does with the locals around it, sunk bindings of its
/// arms included.
#[derive(Default)]
struct Use {
    reads: Vec<Local>,
    /// The [whole](BodyAt::whole) lists it writes.
    writes: Vec<Local>,
}

/// Where each kept binding is in the order so far.
struct Places(Pool<Position, usize>);

impl Places {
    fn of(order: &[Position], bindings: usize) -> Self {
        let mut places: Pool<Position, _> = (0..bindings).map(|_| 0).collect();
        for (place, &position) in order.iter().enumerate() {
            places[position] = place;
        }
        Self(places)
    }
}

struct Uses<'a> {
    body: BodyAt<'a>,
    fates: &'a Pool<Position, Fate>,
    by_binding: Pool<Position, Use>,
    /// The bindings that read each [whole](BodyAt::whole) list.
    readers: HashMap<Local, Vec<Position>>,
    /// Found only where asked for: a tail can hold the rest of a long body.
    by_tail: OnceCell<Use>,
}

impl<'a> Uses<'a> {
    fn new(body: BodyAt<'a>, fates: &'a Pool<Position, Fate>) -> Self {
        let mut by_binding: Pool<Position, _> = fates.iter().map(|_| Use::default()).collect();
        for (position, &fate) in fates.iter_enumerated() {
            let reader = match fate {
                Fate::Kept => Site::Binding(position),
                Fate::Sunk(arm) => arm.site,
                Fate::Dropped => continue,
            };
            if let Site::Binding(reader) = reader {
                by_binding[reader].add(body, body.binding(position), body.local(position));
            }
        }
        let mut readers: HashMap<_, Vec<_>> = HashMap::default();
        for (position, found) in by_binding.iter_enumerated() {
            for &read in &found.reads {
                readers.entry(body.whole(read)).or_default().push(position);
            }
        }
        Self {
            body,
            fates,
            by_binding,
            readers,
            by_tail: OnceCell::new(),
        }
    }

    fn by_tail(&self) -> &Use {
        self.by_tail.get_or_init(|| {
            let mut found = Use::default();
            for (position, &fate) in self.fates.iter_enumerated() {
                if matches!(fate, Fate::Sunk(arm) if arm.site == Site::Tail) {
                    let id = self.body.binding(position);
                    found.add(self.body, id, self.body.local(position));
                }
            }
            let end = self.body.base.offset(self.body.bindings.len());
            found.add(self.body, self.body.tail, end);
            found
        })
    }

    /// The bindings that read `list`, or a run of it.
    fn readers(&self, list: Local) -> impl Iterator<Item = Position> {
        self.readers.get(&list).into_iter().flatten().copied()
    }

    /// Which bindings to put before `write`, of `later`, those after it: all
    /// that reads its list, and what those need. `None` where one of them has to
    /// stay, or where the tail reads the list.
    fn before_write(
        &self,
        write: &Write,
        later: &[Position],
        inert: &mut Inert<'_>,
    ) -> Option<BitSet<Position>> {
        let mut moved = BitSet::new(self.body.bindings.len());
        let readers = self.readers(write.list);
        for reader in readers.filter(|&reader| reader != write.at) {
            moved.insert(reader);
        }
        // What a binding needs comes before it.
        for &position in later.iter().rev() {
            if !moved.contains(position) {
                continue;
            }
            if !inert.is(self.body.binding(position))
                || self.by_binding[position].writes.contains(&write.list)
            {
                return None;
            }
            for needed in self.needed(position) {
                if needed == write.at {
                    return None;
                }
                moved.insert(needed);
            }
        }
        let mut tail = self.by_tail().reads.iter();
        (!tail.any(|&read| self.body.whole(read) == write.list)).then_some(moved)
    }

    /// The kept bindings that the one at `position` reads.
    fn needed(&self, position: Position) -> impl Iterator<Item = Position> {
        let reads = self.by_binding[position].reads.iter();
        reads
            .filter_map(|&read| self.body.position(read))
            .filter(|&needed| self.fates[needed] == Fate::Kept)
    }
}

impl Use {
    /// Add what `id`, which stands at `level`, does with the locals before it.
    fn add(&mut self, body: BodyAt<'_>, id: ExprId, level: Local) {
        let program = body.lists.program;
        for inner in nested(program, [id]) {
            let reads = operands(program, inner).map(|atom| atom.0);
            self.reads.extend(reads.filter(|&read| read < level));
            let written = body.lists.written(inner);
            let written = written.filter(|&written| written < level);
            self.writes
                .extend(written.map(|written| body.whole(written)));
        }
    }
}
