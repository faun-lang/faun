//! Move reads of a list in front of the call that changes it, so that the call
//! can reuse the list's memory.

use std::cell::OnceCell;

use rustc_hash::FxHashMap as HashMap;

use super::super::SequenceOperation;
use super::super::index::{BitSet, Pool};
use super::super::inert::Inert;
use super::super::recognised::Recognised;
use super::super::walk::{nested, operands};
use super::super::{Body, Expr, ExprId, Local, Program};
use super::{Fate, Position, Site};

/// Finds the list that an operation changes or takes a part of.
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

    /// The argument that `which` selects, if `id` calls a list operation.
    fn passed(self, id: ExprId, which: fn(SequenceOperation) -> Option<usize>) -> Option<Local> {
        let Expr::Call(called, args) = self.program.expr(id) else {
            return None;
        };
        let at = which(self.recognised.sequence(called)?)?;
        Some(self.program.atoms(args)[at].0)
    }

    /// The list that `id` changes, such as `list` in `append(list, x)`.
    fn written(self, id: ExprId) -> Option<Local> {
        self.passed(id, SequenceOperation::written)
    }

    /// The list that `id` returns a part of, such as `list` in `drop(list, n)`.
    /// The two share memory.
    fn viewed(self, id: ExprId) -> Option<Local> {
        self.passed(id, SequenceOperation::viewed)
    }

    /// The list in a `drop` or `take`, or the value matched by a match that
    /// makes no calls, which may not be a list.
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

/// A body of the old program. `base` is the local of its first binding.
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

    /// The position of the binding `local`, or `None` if it was bound outside
    /// this body.
    fn position(self, local: Local) -> Option<Position> {
        let at = local.since(self.base)?;
        (at < self.bindings.len()).then(|| Position::at(at))
    }

    /// Follow `drop` and `take` back to the list they started from. After
    /// `rest = drop(list, 1)` and `last = drop(rest, 1)`, this returns `list` for
    /// all three. It stops at a local bound outside this body.
    fn whole(self, mut local: Local) -> Local {
        while let Some(at) = self.position(local)
            && let Some(list) = self.lists.viewed(self.binding(at))
        {
            local = list;
        }
        local
    }
}

/// The kept bindings that call an operation such as `append`, last one first.
/// Calls inside arms are not included.
pub(super) struct Writes<'a> {
    body: BodyAt<'a>,
    found: Vec<Write>,
}

struct Write {
    at: Position,
    /// As returned by [`BodyAt::whole`].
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

    /// Whether `id` is an [element read](Lists::element_read) of a list that a
    /// call before `site` changes. Moving `id` to `site` would make that call
    /// copy the list.
    pub(super) fn come_between(&self, id: ExprId, site: Site) -> bool {
        !self.found.is_empty()
            && self.body.lists.element_read(id).is_some_and(|read| {
                let list = self.body.whole(read);
                self.found
                    .iter()
                    .any(|write| Site::Binding(write.at) < site && write.list == list)
            })
    }

    /// The kept bindings in their new order.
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
            // Most calls have nothing to move, and the rest of the loop is slow.
            if !uses.readers(write.list).any(|reader| places.0[reader] > at) {
                continue;
            }
            if let Some(first) = uses.before_write(write, &order[at + 1..], inert) {
                // The sort is stable, so the moved bindings keep their order, and
                // so do the others.
                order[at..].sort_by_key(|&position| !first.contains(position));
                places = Places::of(&order, fates.len());
            }
        }
        order
    }
}

/// What a kept binding or the tail uses, including the bindings that move into
/// its arms.
#[derive(Default)]
struct Use {
    reads: Vec<Local>,
    /// What it passes to operations that write a list, such as `a` and `b` in
    /// `concat(a, b)`, as returned by [`BodyAt::whole`].
    joins: Vec<Local>,
}

/// The current index of each kept binding in the new order.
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
    /// The bindings that read each list, keyed by [`BodyAt::whole`].
    readers: HashMap<Local, Vec<Position>>,
    /// Computed on demand, because the tail can contain most of a function.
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

    fn readers(&self, list: Local) -> impl Iterator<Item = Position> {
        self.readers.get(&list).into_iter().flatten().copied()
    }

    /// The readers of the list that `write` changes, and everything they depend
    /// on. `None` if one in `later` has an effect, joins the list to another or
    /// uses the result of `write`, or if the tail uses the list.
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
        // Going backwards reaches a binding after everything that depends on it.
        for &position in later.iter().rev() {
            if !moved.contains(position) {
                continue;
            }
            if !inert.is(self.body.binding(position))
                || self.by_binding[position].joins.contains(&write.list)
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

    /// The kept bindings that the binding at `position` uses.
    fn needed(&self, position: Position) -> impl Iterator<Item = Position> {
        let reads = self.by_binding[position].reads.iter();
        reads
            .filter_map(|&read| self.body.position(read))
            .filter(|&needed| self.fates[needed] == Fate::Kept)
    }
}

impl Use {
    /// Add the locals before `level` that `id` uses, and those it joins.
    fn add(&mut self, body: BodyAt<'_>, id: ExprId, level: Local) {
        let program = body.lists.program;
        for inner in nested(program, [id]) {
            let reads = operands(program, inner).map(|atom| atom.0);
            self.reads.extend(reads.filter(|&read| read < level));
            if body.lists.written(inner).is_some() {
                let joined = operands(program, inner).map(|atom| atom.0);
                let joined = joined.filter(|&joined| joined < level);
                self.joins.extend(joined.map(|joined| body.whole(joined)));
            }
        }
    }
}
