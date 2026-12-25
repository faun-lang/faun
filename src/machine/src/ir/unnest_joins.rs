//! Adds the pieces of a text directly to a loop's text, without joining them
//! first.
//!
//! A loop that adds a template to a text would join the template's pieces in a
//! buffer of their own, copy that to the end of the text, and free it.
//!
//! ```text
//! row = extend "<li>", name               out = extend out, "<li>"
//! row = extend row, "</li>"               out = extend out, name
//! out = extend out, row                   out = extend out, "</li>"
//! ```
//!
//! A loop that puts separators between its rows returns the first row without
//! adding it to anything. In that case, the arm for the first row builds the
//! row, and the other arm adds the pieces to the text.
//!
//! A row with many pieces is left whole, because one routine can write them all
//! at once. If the program has that routine, rows that contain numbers are left
//! whole too, because the routine formats a number in place.
//!
//! This is only done for a list that the loop itself extends. Another list may
//! be shared, and would be copied for the first piece. A join could instead
//! have written it in front of the longer piece.

use std::cell::OnceCell;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::fronts::{PAYING_PIECES, byte_shape, observable};
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, BufferSlice, Builder, Class, Op, Program, RegionId, ShapeId, Terminator, ValueId,
};

/// Rewrites the joins in `source` whose pieces can be added directly to a
/// loop's list. Returns `None` if there are none.
#[must_use]
pub(super) fn unnest_joins(source: &Program) -> Option<Program> {
    if !source
        .ops
        .iter()
        .any(|op| matches!(op, Op::BufferExtend { .. }))
    {
        return None;
    }
    let mut found = Found::default();
    for body in source.bodies() {
        found.region(source, body);
    }
    if !found.has_nested() {
        return None;
    }
    let reader = Reader {
        source,
        definitions: &source.definitions(),
        uses: &source.use_counts(),
        accumulators: &super::accumulators::accumulators(source),
        has_routine: OnceCell::new(),
        found: &found,
    };
    let mut plans = Plans::default();
    for &result in &found.order {
        plans.join(&reader, result);
    }
    (!plans.pieces.is_empty()).then(|| rewrite::rebuild(source, &mut plans))
}

/// A list made by adding `piece` after `onto`.
struct Join {
    onto: BufferSlice,
    piece: BufferSlice,
    shape: ShapeId,
    start: ValueId,
    region: RegionId,
    /// How many effects come before the join.
    effects: usize,
}

/// Every join of bytes, and the regions that pass on its result.
#[derive(Default)]
struct Found {
    /// Keyed by the resulting buffer.
    joins: HashMap<ValueId, Join>,
    /// The resulting buffers, in program order.
    order: Vec<ValueId>,
    /// The regions whose terminator passes on a join's buffer.
    exits: HashMap<ValueId, Vec<RegionId>>,
    /// The region that contains each arm.
    outer: HashMap<RegionId, RegionId>,
    effects: usize,
}

impl Found {
    fn region(&mut self, source: &Program, region: RegionId) {
        for (&op, results) in source.walk(region) {
            match op {
                Op::BufferExtend { operands, shape } if byte_shape(source, shape) => {
                    let args = source.values(operands);
                    let join = Join {
                        onto: BufferSlice::read(args),
                        piece: BufferSlice::read(&args[3..]),
                        shape,
                        start: results[1],
                        region,
                        effects: self.effects,
                    };
                    self.joins.insert(results[0], join);
                    self.order.push(results[0]);
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    for arm in [then_region, else_region] {
                        self.outer.insert(arm, region);
                        self.region(source, arm);
                    }
                }
                // Counting an effect on each side of a loop keeps a join before
                // it from being rebuilt inside it.
                Op::Loop { body, .. } => {
                    self.effects += 1;
                    self.region(source, body);
                    self.effects += 1;
                }
                _ if observable(source, op) => self.effects += 1,
                _ => {}
            }
        }
        self.leave(source, region);
    }

    fn leave(&mut self, source: &Program, region: RegionId) {
        for value in source.outgoing(region) {
            if let Some(join) = self.joins.get(value)
                && join.effects == self.effects
            {
                self.exits.entry(*value).or_default().push(region);
            }
        }
    }

    fn has_nested(&self) -> bool {
        self.joins
            .values()
            .any(|join| self.joins.contains_key(&join.piece.buffer))
    }
}

struct Pieces {
    /// In order.
    kept: Vec<BufferSlice>,
    unbuilt: Vec<ValueId>,
    /// The arm that passes on the pieces as one text.
    handed_on: Option<RegionId>,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    accumulators: &'a HashSet<ValueId>,
    /// Whether some row is long enough for the routine that writes many pieces.
    has_routine: OnceCell<bool>,
    found: &'a Found,
}

impl Reader<'_> {
    /// Returns the pieces of the text that `join` adds to a loop's own list, or
    /// `None` if they shouldn't be added one by one.
    fn pieces(&self, join: &Join) -> Option<Pieces> {
        let joins = &self.found.joins;
        let mut list = join.onto.buffer;
        while let Some(earlier) = joins.get(&list) {
            list = earlier.onto.buffer;
        }
        if !self.accumulators.contains(&list) {
            return None;
        }
        let pieces = self.taken_apart(join.piece, join, self.handed_on(join));
        let is_nested = !pieces.unbuilt.is_empty();
        // A piece of the list itself would force a copy, because the list grows
        // while the piece is read.
        let is_read = pieces.kept.iter().any(|piece| piece.buffer == list);
        (is_nested && !is_read && !self.suits_routine(&pieces.kept)).then_some(pieces)
    }

    /// Returns whether these pieces are better written by the routine that
    /// writes many at once.
    fn suits_routine(&self, pieces: &[BufferSlice]) -> bool {
        pieces.len() >= PAYING_PIECES
            || pieces.iter().any(|piece| self.is_number(piece.buffer))
                && *self
                    .has_routine
                    .get_or_init(|| self.found.joins.values().any(|join| self.is_long(join)))
    }

    fn is_long(&self, join: &Join) -> bool {
        let starts = self.taken_apart(join.onto, join, None).kept;
        let ends = self.taken_apart(join.piece, join, None).kept;
        starts.len() + ends.len() >= PAYING_PIECES
            && matches!(self.definitions.op(starts[0].buffer), Some(Op::Known(_)))
    }

    /// Returns whether `buffer` holds the digits of a number, with or without a
    /// sign.
    fn is_number(&self, buffer: ValueId) -> bool {
        let formats = |op: &Op| {
            matches!(*op, Op::Call { function, .. }
                if self.source.function(function).contract.prepends_decimal)
        };
        match self.definitions.op(buffer) {
            Some(Op::If {
                then_region,
                else_region,
                ..
            }) => [then_region, else_region]
                .into_iter()
                .all(|arm| self.source.ops(arm).iter().any(formats)),
            Some(op) => formats(&op),
            None => false,
        }
    }

    /// Splits `whole` into its pieces. A join is only taken apart if nothing
    /// but `join` reads its result. The outermost one may also be read by the
    /// arm `handed_on`.
    fn taken_apart(&self, whole: BufferSlice, join: &Join, handed_on: Option<RegionId>) -> Pieces {
        let mut pieces = Pieces {
            kept: Vec::new(),
            unbuilt: Vec::new(),
            handed_on,
        };
        let mut left = vec![whole];
        while let Some(piece) = left.pop() {
            let is_outermost = pieces.unbuilt.is_empty() && pieces.kept.is_empty();
            let readers = 1 + usize::from(is_outermost && pieces.handed_on.is_some());
            if let Some(inner) = self.found.joins.get(&piece.buffer)
                && inner.shape == join.shape
                && inner.effects == join.effects
                && self.is_whole(inner, piece)
                && [piece.buffer, piece.start]
                    .iter()
                    .all(|value| self.uses[value.index()] == readers)
            {
                pieces.unbuilt.push(piece.buffer);
                left.extend([inner.piece, inner.onto]);
            } else {
                pieces.kept.push(piece);
            }
        }
        pieces
    }

    /// Returns the arm that passes on the text that `join` adds, if there is
    /// exactly one and it doesn't contain `join`.
    fn handed_on(&self, join: &Join) -> Option<RegionId> {
        let &[arm] = &self.found.exits.get(&join.piece.buffer)?[..] else {
            return None;
        };
        let mut region = join.region;
        while region != arm {
            let Some(&outer) = self.found.outer.get(&region) else {
                return Some(arm);
            };
            region = outer;
        }
        None
    }

    /// Returns whether `piece` is the whole result of `join`.
    fn is_whole(&self, join: &Join, piece: BufferSlice) -> bool {
        let lengths = [join.onto.len, join.piece.len];
        let is_sum = match self.definitions.op(piece.len) {
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) => self.source.are_same(lengths, [left, right]),
            Some(Op::Constant { value }) => {
                let [onto, piece] = lengths.map(|len| self.source.constant_value(len));
                onto.zip(piece).and_then(|(a, b)| a.checked_add(b)) == Some(value)
            }
            _ => false,
        };
        is_sum && join.start == piece.start
    }
}

#[derive(Default)]
struct Plans {
    /// The pieces to add to a loop's list, keyed by the resulting buffer.
    pieces: HashMap<ValueId, Vec<BufferSlice>>,
    /// The buffers that are no longer built in their old place.
    unbuilt: HashSet<ValueId>,
    /// The text that an arm builds to pass on, keyed by the position of its
    /// terminator's values.
    handed_on: HashMap<u32, HandedOn>,
}

struct HandedOn {
    /// The old buffer and start of the text.
    answers: [ValueId; 2],
    pieces: Vec<BufferSlice>,
    shape: ShapeId,
}

impl Plans {
    fn join(&mut self, reader: &Reader<'_>, result: ValueId) {
        let join = &reader.found.joins[&result];
        let Some(pieces) = reader.pieces(join) else {
            return;
        };
        // A piece may be a buffer that an earlier plan took apart, or that is
        // now built in another arm. It can't be read here.
        let is_unbuilt = |piece: &BufferSlice| self.unbuilt.contains(&piece.buffer);
        if pieces.kept.iter().any(is_unbuilt) {
            return;
        }
        if let Some(arm) = pieces.handed_on
            && let Some(end) = reader.source.region(arm).terminator
        {
            let handed_on = HandedOn {
                answers: [join.piece.buffer, join.piece.start],
                pieces: pieces.kept.clone(),
                shape: join.shape,
            };
            self.handed_on.insert(end.values.start(), handed_on);
        }
        self.unbuilt.extend(pieces.unbuilt);
        self.pieces.insert(result, pieces.kept);
    }
}

impl Pass for Plans {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::BufferExtend { operands, shape } = op else {
            return false;
        };
        if self.unbuilt.contains(&results[0]) {
            return true;
        }
        let Some(pieces) = self.pieces.get(&results[0]) else {
            return false;
        };
        let list = renamed(
            rebuild,
            BufferSlice::read(rebuild.source().values(operands)),
        );
        let added = add(rebuild, b, list, pieces, shape);
        rebuild.stands_for(results[0], added.buffer);
        rebuild.stands_for(results[1], added.start);
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, end: Terminator) -> bool {
        let Some(HandedOn {
            answers,
            pieces,
            shape,
        }) = self.handed_on.get(&end.values.start())
        else {
            return false;
        };
        let first = renamed(rebuild, pieces[0]);
        let built = add(rebuild, b, first, &pieces[1..], *shape);
        rebuild.stands_for(answers[0], built.buffer);
        rebuild.stands_for(answers[1], built.start);
        b.leave_as(end, &rebuild.args(end.values));
        true
    }
}

fn renamed(rebuild: &Rebuild<'_>, slice: BufferSlice) -> BufferSlice {
    BufferSlice::read(&slice.operands().map(|value| rebuild.value(value)))
}

/// Adds each of `pieces` to the end of `list`.
fn add(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    mut list: BufferSlice,
    pieces: &[BufferSlice],
    shape: ShapeId,
) -> BufferSlice {
    for &piece in pieces {
        let piece = renamed(rebuild, piece);
        let [buffer, start] = b.buffer_extend(list, piece, shape);
        let len = b.binary_at(Class::Word, Binary::Add, list.len, piece.len);
        list = BufferSlice::new(buffer, start, len);
    }
    list
}
