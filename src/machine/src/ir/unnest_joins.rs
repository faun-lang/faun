//! Text a loop builds only to add to its own, added a piece at a time.
//!
//! A loop that adds a template to the text it carries joins the template's
//! pieces in a buffer of their own, copies that after the text and throws
//! it away.
//!
//! ```text
//! row = extend "<li>", name               out = extend out, "<li>"
//! row = extend row, "</li>"               out = extend out, name
//! out = extend out, row                   out = extend out, "</li>"
//! ```
//!
//! A loop that puts a separator between rows hands on the first as it is.
//! The arm that does so builds that row, and the other adds to the text.
//!
//! A long row is left whole for the routine that writes many pieces at once.
//! Where a program has that routine, so is any row with numbers, which the
//! routine formats in place.
//!
//! Only a loop's own list is added to so. Another may have to be copied
//! first, where the join could write it in front of the longer piece.

use std::cell::OnceCell;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::fronts::{PAYING_PIECES, byte_shape, observable};
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, BufferSlice, Builder, Class, Op, Program, RegionId, ShapeId, Terminator, ValueId,
};

/// `source` with each piece of such a text added to the loop's own, if there
/// is one.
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

/// A list that is another with a piece after it.
struct Join {
    onto: BufferSlice,
    piece: BufferSlice,
    shape: ShapeId,
    start: ValueId,
    region: RegionId,
    /// How many effects come before it.
    effects: usize,
}

/// Every join of bytes, and which regions hand on what they answer.
#[derive(Default)]
struct Found {
    /// By the buffer that answers.
    joins: HashMap<ValueId, Join>,
    /// The buffers that answer, first to last.
    order: Vec<ValueId>,
    /// The regions that leave with a join's buffer.
    exits: HashMap<ValueId, Vec<RegionId>>,
    /// The region each arm is in.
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
                // What is built before a loop is not built again each round.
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
    /// First to last.
    kept: Vec<BufferSlice>,
    unbuilt: Vec<ValueId>,
    /// The arm that hands them on as one text.
    handed_on: Option<RegionId>,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    accumulators: &'a HashSet<ValueId>,
    /// Whether some row is long enough for the routine that writes many.
    has_routine: OnceCell<bool>,
    found: &'a Found,
}

impl Reader<'_> {
    /// The pieces of what `join` adds to a loop's own list, if it is built
    /// of any.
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
        // The list would be copied to be read while it grows.
        let is_read = pieces.kept.iter().any(|piece| piece.buffer == list);
        (is_nested && !is_read && !self.suits_routine(&pieces.kept)).then_some(pieces)
    }

    /// Whether the routine that writes many pieces is best left these.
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

    /// Whether `buffer` is written as the digits of a number, with or without
    /// a sign.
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

    /// The pieces that `whole` is built of, where only `join` reads it, or
    /// it and the arm `handed_on`.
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

    /// The one arm that hands on what `join` adds, which runs only where
    /// `join` does not or after it.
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

    /// Whether `piece` is all that `join` answers.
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
    /// What is added to a loop's list, by the buffer that answers.
    pieces: HashMap<ValueId, Vec<BufferSlice>>,
    /// The buffers no longer built where they were.
    unbuilt: HashSet<ValueId>,
    /// What an arm builds to hand on, by where the values it hands on are
    /// stored.
    handed_on: HashMap<u32, HandedOn>,
}

struct HandedOn {
    /// The buffer and start that stood for it.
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
        // What another join took apart, and an arm builds, is not there to read.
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

/// `list` with each of `pieces` after it.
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
