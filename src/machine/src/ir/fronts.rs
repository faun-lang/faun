//! Updates the front of a list in place when a program takes it apart and
//! rebuilds it.
//!
//! Taking a list apart is free. Its first element, the rest, and what follows a
//! front are parts of one buffer, each with a start and a length. Rebuilding a
//! list from those parts copies, though, because each part holds the buffer
//! too:
//!
//! ```text
//! rest, after = (b, s + 1, n), (b, s + 1 + n, m)
//! append(rest, x) ++ after       -- moves the first element after the rest
//! push(x, rest) ++ after         -- puts something in front of the rest
//! ```
//!
//! The slot after `rest` belongs to `after`, so the append copies `rest`, and
//! the join then copies one of the two again. But the result can be written in
//! the old buffer if `after` starts just where `rest` ends and there is an
//! element before `rest`. It is then the `1 + n + m` elements from `s`. For the
//! append, `rest` moves one place towards the front and `x` is written after
//! it. For the push, `x` overwrites the element before `rest`. An unshared
//! buffer is updated in place, and a shared one is copied once.
//!
//! The positions are tested at run time. If they don't fit, the list is built
//! as before. This only applies to elements that hold no claims.

mod decimal;
mod joins;
mod signed;

pub(super) use joins::{PAYING_PIECES, observable};

use super::{BufferMove, BufferSlice};
use rustc_hash::FxHashMap as HashMap;

use super::{Builder, Class, Op, Program, Relation, ValueId, rewrite};

#[derive(Clone, Copy)]
struct BuiltFront {
    op: Op,
    start: ValueId,
}

/// Rewrites every such front in `source`, and the joins that [`joins`] finds.
/// Returns `None` if there are none.
pub(super) fn fronts(
    source: &Program,
    word_bits: Option<u16>,
    sequence_limit: Option<u64>,
) -> Option<Program> {
    if word_bits.is_none()
        && !source
            .ops
            .iter()
            .any(|op| matches!(op, Op::BufferExtend { .. }))
    {
        return None;
    }
    let uses = source.use_counts();
    let mut joins = match word_bits {
        Some(word_bits @ (32 | 64)) => joins::Joins::of(source, &uses, sequence_limit, word_bits),
        _ => joins::Joins::default(),
    };
    let found = rebuilt_fronts(source, &uses, &joins);
    if found.is_empty() && joins.is_empty() {
        return None;
    }
    if joins.needs_decimal_length() {
        let mut with_length = source.clone();
        joins.set_decimal_length(decimal::define_length(&mut with_length));
        return Some(rewrite::rebuild(&with_length, &mut Fronts { found, joins }));
    }
    Some(rewrite::rebuild(source, &mut Fronts { found, joins }))
}

fn rebuilt_fronts(source: &Program, uses: &[usize], joins: &joins::Joins) -> HashMap<ValueId, Op> {
    let mut built: HashMap<ValueId, BuiltFront> = HashMap::default();
    let mut found: HashMap<ValueId, Op> = HashMap::default();
    for function in source.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for (op, results) in source.walk_within(body) {
            if let Op::BufferPush { shape, .. } | Op::BufferAppend { shape, .. } = *op
                && plain(source, shape)
                && results.iter().all(|&result| uses[result.index()] == 1)
            {
                built.insert(
                    results[0],
                    BuiltFront {
                        op: *op,
                        start: results[1],
                    },
                );
            }
            if let Op::BufferExtend { operands, .. } = *op
                && !joins.covers(results[0])
            {
                let operands = source.values(operands);
                if let Some(&front) = built.get(&operands[0])
                    && rebuilt(source, front, operands)
                {
                    found.insert(operands[0], front.op);
                }
            }
        }
    }
    found
}

pub(super) fn byte_shape(source: &Program, shape: super::ShapeId) -> bool {
    matches!(source.shaped(shape), [class] if matches!(class.width(), Some(1..=8)))
}

/// Returns whether elements of `shape` hold no claims.
fn plain(source: &Program, shape: super::ShapeId) -> bool {
    source
        .shaped(shape)
        .iter()
        .all(|&class| !matches!(class, Class::Natural | Class::Cell(_) | Class::Buffer(_)))
}

/// Returns whether a join rebuilds a front. Its first list must be the result
/// of `front`, and its second must be in the buffer that `front` was built
/// from.
fn rebuilt(
    source: &Program,
    BuiltFront { op: front, start }: BuiltFront,
    joined: &[ValueId],
) -> bool {
    let (Op::BufferPush { operands, .. } | Op::BufferAppend { operands, .. }) = front else {
        return false;
    };
    joined[1] == start && joined[3] == source.values(operands)[0]
}

struct Fronts {
    /// The push or append that builds each front, by the buffer it returns.
    found: HashMap<ValueId, Op>,
    joins: joins::Joins,
}

impl rewrite::Pass for Fronts {
    fn op(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        match op {
            Op::Call { .. } if self.joins.write_decimal(rebuild, b, results) => true,
            Op::If { condition, .. } if let Some((signed, length)) = self.joins.signed(results) => {
                let piece = signed.write(rebuild, b, condition, length, self);
                self.joins.finish_signed(rebuild, b, results, piece);
                true
            }
            // This is emitted at the join, if the join still needs it.
            Op::BufferPush { .. } | Op::BufferAppend { .. }
                if self.found.contains_key(&results[0]) =>
            {
                true
            }
            Op::BufferPush { shape, .. } => self.joins.singleton(rebuild, b, results, shape),
            Op::BufferExtend { operands, shape } => {
                if self.joins.write(rebuild, b, shape, results) {
                    return true;
                }
                let source = rebuild.source();
                let operands = source.values(operands).to_vec();
                let Some(&front) = self.found.get(&operands[0]) else {
                    return false;
                };
                let joined = written(rebuild, b, front, &operands, shape);
                rebuild.stands_for(results[0], joined[0]);
                rebuild.stands_for(results[1], joined[1]);
                true
            }
            _ => false,
        }
    }
}

fn word(b: &mut Builder, value: ValueId) -> ValueId {
    if b.class(value) == Class::Word {
        value
    } else {
        b.convert(Class::Word, value)
    }
}

/// Emits the join of a front and the part after it. It tests whether the
/// positions allow an update in place, and otherwise builds the front and joins
/// it as before.
fn written(
    rebuild: &rewrite::Rebuild<'_>,
    b: &mut Builder,
    front: Op,
    joined: &[ValueId],
    shape: super::ShapeId,
) -> [ValueId; 2] {
    let source = rebuild.source();
    let front = InsertionSource::from_op(front);
    let operands = source.values(front.operands);
    let v = |old: ValueId| rebuild.value(old);
    let buffer = v(operands[0]);
    let fields: Vec<ValueId> = operands[3..].iter().map(|&old| v(old)).collect();
    let [start, len] = [operands[1], operands[2]].map(|old| word(b, v(old)));
    let built = word(b, v(joined[2]));
    let [after, rest] = [joined[4], joined[5]].map(|old| word(b, v(old)));
    let one = b.constant(Class::Word, 1);
    let lies = lies(b, start, len, after, built);
    let insertion = Insertion {
        placement: front.placement,
        fields: &fields,
        shape,
    };
    let classes = [b.class(buffer), Class::Word];
    let result = b.if_(
        lies,
        &classes,
        |b| {
            let from = b.binary(super::Binary::Sub, start, one);
            let total = b.binary(super::Binary::Add, built, rest);
            let written = in_place(b, BufferSlice::new(buffer, from, total), len, insertion);
            b.yield_(&written);
        },
        |b| {
            let sequence = BufferSlice::new(buffer, start, len);
            let [first, first_start] = insertion.write(b, sequence);
            let joined = b.buffer_extend(
                BufferSlice::new(first, first_start, built),
                BufferSlice::new(buffer, after, rest),
                shape,
            );
            b.yield_(&joined);
        },
    );
    [result[0], result[1]]
}

/// Tests whether the list can be updated in place. There must be an element
/// before the rest, `after` must start where the rest ends, and the front must
/// be one longer than the rest.
fn lies(b: &mut Builder, start: ValueId, len: ValueId, after: ValueId, built: ValueId) -> ValueId {
    let zero = b_zero(b);
    let room = b.compare(Relation::Less, zero, start);
    let ends = b.binary(super::Binary::Add, start, len);
    b.both(room, |b| {
        let follows = b.compare(Relation::Equal, ends, after);
        b.both(follows, |b| {
            let one = b.constant(Class::Word, 1);
            let longer = b.binary(super::Binary::Add, len, one);
            b.compare(Relation::Equal, longer, built)
        })
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Placement {
    Prepend,
    Append,
}

struct InsertionSource {
    operands: super::Range,
    placement: Placement,
}

impl InsertionSource {
    fn from_op(op: Op) -> Self {
        match op {
            Op::BufferPush { operands, .. } => Self {
                operands,
                placement: Placement::Prepend,
            },
            Op::BufferAppend { operands, .. } => Self {
                operands,
                placement: Placement::Append,
            },
            _ => unreachable!("a front is pushed or appended"),
        }
    }
}

#[derive(Clone, Copy)]
struct Insertion<'a> {
    placement: Placement,
    fields: &'a [ValueId],
    shape: super::ShapeId,
}

impl Insertion<'_> {
    fn write(self, b: &mut Builder, sequence: BufferSlice) -> [ValueId; 2] {
        match self.placement {
            Placement::Prepend => b.buffer_push(sequence, self.shape, self.fields),
            Placement::Append => b.buffer_append(sequence, self.shape, self.fields),
        }
    }
}

/// Updates `whole` in place. It consists of the element before the rest, the
/// rest of `len`, and what follows.
///
/// An append moves the rest one place towards the front and writes `fields`
/// after it. A prepend overwrites the element before the rest.
fn in_place(
    b: &mut Builder,
    whole: BufferSlice,
    len: ValueId,
    insertion: Insertion<'_>,
) -> [ValueId; 2] {
    let Insertion {
        placement,
        fields,
        shape,
    } = insertion;
    let zero = b_zero(b);
    if placement == Placement::Append {
        let one = b.constant(Class::Word, 1);
        let [moved, at] = b.buffer_move(whole, BufferMove::new(one, len, zero), shape);
        b.buffer_replace(BufferSlice::new(moved, at, whole.len), len, shape, fields)
    } else {
        b.buffer_replace(whole, zero, shape, fields)
    }
}

fn b_zero(b: &mut Builder) -> ValueId {
    b.constant(Class::Word, 0)
}

/// The appends of short decimal numbers that remain after chains of pieces are
/// joined.
pub(super) struct DecimalAppends {
    pub magnitudes: HashMap<ValueId, ValueId>,
    pub length: super::FunctionId,
}

impl DecimalAppends {
    pub(super) fn plan(source: &Program, output: &mut Program, bits: u16) -> Option<Self> {
        // The decimal length routine reads a table of 64-bit powers of ten.
        if bits != 64 {
            return None;
        }
        let magnitudes = joins::decimal_appends(source);
        (!magnitudes.is_empty()).then(|| Self {
            magnitudes,
            length: decimal::define_length(output),
        })
    }
}
