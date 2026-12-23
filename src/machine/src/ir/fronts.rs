//! A front of a sequence built again from its own elements, written where
//! it lies.
//!
//! Taking a sequence apart costs nothing: its first element, the rest and
//! what follows a front are runs of one buffer, a start and a length each.
//! Building one again out of those runs copies, though, since each run is
//! one more holder of the buffer:
//!
//! ```text
//! rest, after = (b, s + 1, n), (b, s + 1 + n, m)
//! append(rest, x) ++ after       -- the first put after the rest
//! push(x, rest) ++ after         -- something put in front of the rest
//! ```
//!
//! appends to a run whose next element belongs to `after`, so it copies the
//! run, and the join then copies one or the other again. But where the
//! rest ends just where what follows starts, and something stands before
//! the rest in the buffer, every element of the answer is one of the
//! buffer's own or `x`, and the answer is the `1 + n + m` elements from
//! `s`: the rest moved one place towards the front and `x` written after
//! it, or `x` written over the one in front of the rest. A buffer nothing
//! else holds is written where it lies, and a shared one is copied once.
//!
//! Where the runs are not where that needs, the sequence is built as it
//! was: which they are is asked where it runs, and only runs of a buffer of
//! elements holding no claims are written so.

mod decimal;
mod joins;
mod signed;

use super::{BufferMove, BufferSlice};
use rustc_hash::FxHashMap as HashMap;

use super::{Builder, Class, Op, Program, Relation, ValueId, rewrite};

#[derive(Clone, Copy)]
struct BuiltFront {
    op: Op,
    start: ValueId,
}

/// Rewrite every such front in `source`.
pub(super) fn fronts(
    source: &Program,
    word_bits: Option<u16>,
    sequence_limit: Option<u64>,
) -> std::borrow::Cow<'_, Program> {
    use std::borrow::Cow;
    if word_bits.is_none()
        && !source
            .ops
            .iter()
            .any(|op| matches!(op, Op::BufferExtend { .. }))
    {
        return Cow::Borrowed(source);
    }
    let uses = source.use_counts();
    let mut joins = match word_bits {
        Some(word_bits @ (32 | 64)) => joins::Joins::of(source, &uses, sequence_limit, word_bits),
        _ => joins::Joins::default(),
    };
    let found = rebuilt_fronts(source, &uses, &joins);
    if found.is_empty() && joins.is_empty() {
        return Cow::Borrowed(source);
    }
    if joins.needs_decimal_length() {
        let mut with_length = source.clone();
        joins.set_decimal_length(decimal::define_length(&mut with_length));
        return Cow::Owned(rewrite::rebuild(&with_length, &mut Fronts { found, joins }));
    }
    Cow::Owned(rewrite::rebuild(source, &mut Fronts { found, joins }))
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

/// Whether elements of `shape` hold no claims.
fn plain(source: &Program, shape: super::ShapeId) -> bool {
    source
        .shaped(shape)
        .iter()
        .all(|&class| !matches!(class, Class::Natural | Class::Cell(_) | Class::Buffer(_)))
}

/// Whether a join of what `front` built, answered at `start`, and a run of
/// the buffer it was built from is a front built again: the first joined
/// is what the front answered, and the second a run of its buffer.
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
    /// The push or append building each front, by the buffer it answers.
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
            // Built where it is joined, if it is built at all.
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

/// The join of what `front` builds and the run `joined` names after it:
/// written where it lies where the runs stand as that needs, and built as
/// it was otherwise.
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

/// Whether something stands before the rest of `len` from `start`, what
/// follows starts `after` where it ends, and the front `built` long is one
/// longer than the rest.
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

/// The `whole` sequence -- the element before the rest of `len`, the rest
/// and what follows -- written where it lies: the rest moved one place
/// forward and `fields` written after it where they were `appended`, and
/// over the element before it otherwise.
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

/// The bounded decimal appends left after joining chains of pieces.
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
