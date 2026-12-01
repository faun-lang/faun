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

use rustc_hash::FxHashMap as HashMap;

use super::{Builder, Class, Op, Program, Relation, ValueId, rewrite};

/// Rewrite every such front in `source`.
pub(super) fn fronts(source: &Program) -> Program {
    let uses = source.use_counts();
    let mut built: HashMap<ValueId, (Op, ValueId)> = HashMap::default();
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
                built.insert(results[0], (*op, results[1]));
            }
            if let Op::BufferExtend { operands, .. } = *op {
                let operands = source.values(operands);
                if let Some(&(front, start)) = built.get(&operands[0])
                    && rebuilt(source, (front, start), operands)
                {
                    found.insert(operands[0], front);
                }
            }
        }
    }
    if found.is_empty() {
        return source.clone();
    }
    rewrite::rebuild(source, &mut Fronts { found })
}

/// Whether elements of `shape` hold no claims.
fn plain(source: &Program, shape: super::ShapeId) -> bool {
    source
        .shaped(shape)
        .iter()
        .all(|&class| !matches!(class, Class::Natural | Class::Cell | Class::Buffer))
}

/// Whether a join of what `front` built, answered at `start`, and a run of
/// the buffer it was built from is a front built again: the first joined
/// is what the front answered, and the second a run of its buffer.
fn rebuilt(source: &Program, (front, start): (Op, ValueId), joined: &[ValueId]) -> bool {
    let (Op::BufferPush { operands, .. } | Op::BufferAppend { operands, .. }) = front else {
        return false;
    };
    joined[1] == start && joined[3] == source.values(operands)[0]
}

struct Fronts {
    /// The push or append building each front, by the buffer it answers.
    found: HashMap<ValueId, Op>,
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
            // Built where it is joined, if it is built at all.
            Op::BufferPush { .. } | Op::BufferAppend { .. }
                if self.found.contains_key(&results[0]) =>
            {
                true
            }
            Op::BufferExtend { operands, shape } => {
                let source = rebuild.source();
                let operands = source.values(operands).to_vec();
                let Some(&front) = self.found.get(&operands[0]) else {
                    return false;
                };
                let joined = written(rebuild, b, (front, &operands), shape);
                rebuild.stands_for(results[0], joined[0]);
                rebuild.stands_for(results[1], joined[1]);
                true
            }
            _ => false,
        }
    }
}

/// A count as a word.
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
    (front, joined): (Op, &[ValueId]),
    shape: super::ShapeId,
) -> [ValueId; 2] {
    let source = rebuild.source();
    let (Op::BufferPush { operands, .. } | Op::BufferAppend { operands, .. }) = front else {
        unreachable!("a front is pushed or appended");
    };
    let appended = matches!(front, Op::BufferAppend { .. });
    let operands = source.values(operands);
    let v = |old: ValueId| rebuild.value(old);
    let buffer = v(operands[0]);
    let fields: Vec<ValueId> = operands[3..].iter().map(|&old| v(old)).collect();
    let [start, len] = [operands[1], operands[2]].map(|old| word(b, v(old)));
    let built = word(b, v(joined[2]));
    let [after, rest] = [joined[4], joined[5]].map(|old| word(b, v(old)));
    let one = b.constant(Class::Word, 1);
    let lies = lies(b, (start, len), (after, built));
    let answer = b.if_(
        lies,
        &[Class::Buffer, Class::Word],
        |b| {
            let from = b.binary(super::Binary::Sub, start, one);
            let total = b.binary(super::Binary::Add, built, rest);
            let written = in_place(b, ((buffer, from, total), len), (appended, &fields), shape);
            b.yield_(&written);
        },
        |b| {
            let [first, first_start] = if appended {
                b.buffer_append((buffer, start, len), shape, &fields)
            } else {
                b.buffer_push((buffer, start, len), shape, &fields)
            };
            let joined = b.buffer_extend((first, first_start, built), (buffer, after, rest), shape);
            b.yield_(&joined);
        },
    );
    [answer[0], answer[1]]
}

/// Whether something stands before the rest of `len` from `start`, what
/// follows starts `after` where it ends, and the front `built` long is one
/// longer than the rest.
fn lies(
    b: &mut Builder,
    (start, len): (ValueId, ValueId),
    (after, built): (ValueId, ValueId),
) -> ValueId {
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

/// The `whole` sequence -- the element before the rest of `len`, the rest
/// and what follows -- written where it lies: the rest moved one place
/// forward and `fields` written after it where they were `appended`, and
/// over the element before it otherwise.
fn in_place(
    b: &mut Builder,
    (whole, len): ((ValueId, ValueId, ValueId), ValueId),
    (appended, fields): (bool, &[ValueId]),
    shape: super::ShapeId,
) -> [ValueId; 2] {
    let zero = b_zero(b);
    if appended {
        let one = b.constant(Class::Word, 1);
        let [moved, at] = b.buffer_move(whole, (one, len, zero), shape);
        b.buffer_replace((moved, at, whole.2), len, shape, fields)
    } else {
        b.buffer_replace(whole, zero, shape, fields)
    }
}

fn b_zero(b: &mut Builder) -> ValueId {
    b.constant(Class::Word, 0)
}
