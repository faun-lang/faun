//! Appends what each arm of a branch builds directly to the list it is added
//! to.
//!
//! `flat_map` appends the result of its function, which is often a branch
//! between a few short literals. Without this pass, each literal is built in a
//! buffer of its own, copied to the end of the list and freed.
//!
//! ```text
//! piece = if c then [] else [x]           list = if c then list
//! list = extend list, piece                      else append list, x
//! ```
//!
//! Every arm must yield a list of known length. An arm whose list is too long
//! to append one element at a time still builds it and copies it.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, BufferSlice, Builder, Class, Exit, Op, Program, Range, RegionId, ShapeId, Terminator,
    ValueId,
};

/// The most elements that an arm appends one at a time.
const SHORT: usize = 4;

/// Moves the append into the arms of each branch that builds a short list only
/// to append it. Returns `None` if there is no such branch.
#[must_use]
pub(super) fn append_arms(source: &Program) -> Option<Program> {
    if !source
        .ops
        .iter()
        .any(|op| matches!(op, Op::BufferExtend { .. }))
    {
        return None;
    }
    let mut plans = Plans::default();
    let reader = Reader {
        source,
        definitions: &source.definitions(),
        uses: &source.use_counts(),
    };
    for region in source.regions.ids() {
        plans.region(&reader, region);
    }
    (!plans.arms.is_empty()).then(|| rewrite::rebuild(source, &mut plans))
}

enum Literal {
    /// The operands of each push, from the first element to the last.
    Elements(Vec<Range>),
    /// A list that is copied as a whole, because it is a constant or has too
    /// many elements.
    Whole(BufferSlice),
}

struct Arm {
    /// The position of the list's buffer among the values that the arm yields.
    /// Its start is the next value.
    at: usize,
    onto: BufferSlice,
    shape: ShapeId,
    literal: Literal,
}

#[derive(Default)]
struct Plans {
    /// The arms to change, by the pool position of the values they yield.
    arms: HashMap<u32, Arm>,
    /// For each appended buffer that is no longer built, the buffer and start
    /// that the branch now yields.
    appended: HashMap<ValueId, [ValueId; 2]>,
}

#[derive(Clone, Copy)]
struct Join {
    onto: BufferSlice,
    piece: BufferSlice,
    shape: ShapeId,
    /// The buffer that the append returns.
    result: ValueId,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
}

impl Plans {
    fn region(&mut self, reader: &Reader<'_>, region: RegionId) {
        let source = reader.source;
        // The most recent branch, if only arithmetic follows it.
        let mut branch: Option<(Op, &[ValueId])> = None;
        let mut since: Vec<ValueId> = Vec::new();
        for (&op, results) in source.walk(region) {
            match op {
                Op::If { .. } => {
                    branch = Some((op, results));
                    since.clear();
                }
                Op::BufferExtend { operands, shape } => {
                    if let Some(branch) = branch.take() {
                        let args = source.values(operands);
                        let join = Join {
                            onto: BufferSlice::read(args),
                            piece: BufferSlice::read(&args[3..]),
                            shape,
                            result: results[0],
                        };
                        if !join
                            .onto
                            .operands()
                            .iter()
                            .any(|value| since.contains(value))
                        {
                            self.join(reader, branch, join);
                        }
                    }
                }
                Op::Constant { .. }
                | Op::Binary { .. }
                | Op::Convert { .. }
                | Op::Compare { .. } => since.extend(results),
                _ => branch = None,
            }
        }
    }

    /// Plans to do `join` in the arms of the branch before it, if every arm
    /// yields a suitable list.
    fn join(&mut self, reader: &Reader<'_>, (op, answers): (Op, &[ValueId]), join: Join) {
        let Join {
            onto, piece, shape, ..
        } = join;
        let mut found = Vec::new();
        if onto.operands().iter().any(|value| answers.contains(value))
            || !reader.answers_literals(&op, answers, piece, shape, &mut found)
            || !found.iter().any(|(.., literal)| literal.is_built())
        {
            return;
        }
        for (values, at, literal) in found {
            let arm = Arm {
                at,
                onto,
                shape,
                literal,
            };
            self.arms.insert(values.start(), arm);
        }
        self.appended
            .insert(join.result, [piece.buffer, piece.start]);
    }
}

impl Literal {
    const fn is_built(&self) -> bool {
        matches!(self, Self::Elements(elements) if !elements.is_empty())
    }
}

impl Reader<'_> {
    /// Returns whether every arm of `op` yields a list of known length as
    /// `piece`, which must be read only by the append. Adds each arm's list to
    /// `found`.
    fn answers_literals(
        &self,
        op: &Op,
        answers: &[ValueId],
        piece: BufferSlice,
        shape: ShapeId,
        found: &mut Vec<(Range, usize, Literal)>,
    ) -> bool {
        let &Op::If {
            then_region,
            else_region,
            ..
        } = op
        else {
            return false;
        };
        let Some(at) = answers
            .windows(2)
            .position(|pair| pair == [piece.buffer, piece.start])
        else {
            return false;
        };
        let Some(len) = answers.iter().position(|&answer| answer == piece.len) else {
            return false;
        };
        [piece.buffer, piece.start]
            .iter()
            .all(|value| self.uses[value.index()] == 1)
            && [then_region, else_region].into_iter().all(|arm| {
                let Some(end) = self.source.region(arm).terminator else {
                    return false;
                };
                if end.exit != Exit::Yield {
                    // This arm leaves without reaching the append.
                    return true;
                }
                let values = self.source.values(end.values);
                let answered = BufferSlice::new(values[at], values[at + 1], values[len]);
                if let Some(literal) = self.literal(answered, shape) {
                    found.push((end.values, at, literal));
                    return true;
                }
                // The arm may end in another branch that yields the list.
                self.source
                    .walk(arm)
                    .next_back()
                    .is_some_and(|(op, inner)| {
                        self.answers_literals(op, inner, answered, shape, found)
                    })
            })
    }

    fn literal(&self, slice: BufferSlice, shape: ShapeId) -> Option<Literal> {
        let count = usize::try_from(self.source.constant_value(slice.len)?).ok()?;
        if count > SHORT || matches!(self.definitions.op(slice.buffer), Some(Op::Known(_))) {
            return Some(Literal::Whole(slice));
        }
        // A list is built by pushing onto its front, so the last element is
        // pushed first.
        let mut elements = Vec::with_capacity(count);
        let mut rest = slice;
        for left in (0..count).rev() {
            let Some(Op::BufferPush {
                operands,
                shape: pushed,
            }) = self.definitions.op(rest.buffer)
            else {
                return None;
            };
            let &[buffer, start, len, ..] = self.source.values(operands) else {
                return None;
            };
            if pushed != shape
                || self.source.constant_value(len) != u64::try_from(left).ok()
                || !matches!(self.definitions.result(rest.start), Some((_, 1)))
                || rest.start.index() != rest.buffer.index() + 1
            {
                return None;
            }
            elements.push(operands);
            rest = BufferSlice::new(buffer, start, len);
        }
        Some(Literal::Elements(elements))
    }
}

impl Arm {
    /// Appends the arm's list to the target list, and returns the new buffer
    /// and start.
    fn append(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> [ValueId; 2] {
        let renamed = |slice: BufferSlice| {
            BufferSlice::read(&slice.operands().map(|value| rebuild.value(value)))
        };
        let mut list = renamed(self.onto);
        match &self.literal {
            Literal::Whole(slice) => b.buffer_extend(list, renamed(*slice), self.shape),
            Literal::Elements(elements) => {
                for &pushed in elements {
                    let fields = rebuild.args(pushed);
                    let [buffer, start] = b.buffer_append(list, self.shape, &fields[3..]);
                    let one = b.constant(Class::Word, 1);
                    let len = b.binary_at(Class::Word, Binary::Add, list.len, one);
                    list = BufferSlice::new(buffer, start, len);
                }
                [list.buffer, list.start]
            }
        }
    }
}

impl Pass for Plans {
    fn op(&mut self, rebuild: &Rebuild<'_>, _: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(answered) = results.first().and_then(|first| self.appended.get(first)) else {
            return false;
        };
        for (&old, &answer) in results.iter().zip(answered) {
            rebuild.stands_for(old, rebuild.value(answer));
        }
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, end: Terminator) -> bool {
        let Some(arm) = self.arms.get(&end.values.start()) else {
            return false;
        };
        let mut values = rebuild.args(end.values);
        values[arm.at..arm.at + 2].copy_from_slice(&arm.append(rebuild, b));
        b.leave_as(end, &values);
        true
    }
}
