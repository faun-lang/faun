use barb::{Atom, Expr, ExprId, SequenceEquality};

use super::{BufferPosition, CallSite, Class, Locals, LoweredValue, Lowering, Relation};
use crate::ir::block::{Block, BlockKind};
use crate::ir::{BufferSlice, Builder, FunctionId, ShapeId, TypeId};

impl Lowering<'_> {
    /// Direct equality calls have a single mismatch tag. For ordering calls
    /// we need the remaining expressions to prove they treat all mismatches
    /// alike. Check the representation before consuming any of them.
    pub(super) fn byte_equality(
        &self,
        b: &mut Builder,
        expr: ExprId,
        call: CallSite,
        locals: &Locals,
        later: Option<&mut dyn Iterator<Item = ExprId>>,
    ) -> Option<LoweredValue> {
        if b.word().bits() < 32 {
            return None;
        }
        let tags = self.facts.sequence_equality(call.function)?;
        let ordered = tags.different.iter().any(|&tag| tag != tags.different[0]);
        if ordered != later.is_some() {
            return None;
        }
        let class = self.width(expr);
        let (ty, [yes, no]) = self.equality_tags(call, class, tags)?;
        let &[left, right] = self.barb.atoms(call.arguments) else {
            return None;
        };
        let runs = [left, right].map(|Atom(local)| {
            locals[local.index()]
                .as_ref()
                .expect("a byte sequence")
                .values()
        });
        if let Some(later) = later {
            for expr in later {
                if !self.only_tests_equality(expr, locals.len(), tags) {
                    return None;
                }
            }
        }
        let runs = runs.map(|run| b.list_slice(run));
        let equal = self.byte_comparison(b, ty, runs);
        Some(LoweredValue::One(b.if_one(
            equal,
            class,
            |b| b.constant(class, yes),
            |b| b.constant(class, no),
        )))
    }

    fn equality_tags(
        &self,
        call: CallSite,
        class: Class,
        tags: SequenceEquality,
    ) -> Option<(barb::TypeId, [u64; 2])> {
        let &[ty, _] = self.barb.params(call.function) else {
            return None;
        };
        if !self.is_byte_sequence(ty) {
            return None;
        }
        let answers = [tags.equal, tags.different[0]].map(|tag| u64::from(self.barb.tag(tag)));
        if let Some(bounds) = class.facts()
            && !answers
                .iter()
                .all(|&tag| tag >= bounds.low && bounds.high.is_none_or(|high| tag <= high))
        {
            return None;
        }
        Some((ty, answers))
    }

    fn only_tests_equality(&self, expr: ExprId, local: usize, tags: SequenceEquality) -> bool {
        let reads = |Atom(at): Atom| at.index() == local;
        match self.barb.expr(expr) {
            Expr::Atom(atom) => !reads(atom),
            Expr::Con(_, args) | Expr::Call(_, args) => {
                !self.barb.atoms(args).iter().copied().any(reads)
            }
            Expr::Static(_) => true,
            Expr::Match(subject, arms) => {
                let arms = self.barb.arms(arms);
                (!reads(subject) || self.same_mismatch_arms(arms, tags))
                    && arms.iter().all(|arm| {
                        self.barb
                            .expressions(arm.body)
                            .all(|inner| self.only_tests_equality(inner, local, tags))
                    })
            }
        }
    }

    fn same_mismatch_arms(&self, arms: &[barb::Arm], tags: SequenceEquality) -> bool {
        let mut value = None;
        for tag in tags.different {
            let Some(arm) = arms.iter().find(|arm| arm.ctor == tag) else {
                return false;
            };
            if !self.barb.bindings(arm.body.bindings).is_empty() {
                return false;
            }
            let tail = self.barb.expr(arm.body.tail);
            if !matches!(tail, Expr::Static(_) | Expr::Con(..))
                || value.replace(tail).is_some_and(|other| other != tail)
            {
                return false;
            }
        }
        true
    }

    fn byte_comparison(
        &self,
        b: &mut Builder,
        ty: barb::TypeId,
        runs @ [left, right]: [BufferSlice; 2],
    ) -> crate::ir::ValueId {
        let lengths = [left.len, right.len].map(|len| b.constant_value(len));
        if lengths.contains(&Some(0)) || matches!(lengths, [Some(a), Some(b)] if a != b) {
            return b.compare(Relation::Equal, left.len, right.len);
        }
        let shape = self.sequence_shape(b, ty);
        if lengths.contains(&Some(1)) {
            return compare_one(b, runs, shape);
        }
        if self.word_bytes >= 4
            && lengths
                .into_iter()
                .flatten()
                .any(|n| n <= 2 * self.word_bytes)
        {
            let runs = if lengths[0].is_some() {
                runs
            } else {
                [right, left]
            };
            return compare(b, runs, shape);
        }
        // In a loop, reject different lengths before passing two
        // three-word slices to a shared routine.
        let in_loop =
            self.word_bytes == 8 && lengths == [None, None] && !self.looping.borrow().is_empty();
        if in_loop || runs.iter().any(|run| b.class(run.buffer) == Class::Address) {
            return compare(b, runs, shape);
        }
        let routine = self.byte_equal_routine(b, self.buffer(ty), shape);
        b.call_one(
            routine,
            &[
                left.buffer,
                left.start,
                left.len,
                right.buffer,
                right.start,
                right.len,
            ],
        )
    }

    fn byte_equal_routine(&self, b: &mut Builder, buffer: TypeId, shape: ShapeId) -> FunctionId {
        *self
            .byte_equalities
            .borrow_mut()
            .entry(buffer)
            .or_insert_with(|| {
                let handle = Class::Buffer(buffer);
                let word = Class::Word;
                let name = format!("seq.equal_bytes.{}", buffer.index());
                b.define_routine(
                    &name,
                    &[handle, word, word, handle, word, word],
                    &[word],
                    |b, args| {
                        let left = BufferSlice::read(&args[..3]);
                        let right = BufferSlice::read(&args[3..]);
                        let equal = compare(b, [left, right], shape);
                        b.ret(&[equal]);
                    },
                )
            })
    }
}

fn compare_one(
    b: &mut Builder,
    runs @ [left, right]: [BufferSlice; 2],
    shape: ShapeId,
) -> crate::ir::ValueId {
    let length = b.compare(Relation::Equal, left.len, right.len);
    b.both(length, |b| {
        let [left, right] = runs.map(|run| {
            b.buffer_field(
                Class::fixed(8),
                shape,
                BufferPosition::new(run.buffer, run.start),
                0,
            )
        });
        b.compare(Relation::Equal, left, right)
    })
}

fn compare(b: &mut Builder, [left, right]: [BufferSlice; 2], shape: ShapeId) -> crate::ir::ValueId {
    let length = b.compare(Relation::Equal, left.len, right.len);
    b.both(length, |b| {
        let [left_at, right_at] =
            [left, right].map(|run| b.buffer_at(BufferPosition::new(run.buffer, run.start), shape));
        b.block(Block::new(BlockKind::Equal), &[left_at, right_at, left.len])
            .expect("block equality returns a value")
    })
}
