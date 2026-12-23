use barb::{Atom, CtorId, Expr, ExprId, FnId, Range, SequenceEquality};

use super::{BufferPosition, Class, Locals, LoweredValue, Lowering, Relation};
use crate::ir::block::{Block, BlockKind};
use crate::ir::{BufferSlice, Builder, FunctionId, ShapeId, TypeId};

impl Lowering<'_> {
    pub(super) fn direct_byte_equality(
        &self,
        b: &mut Builder,
        expr: ExprId,
        function: FnId,
        arguments: Range,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        if b.word().bits() < 32 {
            return None;
        }
        let tags = self.facts.sequence_equality(function)?;
        let no = tags.different[0];
        if tags.different.iter().any(|&tag| tag != no) {
            return None;
        }
        self.compare_bytes(
            b,
            Site {
                expr,
                function,
                arguments,
            },
            [tags.equal, no],
            locals,
        )
    }

    pub(super) fn byte_order_as_equality(
        &self,
        b: &mut Builder,
        expr: ExprId,
        later: &mut impl Iterator<Item = ExprId>,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        if b.word().bits() < 32 {
            return None;
        }
        let Expr::Call(function, arguments) = self.barb.expr(expr) else {
            return None;
        };
        let tags = self.facts.sequence_equality(function)?;
        let no = tags.different[0];
        if tags.different.iter().all(|&tag| tag == no) {
            return None;
        }
        let result = self.compare_bytes_site(
            Site {
                expr,
                function,
                arguments,
            },
            [tags.equal, no],
            locals,
        )?;
        if !later.all(|expr| self.only_tests_equality(expr, locals.len(), tags)) {
            return None;
        }
        Some(result.emit(self, b))
    }

    fn compare_bytes(
        &self,
        b: &mut Builder,
        site: Site,
        tags: [CtorId; 2],
        locals: &Locals,
    ) -> Option<LoweredValue> {
        self.compare_bytes_site(site, tags, locals)
            .map(|result| result.emit(self, b))
    }

    fn compare_bytes_site<'a>(
        &self,
        Site {
            expr,
            function,
            arguments,
        }: Site,
        tags: [CtorId; 2],
        locals: &'a Locals,
    ) -> Option<Comparison<'a>> {
        let &[ty, _] = self.barb.params(function) else {
            return None;
        };
        if !self.is_byte_sequence(ty) {
            return None;
        }
        let tags = tags.map(|tag| u64::from(self.barb.tag(tag)));
        let class = self.width(expr);
        if let Some(bounds) = class.facts()
            && !tags
                .iter()
                .all(|&tag| tag >= bounds.low && bounds.high.is_none_or(|high| tag <= high))
        {
            return None;
        }
        let &[left, right] = self.barb.atoms(arguments) else {
            return None;
        };
        let runs = [left, right].map(|Atom(local)| {
            locals[local.index()]
                .as_ref()
                .expect("a byte sequence")
                .values()
        });
        Some(Comparison {
            ty,
            runs,
            class,
            tags,
        })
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
                            .bindings(arm.body.bindings)
                            .iter()
                            .copied()
                            .chain([arm.body.tail])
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
}

#[derive(Clone, Copy)]
struct Site {
    expr: ExprId,
    function: FnId,
    arguments: Range,
}

struct Comparison<'a> {
    ty: barb::TypeId,
    runs: [&'a [crate::ir::ValueId]; 2],
    class: Class,
    tags: [u64; 2],
}

impl Comparison<'_> {
    fn emit(self, lower: &Lowering<'_>, b: &mut Builder) -> LoweredValue {
        let runs = self.runs.map(|run| b.list_slice(run));
        let equal = lower.byte_comparison(b, self.ty, runs);
        let [yes, no] = self.tags;
        let result = b.if_(
            equal,
            &[self.class],
            |b| {
                let tag = b.constant(self.class, yes);
                b.yield_(&[tag]);
            },
            |b| {
                let tag = b.constant(self.class, no);
                b.yield_(&[tag]);
            },
        )[0];
        LoweredValue::One(result)
    }
}

impl Lowering<'_> {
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
        if self.word_bytes == 8 && lengths == [None, None] && !self.looping.borrow().is_empty() {
            return compare(b, runs, shape);
        }
        if runs.iter().any(|run| b.class(run.buffer) == Class::Address) {
            return compare_views(b, runs, shape);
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

fn compare_views(
    b: &mut Builder,
    [left, right]: [BufferSlice; 2],
    shape: ShapeId,
) -> crate::ir::ValueId {
    let matching = b.compare(Relation::Equal, left.len, right.len);
    b.both(matching, |b| {
        let left_at = b.buffer_at(BufferPosition::new(left.buffer, left.start), shape);
        let right_at = b.buffer_at(BufferPosition::new(right.buffer, right.start), shape);
        b.block(
            Block {
                kind: BlockKind::Equal,
                unit: crate::ir::Width::Byte,
            },
            &[left_at, right_at, left.len],
        )
        .expect("a byte comparison yields a flag")
    })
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
