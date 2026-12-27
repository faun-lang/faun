//! A fold over a fresh array can replace a cell in place. Follow the
//! clear and restore pairs down one path. Each level must put back the
//! same slice with its original length, apart from the change below it.

use super::super::Terminator;
use super::{
    Analysis, Axis, Binary, BufferSlice, Builder, Class, Exit, HashMap, Op, Pass, Range, Rebuild,
    RegionId, ShapeId, ValueId,
};

pub(super) struct Fold {
    pub result: ValueId,
    entry: RegionId,
    pub slot: usize,
    widths: HashMap<ValueId, u64>,
}

const fn scalar(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Shift { .. }
            | Op::Convert { .. }
    )
}

impl Analysis<'_> {
    pub(super) fn update(
        &self,
        slice: &[ValueId],
        axes: &[Axis],
        elements: ShapeId,
    ) -> Option<Fold> {
        let p = self.defs.source;
        if self.uses[slice[0].index()] != 1 {
            return None;
        }
        for (&op, &results) in p.ops.iter().zip(&p.results) {
            if let Op::Call { function, args, .. } = op
                && let Some(slot) = p.values(args).windows(3).position(|args| args == slice)
                && let &[result, _] = p.values(results)
                && p.ops
                    .iter()
                    .filter(|op| matches!(op, Op::Call {function:f,..} if *f==function))
                    .count()
                    == 1
            {
                let entry = p.functions[function].body()?;
                let mut fold = Fold {
                    result,
                    entry,
                    slot,
                    widths: HashMap::default(),
                };
                self.check_fold(&mut fold, axes, elements)?;
                return Some(fold);
            }
        }
        None
    }

    fn check_fold(&self, fold: &mut Fold, axes: &[Axis], elements: ShapeId) -> Option<()> {
        let p = self.defs.source;
        let mut ops = p.walk(fold.entry);
        let (&Op::Loop { initial, body }, out) = ops.next_back()? else {
            return None;
        };
        let slice = &p.values(p.region(fold.entry).params)[fold.slot..fold.slot + 3];
        if p.outgoing(fold.entry) != out
            || !ops.all(|(op, _)| scalar(op))
            || p.values(initial).get(fold.slot..fold.slot + 3)? != slice
            || p.values(initial)
                .iter()
                .filter(|&&v| p.class(v).is_buffer())
                .count()
                != 1
        {
            return None;
        }
        self.check_step(body, fold, axes, elements)
    }

    fn check_step(
        &self,
        body: RegionId,
        fold: &mut Fold,
        axes: &[Axis],
        elements: ShapeId,
    ) -> Option<()> {
        let p = self.defs.source;
        let mut header = p.walk(body);
        let (
            &Op::If {
                then_region,
                else_region: step,
                ..
            },
            pair,
        ) = header.next_back()?
        else {
            return None;
        };
        let state = &p.values(p.region(body).params)[fold.slot..fold.slot + 3];
        if p.region(body).terminator?.exit != Exit::Break
            || p.outgoing(body) != pair
            || !header.all(|(op, _)| scalar(op))
            || !p.ops(then_region).is_empty()
            || p.yielded(then_region)? != &state[..2]
            || p.region(step).terminator?.exit != Exit::Continue
        {
            return None;
        }
        let next = &p.outgoing(step)[fold.slot..fold.slot + 3];
        if next[2] != state[2] {
            return None;
        }
        self.change(step, state, &next[..2], axes, elements, fold)
    }

    fn change(
        &self,
        region: RegionId,
        state: &[ValueId],
        result: &[ValueId],
        axes: &[Axis],
        elements: ShapeId,
        fold: &mut Fold,
    ) -> Option<()> {
        let p = self.defs.source;
        let ops: Vec<_> = p.walk(region).filter(|(op, _)| !scalar(op)).collect();
        if let &[
            (
                &Op::If {
                    then_region,
                    else_region,
                    ..
                },
                out,
            ),
        ] = ops.as_slice()
        {
            if out != result {
                return None;
            }
            return self.branch([then_region, else_region], state, axes, elements, fold);
        }
        let (&Op::BufferReplace { operands, shape }, out) = *ops.last()? else {
            return None;
        };
        if result != out {
            return None;
        }
        let put = p.values(operands);
        let Some((outer, inner)) = axes.split_first() else {
            return (ops.len() == 1 && shape == elements && put.starts_with(state)).then_some(());
        };
        if shape != outer.build.shape {
            return None;
        }
        let (child, arms) = self.restored(&ops, put, state, shape)?;
        // Replacing a cell may change the physical start of its slice.
        // Only the branch returning it and the access itself may use it.
        let reads = if inner.is_empty() { 2 } else { 3 };
        if self.uses[child[1].index()] != reads {
            return None;
        }
        fold.widths.insert(state[0], p.constant_value(outer.width)?);
        self.branch(arms, &child, inner, elements, fold)
    }

    fn restored(
        &self,
        ops: &[(&Op, &[ValueId])],
        put: &[ValueId],
        state: &[ValueId],
        shape: ShapeId,
    ) -> Option<([ValueId; 3], [RegionId; 2])> {
        let p = self.defs.source;
        let (fields, tail) = ops.split_last_chunk::<4>()?;
        let (&Op::BufferEmpty { .. }, empty) = tail[0] else {
            return None;
        };
        let (&clear, cleared) = tail[1];
        let Op::BufferReplace {
            operands,
            shape: stored,
        } = clear
        else {
            return None;
        };
        let (&branch, changed) = tail[2];
        let Op::If {
            then_region,
            else_region,
            ..
        } = branch
        else {
            return None;
        };
        let take = p.values(operands);

        if stored != shape
            || !take.starts_with(state)
            || take[4] != empty[0]
            || p.constant_value(take[5]) != Some(0)
            || p.constant_value(take[6]) != Some(0)
            || &put[..2] != cleared
            || put[2..4] != take[2..4]
            || &put[4..6] != changed
        {
            return None;
        }
        let child = self.child(fields, state, take[3], shape)?;
        if child[2] != put[6] {
            return None;
        }
        Some((child, [then_region, else_region]))
    }

    fn child(
        &self,
        fields: &[(&Op, &[ValueId])],
        state: &[ValueId],
        at: ValueId,
        shape: ShapeId,
    ) -> Option<[ValueId; 3]> {
        let mut child = [state[0]; 3];
        if fields.len() != 3 {
            return None;
        }
        for (i, &(&op, out)) in fields.iter().enumerate() {
            let Op::BufferField {
                buffer,
                start,
                index,
                shape: read,
            } = op
            else {
                return None;
            };
            let Op::Binary {
                op: Binary::Add,
                left,
                right,
            } = self.defs.op(start)?
            else {
                return None;
            };
            if buffer != state[0]
                || shape != read
                || usize::try_from(index).ok()? != i
                || left != state[1]
                || right != at
            {
                return None;
            }
            child[i] = out[0];
        }
        Some(child)
    }

    fn branch(
        &self,
        arms: [RegionId; 2],
        state: &[ValueId],
        axes: &[Axis],
        elements: ShapeId,
        fold: &mut Fold,
    ) -> Option<()> {
        let p = self.defs.source;
        for [skip, edit] in [arms, [arms[1], arms[0]]] {
            if p.ops(skip).is_empty() && p.yielded(skip)? == &state[..2] {
                return self.change(edit, state, p.yielded(edit)?, axes, elements, fold);
            }
        }
        None
    }
}

impl Fold {
    // Inline the sole call. The buffer carries all cells through each
    // original bounds check. A failed check still returns it unchanged.
    pub(super) fn write(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        args: Range,
        data: ValueId,
        size: ValueId,
    ) -> ValueId {
        let p = r.source();
        let mut inputs = r.args(args);
        inputs[self.slot] = data;
        r.stand(p.values(p.region(self.entry).params), &inputs);
        let class = b.class(data);
        let length = self.slot + 2;
        for (&op, out) in p.walk(self.entry) {
            if let Op::Loop { initial, body } = op {
                let mut held = r.held(body);
                held[self.slot] = class;
                // A uniqueness check before the loop may copy the slice.
                // Carry the physical length beside the buffer and start.
                // Only the original bounds check needs the number of rows.
                let mut seed = r.args(initial);
                let height = std::mem::replace(&mut seed[length], size);
                return b.loop_at(&held, &seed, &[class, Class::Word], |b, params| {
                    let mut edit = Edit {
                        widths: &self.widths,
                        class,
                        length,
                        size: params[length],
                    };
                    let mut logical = params.to_vec();
                    logical[length] = height;
                    r.region(b, body, &logical, &mut edit);
                })[0];
            }
            r.plain(b, op, out);
        }
        unreachable!("checked fold")
    }
}

#[derive(Clone, Copy)]
struct Edit<'a> {
    widths: &'a HashMap<ValueId, u64>,
    class: Class,
    length: usize,
    size: ValueId,
}

impl Pass for Edit<'_> {
    fn exit(&mut self, r: &Rebuild<'_>, b: &mut Builder, end: Terminator) -> bool {
        if end.exit != Exit::Continue {
            return false;
        }
        let mut next = r.args(end.values);
        next[self.length] = self.size;
        b.continue_(&next);
        true
    }

    fn op(&mut self, r: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                let mut other = *self;
                let pair = b.if_(
                    r.value(condition),
                    &[self.class, Class::Word],
                    |b| r.region(b, then_region, &[], self),
                    |b| r.region(b, else_region, &[], &mut other),
                );
                r.stand(results, &pair);
            }
            Op::BufferField {
                buffer,
                start,
                index,
                ..
            } => {
                let width = b.constant(Class::Word, self.widths[&buffer]);
                let value = match index {
                    0 => r.value(buffer),
                    1 => b.binary(Binary::Mul, r.value(start), width),
                    _ => width,
                };
                r.stands_for(results[0], value);
            }
            Op::BufferReplace { operands, shape } => {
                self.replace(r, b, operands, shape, results);
            }
            _ => return false,
        }
        true
    }
}

impl Edit<'_> {
    fn replace(
        self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        operands: Range,
        shape: ShapeId,
        results: &[ValueId],
    ) {
        let args = r.args(operands);
        let [data, start, _, index, fields @ ..] = args.as_slice() else {
            unreachable!()
        };
        let updated = if fields.len() == 1 {
            let zero = b.constant(Class::Word, 0);
            let at = b.binary(Binary::Add, *start, *index);
            b.buffer_replace(BufferSlice::new(*data, zero, self.size), at, shape, fields)[0]
        } else if self.widths.contains_key(&r.source().values(operands)[0]) {
            *data // Clear
        } else {
            fields[0] // Restore
        };
        r.stand(results, &[updated, *start]);
    }
}
