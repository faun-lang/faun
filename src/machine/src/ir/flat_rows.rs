//! Concatenate independently built lists. At each fixed dimension the
//! next slice starts at (start + index) * width. Only the last dimension
//! needs a real buffer. Read-only ragged rows use cumulative ends instead.

mod updates;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Exit, Holds, ListForm, Op, Program, Range,
    RegionId, Relation, ShapeId, TypeId, ValueId,
};

pub(super) fn flatten(p: &Program, limit: u64) -> Option<Program> {
    // Most programs have no nested builder. Delay the two global indices.
    let mut analysis = None;
    let mut plans = HashMap::default();
    for (&op, &results) in p.ops.iter().zip(&p.results) {
        if let Op::Loop { initial, body } = op
            && let &[buffer, _, _] = p.values(results)
            && p.class(buffer).is_buffer()
            && p.values(initial).len() >= 4
            && let Some(Op::If { else_region, .. }) = p.ops(body).last()
            && p.ops(*else_region)
                .iter()
                .any(|op| matches!(op, Op::Loop { .. }))
        {
            let facts = analysis.get_or_insert_with(|| Analysis {
                defs: p.definitions(),
                uses: p.use_counts(),
            });
            if let Some(plan) = facts.plan(initial, body, p.values(results), limit) {
                plans.insert(body, plan);
            }
        }
    }
    if plans.is_empty() {
        return None;
    }

    let mut declared = rewrite::Declarations::of(p);
    let offsets = plans
        .values()
        .any(|plan| plan.stride.is_none() && p.constant_value(plan.axes[0].width).is_none())
        .then(|| {
            declared
                .types
                .declare("Row offsets", Holds::Elements(ListForm::Slice))
        });
    let mut write = Write {
        offsets,
        plans,
        reads: HashMap::default(),
        updates: HashMap::default(),
    };
    Some(rewrite::rebuild_declared(p, declared, &mut write))
}

const fn straight(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Shift { .. }
            | Op::Convert { .. }
            | Op::Binary { .. }
            | Op::BufferEmpty { .. }
            | Op::Loop { .. }
            | Op::BufferAppend { .. }
    )
}

struct Analysis<'a> {
    defs: Definitions<'a>,
    uses: Vec<usize>,
}

struct Build {
    step: RegionId,
    counter: usize,
    shape: ShapeId,
    fields: Range,
}

struct Axis {
    build: Build,
    ty: TypeId,
    width: ValueId,
    readers: Vec<ValueId>,
}

struct Plan {
    update: Option<updates::Fold>,
    axes: Vec<Axis>,
    elements: ShapeId,
    ty: TypeId,
    stride: Option<ValueId>,
}

impl Analysis<'_> {
    fn plan(&self, initial: Range, body: RegionId, slice: &[ValueId], limit: u64) -> Option<Plan> {
        let p = self.defs.source;
        let (mut axes, build, ty) = self.dimensions(initial, body, limit)?;

        let outer = &axes[0];
        let stride = p
            .values(p.region(body).params)
            .iter()
            .position(|&v| v == outer.width)
            .filter(|&i| p.outgoing(outer.build.step)[i] == outer.width)
            .map(|i| p.values(initial)[i]);
        let update = self.update(slice, &axes, build.shape);
        self.readers(
            update.as_ref().map_or(slice[0], |fold| fold.result),
            &mut axes,
        )?;
        Some(Plan {
            update,
            axes,
            elements: build.shape,
            ty,
            stride,
        })
    }

    fn dimensions(
        &self,
        initial: Range,
        body: RegionId,
        limit: u64,
    ) -> Option<(Vec<Axis>, Build, TypeId)> {
        let p = self.defs.source;
        let mut build = self.build(initial, body, 3)?;
        let height = p.values(initial)[build.counter];
        let maximum = |v| p.constant_value(v).or_else(|| p.class(v).facts()?.high);
        let mut size = maximum(height)?;
        // Leave room for the leading offset.
        if size >= limit {
            return None;
        }
        let mut axes = Vec::new();
        let ty = loop {
            let (ty, child, width) = self.row(&build)?;
            size = size.checked_mul(maximum(width)?)?;
            if size > limit {
                return None;
            }
            axes.push(Axis {
                build,
                ty,
                width,
                readers: Vec::new(),
            });
            build = child;
            if matches!(p.shaped(build.shape), [Class::Bounded(bounds)] if matches!(bounds.high, Some(1..)))
            {
                break ty;
            }
        };
        if p.ops(build.step)
            .iter()
            .any(|op| matches!(op, Op::Loop { .. }))
            || (axes.len() > 1
                && !axes
                    .iter()
                    .all(|a| matches!(p.constant_value(a.width), Some(1..))))
        {
            return None;
        }
        Some((axes, build, ty))
    }

    fn row(&self, outer: &Build) -> Option<(TypeId, Build, ValueId)> {
        let p = self.defs.source;
        let fields = &p.values(outer.fields)[3..];
        let &[row, _, _] = fields else { return None };
        let Class::Buffer(ty) = p.class(row) else {
            return None;
        };
        let mut loops = p.walk(outer.step).filter_map(|(&op, results)| match op {
            Op::Loop { initial, body } => Some((initial, body, results)),
            _ => None,
        });
        let (args, child, results) = loops.next()?;
        if !matches!(results.len(), 2 | 3)
            || !fields.starts_with(results)
            || loops.next().is_some()
            || results.iter().any(|v| self.uses[v.index()] != 1)
            || p.shaped(outer.shape) != [Class::Buffer(ty).erased(), Class::Word, Class::Word]
        {
            return None;
        }
        let inner = self.build(args, child, results.len())?;
        let width = p.values(args)[inner.counter];
        if results.len() == 2
            && (p.constant_value(width).is_none()
                || p.constant_value(width) != p.constant_value(fields[2]))
        {
            return None;
        }
        (p.class(p.values(inner.fields)[0]) == Class::Buffer(ty)).then_some((ty, inner, width))
    }

    // Exactly one append per round. No intermediate slice, even its length,
    // may be observed when we substitute the prefix built by earlier rows.
    fn build(&self, initial: Range, body: RegionId, returned: usize) -> Option<Build> {
        let p = self.defs.source;
        let &[empty, start_at, length] = p.values(initial).last_chunk()?;
        if p.constant_value(start_at) != Some(0) || p.constant_value(length) != Some(0) {
            return None;
        }
        let Op::BufferEmpty { shape } = self.defs.op(empty)? else {
            return None;
        };
        let state = p.values(p.region(body).params);
        let slice = state.last_chunk::<3>()?;
        let &[buf, start, len] = slice;
        let (counter, step) = self.countdown(body, &slice[..returned])?;
        let &[after, at, longer] = p.outgoing(step).last_chunk()?;
        // The done arm returns the slice (sometimes without a known
        // length), the append reads it and the increment reads the length.
        // Only the back edge may read the new slice.
        if p.class(empty) != p.class(buf)
            || p.class(len) != Class::Word
            || [buf, start, len, after, at, longer].map(|v| self.uses[v.index()])
                != [2, 2, returned, 1, 1, 1]
            || !super::reuse::is_step(p, step, longer, Binary::Add, len)
        {
            return None;
        }
        let mut appends = p.walk(step).filter_map(|(&op, results)| match op {
            Op::BufferAppend { operands, shape } => Some((operands, shape, results)),
            _ => None,
        });
        let (fields, stored, results) = appends.next()?;
        if appends.next().is_some()
            || results != [after, at]
            || stored != shape
            || !p.values(fields).starts_with(slice)
        {
            return None;
        }
        Some(Build {
            step,
            counter,
            shape,
            fields,
        })
    }

    fn countdown(&self, body: RegionId, answer: &[ValueId]) -> Option<(usize, RegionId)> {
        let p = self.defs.source;
        let mut ops = p.walk(body);
        let (
            &Op::If {
                condition,
                then_region,
                else_region: step,
            },
            results,
        ) = ops.next_back()?
        else {
            return None;
        };
        let (left, (0, _)) = super::chain::equal_to_number(p, &self.defs, condition)? else {
            return None;
        };
        let state = p.values(p.region(body).params);
        let i = state.iter().position(|&v| v == left)?;
        let next = p.outgoing(step);
        if i >= state.len() - 3
            || p.region(body).terminator?.exit != Exit::Break
            || p.outgoing(body) != results
            || !p.ops(then_region).is_empty()
            || p.yielded(then_region)? != answer
            || p.region(step).terminator?.exit != Exit::Continue
            || !ops.all(|(op, _)| matches!(op, Op::Constant { .. } | Op::Compare { .. }))
            || !p.ops(step).iter().all(straight)
            || !super::reuse::is_step(p, step, next[i], Binary::Sub, left)
        {
            return None;
        }
        Some((i, step))
    }

    // A reader loop can carry the rows unchanged. Account for every use,
    // including returns, calls and any back edges that would replace them.
    fn carried(&self, buffer: ValueId) -> Option<(Vec<ValueId>, usize)> {
        let p = self.defs.source;
        let mut readers = vec![buffer];
        let mut seen = 0;
        for op in &p.ops {
            if let Op::Loop { initial, body } = *op {
                for (i, &arg) in p.values(initial).iter().enumerate() {
                    if arg != buffer {
                        continue;
                    }
                    let param = p.values(p.region(body).params)[i];
                    let edges = p.exits(body, Exit::Continue);
                    if !edges.iter().all(|edge| edge[i] == param) {
                        return None;
                    }
                    seen += 1 + edges.len();
                    readers.push(param);
                }
            }
        }
        Some((readers, seen))
    }

    fn readers(&self, buffer: ValueId, axes: &mut [Axis]) -> Option<()> {
        let p = self.defs.source;
        let (mut readers, mut seen) = self.carried(buffer)?;
        let depth = axes.len();
        for (level, axis) in axes.iter_mut().enumerate() {
            let mut rows = HashSet::default();
            for (&op, &results) in p.ops.iter().zip(&p.results) {
                if let Op::BufferField {
                    buffer,
                    shape,
                    index,
                    ..
                } = op
                    && shape == axis.build.shape
                    && readers.contains(&buffer)
                {
                    seen += 1;
                    let result = p.values(results)[0];
                    if index == 0 {
                        if p.class(result) != Class::Buffer(axis.ty) {
                            return None;
                        }
                        rows.insert(result);
                    }
                }
            }
            if rows.is_empty() || seen != self.count(&readers) {
                return None;
            }
            axis.readers = readers;
            seen = self.joins(&mut rows, level + 1 < depth)?;
            readers = rows.into_iter().collect();
        }
        // A selected row must not keep the whole matrix alive, or be updated.
        for op in &p.ops {
            if let Op::BufferField { buffer, .. } = op
                && readers.contains(buffer)
            {
                seen += 1;
            }
        }
        (seen == self.count(&readers)).then_some(())
    }

    fn count(&self, values: &[ValueId]) -> usize {
        values.iter().map(|v| self.uses[v.index()]).sum()
    }

    // The innermost row is an ordinary slice. For a virtual row, the
    // fallback of a bounds-checked lookup must itself be empty.
    fn joins(&self, rows: &mut HashSet<ValueId>, virtual_row: bool) -> Option<usize> {
        let p = self.defs.source;
        let mut seen = 0;
        for (&op, &results) in p.ops.iter().zip(&p.results) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = op
            {
                for (arm, other) in [(then_region, else_region), (else_region, then_region)] {
                    let Some(values) = p.yielded(arm) else {
                        continue;
                    };
                    for (i, &value) in values.iter().enumerate() {
                        if rows.contains(&value) {
                            if virtual_row
                                && !matches!(
                                    self.defs.op(p.yielded(other)?[i]),
                                    Some(Op::BufferEmpty { .. })
                                )
                            {
                                return None;
                            }
                            rows.insert(p.values(results)[i]);
                            seen += 1;
                        }
                    }
                }
            }
        }
        Some(seen)
    }
}

struct Write {
    updates: HashMap<ValueId, (updates::Fold, Plan, Rows, ValueId)>,
    offsets: Option<TypeId>,
    plans: HashMap<RegionId, Plan>,
    reads: HashMap<ValueId, Rows>,
}

#[derive(Clone, Copy)]
struct Rows {
    data: ValueId,
    index: Index,
}

#[derive(Clone, Copy)]
enum Index {
    Stride(ValueId),
    Ends(ValueId, ShapeId),
}

impl Pass for Write {
    fn op(&mut self, r: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } => {
                let Some(mut plan) = self.plans.remove(&body) else {
                    return false;
                };
                let (rows, height, size) = plan.write(r, b, initial, body, self);
                if let Some(fold) = plan.update.take() {
                    self.updates.insert(fold.result, (fold, plan, rows, size));
                } else {
                    plan.bind(r, b, rows, self);
                }
                // The old buffer now only feeds unused loop parameters.
                let args = r.args(initial);
                let empty = args[args.len() - 3];
                r.stand(results, &[empty, b.constant(Class::Word, 0), height]);
            }
            Op::Call { args, .. } if !results.is_empty() => {
                let Some((fold, plan, mut rows, size)) = self.updates.remove(&results[0]) else {
                    return false;
                };
                rows.data = fold.write(r, b, args, rows.data, size);
                plan.bind(r, b, rows, self);
                let empty = r.args(args)[fold.slot];
                r.stand(results, &[empty, b.constant(Class::Word, 0)]);
            }
            Op::BufferField {
                buffer,
                start,
                index,
                ..
            } => {
                let Some(rows) = self.reads.get(&buffer) else {
                    return false;
                };
                let value = rows.field(b, r.value(start), index);
                r.stands_for(results[0], value);
            }
            _ => return false,
        }
        true
    }
}

impl Rows {
    fn field(self, b: &mut Builder, i: ValueId, field: u32) -> ValueId {
        if field == 0 {
            return self.data;
        }
        match self.index {
            Index::Stride(width) => {
                if field == 1 {
                    b.binary(Binary::Mul, i, width)
                } else {
                    width
                }
            }
            Index::Ends(table, shape) => {
                let at = |b: &mut Builder, i| {
                    b.buffer_field(Class::Word, shape, BufferPosition::new(table, i), 0)
                };
                let start = at(b, i);
                if field == 1 {
                    return start;
                }
                let one = b.constant(Class::Word, 1);
                let next = b.binary(Binary::Add, i, one);
                let end = at(b, next);
                b.binary(Binary::Sub, end, start)
            }
        }
    }
}

impl Plan {
    fn bind(&self, r: &Rebuild<'_>, b: &mut Builder, rows: Rows, pass: &mut Write) {
        for (level, axis) in self.axes.iter().enumerate() {
            let data = self
                .axes
                .get(level + 1)
                .map_or(rows.data, |next| b.buffer_empty(axis.ty, next.build.shape));
            let index = if level == 0 {
                rows.index
            } else {
                Index::Stride(
                    b.constant(
                        Class::Word,
                        r.source()
                            .constant_value(axis.width)
                            .expect("fixed dimension"),
                    ),
                )
            };
            for &reader in &axis.readers {
                pass.reads.insert(reader, Rows { data, index });
            }
        }
    }

    fn write(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        pass: &mut Write,
    ) -> (Rows, ValueId, ValueId) {
        let height = b.convert(
            Class::Word,
            r.value(r.source().values(initial)[self.axes[0].build.counter]),
        );
        let zero = b.constant(Class::Word, 0);
        let (index, size) = if let Some(rectangle) = self.rectangle(r, b, height) {
            rectangle
        } else {
            // Count first. Growing the buffer can temporarily cost more than
            // separate rows. Only the scalar arithmetic for each width repeats.
            let shape = b.shape(&[Class::Word]);
            let one = b.constant(Class::Word, 1);
            let count = b.binary(Binary::Add, height, one);
            let table = b.buffer_room(pass.offsets.expect("variable widths"), count, shape);
            let table = b.buffer_append(BufferSlice::new(table, zero, zero), shape, &[zero])[0];
            let fill = Fill {
                depth: 0,
                total: zero,
                initial,
                body,
                buffer: table,
                offsets: Some(shape),
            };
            let [table, size] = self.fill(r, b, fill, pass);
            (Index::Ends(table, shape), size)
        };
        let buffer = self.reserve(b, size);
        let fill = Fill {
            depth: 0,
            total: zero,
            initial,
            body,
            buffer,
            offsets: None,
        };
        let [data, _] = self.fill(r, b, fill, pass);
        (Rows { data, index }, height, size)
    }

    fn rectangle(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        height: ValueId,
    ) -> Option<(Index, ValueId)> {
        let width = self
            .stride
            .map(|v| b.convert(Class::Word, r.value(v)))
            .or_else(|| {
                r.source()
                    .constant_value(self.axes[0].width)
                    .map(|w| b.constant(Class::Word, w))
            })?;
        let mut size = b.binary(Binary::Mul, height, width);
        for axis in &self.axes[1..] {
            let extent = b.constant(
                Class::Word,
                r.source()
                    .constant_value(axis.width)
                    .expect("fixed dimension"),
            );
            size = b.binary(Binary::Mul, size, extent);
        }
        Some((Index::Stride(width), size))
    }

    fn reserve(&self, b: &mut Builder, size: ValueId) -> ValueId {
        let zero = b.constant(Class::Word, 0);
        let empty = b.compare(Relation::Equal, size, zero);
        b.if_(
            empty,
            &[Class::Buffer(self.ty)],
            |b| {
                let data = b.buffer_empty(self.ty, self.elements);
                b.yield_(&[data]);
            },
            |b| {
                let data = b.buffer_room(self.ty, size, self.elements);
                b.yield_(&[data]);
            },
        )[0]
    }

    // Carry a buffer, total elements and row count in place of the old slice.
    fn fill(&self, r: &Rebuild<'_>, b: &mut Builder, fill: Fill, pass: &mut Write) -> [ValueId; 2] {
        let p = r.source();
        let mut args = r.args(fill.initial);
        let mut held = r.held(fill.body);
        let n = held.len() - 3;
        held[n] = b.class(fill.buffer);
        args[n] = fill.buffer;
        args[n + 1] = fill.total;
        let results = [held[n], Class::Word];
        let built = b.loop_at(&held, &args, &results, |b, params| {
            let state = p.values(p.region(fill.body).params);
            r.stand(&state[..n], &params[..n]);
            r.stands_for(state[n + 2], params[n + 2]);
            for (&op, results) in p.walk(fill.body) {
                if let Op::If { condition, .. } = op {
                    b.exit_if(r.value(condition), |b| b.break_(&params[n..n + 2]));
                } else {
                    r.plain(b, op, results);
                }
            }
            let prefix = [params[n], params[n + 1]];
            self.step(r, b, prefix, fill, pass);
        });
        [built[0], built[1]]
    }

    fn step(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        [mut data, total]: [ValueId; 2],
        fill: Fill,
        pass: &mut Write,
    ) {
        let p = r.source();
        let axis = &self.axes[fill.depth];
        let mut end = total;
        for (&op, results) in p.walk(axis.build.step) {
            match op {
                Op::Loop { initial, body } if fill.depth + 1 < self.axes.len() => {
                    let inner = fill.child(initial, body, data, total);
                    [data, end] = self.fill(r, b, inner, pass);
                }
                Op::Loop { initial, body } => {
                    let width = b.convert(Class::Word, r.value(axis.width));
                    end = b.binary(Binary::Add, total, width);
                    if fill.offsets.is_none() {
                        let mut args = r.args(initial);
                        let last = args.len() - 1;
                        args[last - 2] = data;
                        args[last] = total;
                        data = b.loop_at(&r.held(body), &args, &r.classes(results), |b, inner| {
                            r.region(b, body, inner, pass);
                        })[0];
                    }
                }
                Op::BufferAppend { .. } => {}
                _ => r.plain(b, op, results),
            }
        }
        let next = p.outgoing(axis.build.step);
        let n = next.len() - 3;
        let mut args: Vec<_> = next[..n].iter().map(|&v| r.value(v)).collect();
        let count = r.value(next[n + 2]);
        if let Some(shape) = fill.offsets {
            let zero = b.constant(Class::Word, 0);
            data = b.buffer_append(BufferSlice::new(data, zero, count), shape, &[end])[0];
        }
        args.extend([data, end, count]);
        b.continue_(&args);
    }
}

#[derive(Clone, Copy)]
struct Fill {
    depth: usize,
    total: ValueId,
    initial: Range,
    body: RegionId,
    buffer: ValueId,
    offsets: Option<ShapeId>,
}

impl Fill {
    const fn child(self, initial: Range, body: RegionId, buffer: ValueId, total: ValueId) -> Self {
        Self {
            initial,
            body,
            buffer,
            total,
            depth: self.depth + 1,
            ..self
        }
    }
}
