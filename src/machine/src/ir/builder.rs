//! Build regions through [`Program::define`] or [`Program::try_define`].
//! A region’s instructions stay contiguous even when it builds nested regions.

use barb::places::PlaceId;

use super::model::{
    Binary, BufferMove, BufferPosition, BufferSlice, Class, DataId, Definition, Direction, Exit,
    FunctionId, Offset, Op, Range, Region, RegionId, Relation, ShapeId, Termination, Terminator,
    TypeId, ValueId, Width, wrap,
};
use super::program::{Convertible, Program};

/// Regions append their instructions only when complete.
#[derive(Debug)]
pub struct Builder<'a> {
    program: &'a mut Program,
    params: Range,
    // Open regions share a stack. Each owns the suffix from its base until
    // it closes and leaves that space for the next sibling.
    base: usize,
    ops: &'a mut Vec<Op>,
    results: &'a mut Vec<Range>,
    terminator: Option<Terminator>,
    termination: Termination,
}

/// A batch of function definitions shares one stack of unfinished regions.
/// Finishing a body copies its instructions into the program and empties
/// the stack. A failed definition can leave instructions on it.
pub(super) struct Batch<'a> {
    program: &'a mut Program,
    params: Vec<ValueId>,
    ops: Vec<Op>,
    results: Vec<Range>,
}

impl Program {
    pub(super) const fn batch(&mut self) -> Batch<'_> {
        Batch {
            program: self,
            params: Vec::new(),
            ops: Vec::new(),
            results: Vec::new(),
        }
    }
}

impl Batch<'_> {
    pub(super) fn define(
        &mut self,
        function: FunctionId,
        build: impl FnOnce(&mut Builder, &[ValueId]),
    ) {
        self.try_define::<std::convert::Infallible>(function, |b, params| {
            build(b, params);
            Ok(())
        })
        .unwrap();
    }

    pub(super) fn try_define<E>(
        &mut self,
        function: FunctionId,
        build: impl FnOnce(&mut Builder, &[ValueId]) -> Result<(), E>,
    ) -> Result<(), E> {
        let body = match self.program.functions[function].definition {
            Definition::Declared(body) | Definition::Body(body) => body,
            Definition::External => panic!("an external function cannot be defined"),
        };
        let entry = self.program.regions[body].params;
        // A body can be defined while its caller is being written. Its values
        // don't belong to the caller's source line.
        let outer = self.program.placed.writing.take();
        let region = self.build(entry, build);
        self.program.placed.writing = outer;
        self.program.regions[body] = region?;
        self.program.functions[function].definition = Definition::Body(body);
        Ok(())
    }

    fn build<E>(
        &mut self,
        entry: Range,
        build: impl FnOnce(&mut Builder, &[ValueId]) -> Result<(), E>,
    ) -> Result<Region, E> {
        self.params.clear();
        self.params.extend_from_slice(self.program.values(entry));
        self.ops.clear();
        self.results.clear();
        let mut builder = Builder {
            program: self.program,
            params: entry,
            base: 0,
            ops: &mut self.ops,
            results: &mut self.results,
            terminator: None,
            termination: Termination::Unsaid,
        };
        build(&mut builder, &self.params)?;
        Ok(builder.finish())
    }
}

impl Builder<'_> {
    /// [`Program::write_at`] for the program being built.
    pub(super) fn write_at(&mut self, place: Option<PlaceId>) -> Option<PlaceId> {
        self.program.write_at(place)
    }

    /// Write in place of an operation that source wrote at `place`:
    /// what `write` writes is at that place.
    pub fn in_place_of<T>(
        &mut self,
        place: Option<PlaceId>,
        write: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let outer = self.write_at(place);
        let written = write(self);
        self.resume(outer);
        written
    }

    /// Where source wrote what is being written.
    pub(super) const fn writing(&self) -> Option<PlaceId> {
        self.program.placed.writing
    }

    pub(super) const fn resume(&mut self, outer: Option<PlaceId>) {
        self.program.resume(outer);
    }

    /// A place on `line` of `file`, for a test to write at.
    #[cfg(test)]
    pub(super) fn on_line(&self, file: &str, line: u32) -> PlaceId {
        self.program.places().on_line(file, line)
    }

    pub(super) const fn census(&self) -> Option<FunctionId> {
        self.program.census
    }

    /// Expand selected instructions without renaming the rest of the program.
    /// Keep all regions, parameters, terminators and operand runs. Only the
    /// two parallel instruction arrays need repacking when a run grows.
    /// A replacement either has no result or ends by defining its one result.
    pub(super) fn expand<T>(
        program: &mut Program,
        select: impl Fn(&Program, Op) -> Option<T>,
        mut write: impl FnMut(&mut Builder, T) -> Option<ValueId>,
    ) {
        if !program.ops.iter().any(|&op| select(program, op).is_some()) {
            return;
        }
        let ops = std::mem::take(&mut program.ops);
        let results = std::mem::take(&mut program.results);
        program.ops.reserve_exact(ops.len() + ops.len() / 16);
        program
            .results
            .reserve_exact(results.len() + results.len() / 16);
        // New nested regions and helper functions already contain expanded code.
        let mut batch = program.batch();
        for at in 0..batch.program.regions.len() {
            let id = RegionId::at(at);
            let range = batch.program.region(id).ops.range();
            let old = &ops[range.clone()];
            let runs = &results[range];
            let range = if old.iter().any(|&op| select(batch.program, op).is_some()) {
                batch
                    .build::<std::convert::Infallible>(Range::EMPTY, |b, _| {
                        for (&op, &run) in old.iter().zip(runs) {
                            if let Some(item) = select(b.program, op) {
                                let place = b.program.written_at(op, b.program.values(run));
                                let value = b.in_place_of(place, |b| write(b, item));
                                b.keep_result(run, value);
                            } else {
                                b.ops.push(op);
                                b.results.push(run);
                            }
                        }
                        Ok(())
                    })
                    .unwrap()
                    .ops
            } else {
                let start = batch.program.ops.len();
                batch.program.ops.extend_from_slice(old);
                batch.program.results.extend_from_slice(runs);
                Range::of(start, old.len())
            };
            batch.program.regions[id].ops = range;
        }
    }

    fn keep_result(&mut self, original: Range, replacement: Option<ValueId>) {
        let Some(value) = replacement else {
            assert!(original.is_empty());
            return;
        };
        let last = self.results.last_mut().expect("replacement instruction");
        assert_eq!(self.program.values(*last), &[value]);
        let &[old] = self.program.values(original) else {
            panic!("expected one result")
        };
        assert_eq!(self.program.class(old), self.program.class(value));
        *last = original;
    }

    /// Lowering can query classes before building the branches that use them.
    #[must_use]
    pub fn class(&self, value: ValueId) -> Class {
        self.program.class(value)
    }

    pub(super) fn list_form(&self, buffer: ValueId) -> super::ListForm {
        match self.class(buffer) {
            Class::Buffer(ty) => self.buffer_form(ty),
            Class::Address => super::ListForm::Slice,
            _ => unreachable!("a sequence has a buffer or a byte view"),
        }
    }

    pub(super) fn buffer_form(&self, ty: TypeId) -> super::ListForm {
        let super::Holds::Elements(form) = self.program.type_(ty).holds else {
            unreachable!("a buffer holds elements");
        };
        form
    }

    pub(super) fn list_length(&self, leaves: &[ValueId]) -> ValueId {
        *self.list_form(leaves[0]).length(leaves)
    }

    pub(super) fn list_slice(&mut self, leaves: &[ValueId]) -> BufferSlice {
        self.list_form(leaves[0]).slice(self, leaves)
    }

    /// Whether a value of class `actual` may be read as `expected`: see
    /// [`Program::fits`].
    #[must_use]
    pub fn fits(&self, actual: Class, expected: Class) -> bool {
        self.program.fits(actual, expected)
    }

    /// A type an object of type `ty` is built as: its first member where it
    /// is a slot type, and otherwise itself.
    #[must_use]
    pub fn built_type(&self, ty: TypeId) -> TypeId {
        self.program
            .type_(ty)
            .members
            .first()
            .copied()
            .unwrap_or(ty)
    }

    /// The word of the program being built: see [`Program::word`].
    #[must_use]
    pub fn word(&self) -> super::WordWidth {
        self.program.word()
    }

    #[must_use]
    pub fn parameter_classes(&self, function: FunctionId) -> &[Class] {
        self.program
            .signature(self.program.functions[function].params)
    }

    pub fn constant(&mut self, class: Class, value: u64) -> ValueId {
        let value = wrap(class, value);
        let result = self.push_one(Op::Constant { value }, class);
        self.program.convertible[result] = Some(Convertible::Constant(value));
        result
    }

    /// The number `value` is, where this builder made it as a constant.
    pub(super) fn constant_value(&self, value: ValueId) -> Option<u64> {
        self.program.constant_value(value)
    }

    /// The constant `value` is, read through conversions of it that each
    /// keep it, to a constant or a range of one number.
    pub(super) fn constant_through(&self, mut value: ValueId) -> Option<u64> {
        let mut through = vec![self.class(value)];
        let number = loop {
            if let Class::Bounded(bounds) = self.class(value)
                && bounds.high == Some(bounds.low)
            {
                break bounds.low;
            }
            match self.program.convertible[value] {
                Some(Convertible::Constant(number)) => break number,
                Some(Convertible::Converted(original)) if original != value => {
                    value = original;
                    through.push(self.class(value));
                }
                _ => return None,
            }
        };
        through
            .into_iter()
            .all(|class| holds(class, number))
            .then_some(number)
    }

    /// What `value` converts, where this builder wrote it as a conversion.
    pub(super) fn converted_from(&self, value: ValueId) -> Option<ValueId> {
        match self.program.convertible[value] {
            Some(Convertible::Converted(original)) => Some(original),
            _ => None,
        }
    }

    pub fn natural(&mut self, value: &num_bigint::BigUint) -> ValueId {
        let data = self.program.intern(&value.to_bytes_le());
        self.push_one(Op::NaturalConstant(data), Class::Natural)
    }

    /// Reuses the existing datum when rebuilding a program.
    pub fn natural_constant_at(&mut self, data: DataId) -> ValueId {
        self.push_one(Op::NaturalConstant(data), Class::Natural)
    }

    pub fn data(&mut self, bytes: &[u8]) -> DataId {
        self.program.intern(bytes)
    }

    pub fn address_of(&mut self, data: DataId) -> ValueId {
        self.push_one(Op::AddressOf(data), Class::Address)
    }

    /// The address of `bytes` bytes of this function's frame.
    pub fn frame(&mut self, bytes: u32, align: super::Alignment) -> ValueId {
        self.push_one(Op::Frame { bytes, align }, Class::Frame(super::Slot::Own))
    }

    /// Construction borrows its fields.
    pub fn cell(&mut self, ty: TypeId, tag: u32, shape: ShapeId, fields: &[ValueId]) -> ValueId {
        let operands = self.program.store_operands(fields);
        let cell = self.push_one(
            Op::Cell {
                tag,
                fields: operands,
                shape,
            },
            Class::Cell(ty),
        );
        self.keep_stored(shape, fields);
        cell
    }

    pub fn shape(&mut self, classes: &[Class]) -> ShapeId {
        self.program.shape(classes)
    }

    pub(super) fn shape_storing(
        &mut self,
        classes: &[Class],
        stored: &[super::packing::StoredField],
    ) -> ShapeId {
        self.program.shape_storing(classes, stored)
    }

    pub(super) fn define_routine(
        &mut self,
        name: &str,
        params: &[Class],
        returns: &[Class],
        body: impl FnOnce(&mut Builder, &[ValueId]),
    ) -> FunctionId {
        let routine = self.program.declare(name, params, returns);
        self.program.define(routine, body);
        routine
    }

    pub(super) fn mark_bounded_copy(&mut self, routine: FunctionId) {
        self.program.functions[routine].contract.bounded_copy = true;
    }

    pub(super) const fn types(&mut self) -> &mut super::program::Types {
        &mut self.program.types
    }

    pub fn cell_tag(&mut self, cell: ValueId) -> ValueId {
        self.push_one(Op::CellTag { cell }, Class::Word)
    }

    pub fn cell_field(
        &mut self,
        class: Class,
        shape: ShapeId,
        cell: ValueId,
        index: u32,
    ) -> ValueId {
        self.push_one(Op::CellField { cell, index, shape }, class)
    }

    pub fn buffer_empty(&mut self, ty: TypeId, shape: ShapeId) -> ValueId {
        self.push_one(Op::BufferEmpty { shape }, Class::Buffer(ty))
    }

    /// Equal objects share one declaration in the image.
    pub fn known(&mut self, known: super::Known, ty: TypeId) -> ValueId {
        let class = if known.tag.is_some() {
            Class::Cell(ty)
        } else {
            Class::Buffer(ty)
        };
        let id = self.program.known_object(known);
        self.push_one(Op::Known(id), class)
    }

    pub fn known_object(&mut self, known: super::Known) -> super::KnownId {
        self.program.known_object(known)
    }

    pub(super) fn known_of(&self, id: super::KnownId) -> &super::Known {
        self.program.known(id)
    }

    pub(super) fn push_known(&mut self, id: super::KnownId, class: Class) -> ValueId {
        self.push_one(Op::Known(id), class)
    }

    /// Looks only at constants in the current region.
    #[must_use]
    pub fn known_number(&self, value: ValueId) -> Option<u64> {
        let at = self.results[self.base..]
            .iter()
            .rposition(|&results| self.program.values(results).contains(&value))?;
        match self.ops[self.base + at] {
            Op::Constant { value } => Some(value),
            _ => None,
        }
    }

    /// Returns the new buffer and start in that order.
    pub fn buffer_push(
        &mut self,
        sequence: BufferSlice,
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let operands = self.store_fields(sequence.operands(), fields);
        let result = self.two(Op::BufferPush { operands, shape });
        self.keep_stored(shape, fields);
        result
    }

    /// Returns the new buffer and start in that order.
    pub fn buffer_append(
        &mut self,
        sequence: BufferSlice,
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let operands = self.store_fields(sequence.operands(), fields);
        let result = self.two(Op::BufferAppend { operands, shape });
        self.keep_stored(shape, fields);
        result
    }

    /// The replacement index must be below the sequence length.
    pub fn buffer_replace(
        &mut self,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let operands = self.store_fields([buffer, start, len, index], fields);
        let result = self.two(Op::BufferReplace { operands, shape });
        self.keep_stored(shape, fields);
        result
    }

    fn store_fields<const N: usize>(&mut self, prefix: [ValueId; N], fields: &[ValueId]) -> Range {
        self.store_operands(prefix.into_iter().chain(fields.iter().copied()))
    }

    fn keep_stored(&mut self, shape: ShapeId, fields: &[ValueId]) {
        let Some(stored) = self.program.stored_lists.get(&shape) else {
            return;
        };
        let addresses: Vec<_> = stored.iter().map(|field| fields[field.index]).collect();
        for address in addresses {
            // The destination can consume its buffer before copying. If
            // the source is in that buffer, its view still needs a claim.
            self.keep(address);
        }
    }

    /// The destination index must be at or before the source index.
    pub fn buffer_move(
        &mut self,
        BufferSlice { buffer, start, len }: BufferSlice,
        BufferMove { from, count, to }: BufferMove,
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self
            .program
            .store_operands(&[buffer, start, len, from, count, to]);
        self.two(Op::BufferMove { operands, shape })
    }

    fn store_slices(&mut self, parts: &[BufferSlice]) -> Range {
        self.store_operands(parts.iter().flat_map(|part| part.operands()))
    }

    /// Prepends the source elements in reverse order.
    pub fn buffer_prepend(
        &mut self,
        first: BufferSlice,
        from: BufferSlice,
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self.store_slices(&[first, from]);
        self.two(Op::BufferPrepend { operands, shape })
    }

    pub fn buffer_extend(
        &mut self,
        first: BufferSlice,
        then: BufferSlice,
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self.store_slices(&[first, then]);
        self.two(Op::BufferExtend { operands, shape })
    }

    pub(super) fn buffer_concat(
        &mut self,
        parts: &[BufferSlice],
        shape: ShapeId,
        format: super::model::ConcatFormat,
    ) -> ValueId {
        let operands = self.store_slices(parts);
        self.push_one(
            Op::BufferConcat {
                operands,
                shape,
                format,
            },
            self.class(parts[0].buffer),
        )
    }

    /// The room after the sequence holds no initialized elements.
    pub fn buffer_reserve(
        &mut self,
        BufferSlice { buffer, start, len }: BufferSlice,
        count: ValueId,
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self.program.store_operands(&[buffer, start, len, count]);
        self.two(Op::BufferReserve { operands, shape })
    }

    /// A fresh buffer holding `count` copies of the element `fields`.
    pub fn buffer_repeat(
        &mut self,
        ty: TypeId,
        count: ValueId,
        fields: &[ValueId],
        shape: ShapeId,
    ) -> ValueId {
        let operands = self.store_fields([count], fields);
        self.push_one(Op::BufferRepeat { operands, shape }, Class::Buffer(ty))
    }

    /// The buffer has capacity but no initialized elements.
    pub fn buffer_room(&mut self, ty: TypeId, count: ValueId, shape: ShapeId) -> ValueId {
        self.push_one(Op::BufferRoom { count, shape }, Class::Buffer(ty))
    }

    pub fn buffer_at(
        &mut self,
        BufferPosition { buffer, start }: BufferPosition,
        shape: ShapeId,
    ) -> ValueId {
        if self.class(buffer) == Class::Address {
            return super::cell::byte_offset(self, buffer, start);
        }
        self.push_one(
            Op::BufferAt {
                buffer,
                start,
                shape,
            },
            Class::Address,
        )
    }

    /// The index of the first element pair of `left` and `right` whose bytes
    /// differ, or the shorter length.
    pub fn buffer_difference(&mut self, parts: [BufferSlice; 2], shape: ShapeId) -> ValueId {
        let operands = self.store_slices(&parts);
        self.push_one(Op::BufferDifference { operands, shape }, Class::Word)
    }

    pub fn keep(&mut self, value: ValueId) {
        self.push(Op::Keep { value }, &[]);
    }

    pub fn claim(&mut self, value: ValueId) {
        self.push(Op::Claim { value }, &[]);
    }

    pub fn release(&mut self, value: ValueId) {
        self.push(Op::Release { value }, &[]);
    }

    /// A sequence operation, whose buffer is of its first operand's type.
    fn two(&mut self, op: Op) -> [ValueId; 2] {
        let sequence = op.extends().expect("an operation on a sequence");
        let buffer = self.class(self.values(sequence)[0]);
        let [buffer, start] = self.push(op, &[buffer, Class::Word])[..] else {
            unreachable!("a sequence must return a buffer and start offset")
        };
        [buffer, start]
    }

    pub fn buffer_field(
        &mut self,
        class: Class,
        shape: ShapeId,
        BufferPosition { buffer, start }: BufferPosition,
        index: u32,
    ) -> ValueId {
        if self.class(buffer) == Class::Address {
            debug_assert_eq!(index, 0);
            let at = self.buffer_at(BufferPosition::new(buffer, start), shape);
            return self.load_as(Width::Byte, at, Offset::Bytes(0), class);
        }
        self.push_one(
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            },
            class,
        )
    }

    pub fn data_len(&mut self, data: DataId) -> ValueId {
        let len = self.program.datum(data).len;
        self.constant(Class::Word, u64::from(len))
    }

    /// Uses the left operand’s class for the result.
    pub fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> ValueId {
        let class = self.program.class(left);
        self.binary_at(class, op, left, right)
    }

    pub fn binary_at(
        &mut self,
        class: Class,
        op: Binary,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        self.push_one(Op::Binary { op, left, right }, class)
    }

    /// `then` where `condition` is one, and `otherwise` where it is zero.
    pub fn select(&mut self, condition: ValueId, then: ValueId, otherwise: ValueId) -> ValueId {
        let class = self.program.class(then);
        self.select_at(class, condition, then, otherwise)
    }

    /// [`Self::select`], of `class`: a rewrite may have narrowed one value.
    pub fn select_at(
        &mut self,
        class: Class,
        condition: ValueId,
        then: ValueId,
        otherwise: ValueId,
    ) -> ValueId {
        let op = Op::Select {
            condition,
            then,
            otherwise,
        };
        self.push_one(op, class)
    }

    /// A compile-time distance permits a single machine shift.
    pub fn shift(
        &mut self,
        class: Class,
        direction: Direction,
        value: ValueId,
        by: u16,
    ) -> ValueId {
        self.push_one(
            Op::Shift {
                direction,
                value,
                by,
            },
            class,
        )
    }

    /// Use only on targets with native IEEE comparisons.
    pub(crate) fn float_not_above(
        &mut self,
        format: barb::float::Format,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let class = Class::fixed(format.bits());
        let left = self.convert(class, left);
        let right = self.convert(class, right);
        self.compare(Relation::FloatNotAbove(format), left, right)
    }

    pub(crate) fn float_not_above_in_bits(
        &mut self,
        format: barb::float::Format,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let class = Class::fixed(format.bits());
        let left = self.convert(class, left);
        let right = self.convert(class, right);
        let sign = 1u64 << (format.bits() - 1);
        let infinity = match format {
            barb::float::Format::Binary32 => 0x7f80_0000,
            barb::float::Format::Binary64 => 0x7ff0_0000_0000_0000,
        };
        let mask = self.constant(class, sign - 1);
        let infinity = self.constant(class, infinity);
        let zero = self.constant(class, 0);
        let a = self.binary(Binary::And, left, mask);
        let b = self.binary(Binary::And, right, mask);
        let nan_a = self.compare(Relation::Less, infinity, a);
        let nan_b = self.compare(Relation::Less, infinity, b);
        let unordered = self.binary(Binary::Or, nan_a, nan_b);
        let magnitude = self.binary(Binary::Or, a, b);
        let zeros = self.compare(Relation::Equal, magnitude, zero);
        let a = self.float_order_key(format, left);
        let b = self.float_order_key(format, right);
        let above = self.compare(Relation::Less, b, a);
        let no = self.constant(Class::fixed(1), 0);
        let le = self.compare(Relation::Equal, above, no);
        let accepted = self.binary(Binary::Or, unordered, zeros);
        self.binary(Binary::Or, accepted, le)
    }

    fn float_order_key(&mut self, format: barb::float::Format, value: ValueId) -> ValueId {
        let class = Class::fixed(format.bits());
        let sign = 1u64 << (format.bits() - 1);
        let mask = self.constant(class, sign - 1);
        let negative = self.compare(Relation::Less, mask, value);
        self.if_(
            negative,
            &[class],
            |b| {
                let all = b.constant(class, format.greatest());
                let key = b.binary(Binary::Xor, value, all);
                b.yield_(&[key]);
            },
            |b| {
                let sign = b.constant(class, sign);
                let key = b.binary(Binary::Or, value, sign);
                b.yield_(&[key]);
            },
        )[0]
    }

    pub fn compare(&mut self, relation: Relation, left: ValueId, right: ValueId) -> ValueId {
        let op = Op::Compare {
            relation,
            left,
            right,
        };
        self.push_one(op, Class::Word)
    }

    pub fn load(&mut self, width: Width, address: ValueId, offset: Offset) -> ValueId {
        let op = Op::Load {
            width,
            address,
            offset,
        };
        self.push_one(op, Class::Word)
    }

    /// The stored value must fit the supplied class.
    pub fn load_as(
        &mut self,
        width: Width,
        address: ValueId,
        offset: Offset,
        class: Class,
    ) -> ValueId {
        let op = Op::Load {
            width,
            address,
            offset,
        };
        self.push_one(op, class)
    }

    pub fn store(&mut self, width: Width, address: ValueId, offset: Offset, value: ValueId) {
        let op = Op::Store {
            width,
            address,
            offset,
            value,
        };
        self.push(op, &[]);
    }

    /// A product's error is `a * b - p` for the product `p`, rounded once,
    /// so it shares `p` with any other `a * b`.
    pub fn float(&mut self, float: barb::float::Float, operands: &[ValueId]) -> ValueId {
        use barb::float::{Float, Operation};
        if let (Operation::ProductError, &[a, b]) = (float.operation, operands) {
            let product = self.float(
                Float {
                    operation: Operation::Mul,
                    ..float
                },
                operands,
            );
            let error = Float {
                operation: Operation::MulSub,
                ..float
            };
            return self.float(error, &[a, b, product]);
        }
        let operands = self.program.store_operands(operands);
        self.push_one(
            Op::Float { float, operands },
            Class::fixed(float.format.bits()),
        )
    }

    /// The index a comparison or a search returns, and nothing for a copy
    /// or a fill.
    pub fn block(&mut self, block: super::block::Block, operands: &[ValueId]) -> Option<ValueId> {
        let operands = self.program.store_operands(operands);
        let op = Op::Block { block, operands };
        if let Some(class) = block.result() {
            Some(self.push_one(op, class))
        } else {
            self.push(op, &[]);
            None
        }
    }

    pub fn count(&mut self, count: barb::BitCount, value: ValueId) -> ValueId {
        self.push_one(
            Op::Count { count, value },
            Class::Bounded(barb::Bounds::new(0, Some(u64::from(count.bits)))),
        )
    }

    /// See [`Op::SwapBytes`].
    pub fn swap_bytes(&mut self, bits: u16, value: ValueId) -> ValueId {
        self.push_one(Op::SwapBytes { bits, value }, Class::fixed(bits))
    }

    /// See [`Op::Truncate`].
    pub fn truncate(&mut self, format: barb::float::Format, value: ValueId) -> ValueId {
        self.truncate_at(Class::fixed(63), format, value)
    }

    pub(super) fn truncate_at(
        &mut self,
        class: Class,
        format: barb::float::Format,
        value: ValueId,
    ) -> ValueId {
        self.push_one(Op::Truncate { format, value }, class)
    }

    /// `value` at `class`: `value` itself where it has the class, a
    /// constant where it is one the class holds, and otherwise a conversion,
    /// of what `value` was converted from where that conversion kept every
    /// bit.
    pub fn convert(&mut self, class: Class, value: ValueId) -> ValueId {
        let mut from = value;
        // An object is read as its slot's type, or as a member of it, as it is.
        if class.is_object() && self.fits(self.class(value), class) {
            return value;
        }
        loop {
            if self.program.class(from) == class {
                return from;
            }
            match self.program.convertible[from] {
                Some(Convertible::Constant(number)) if holds(class, number) => {
                    return self.constant(class, number);
                }
                Some(Convertible::Converted(original))
                    if self.program.class(original).converts_through(
                        self.program.class(from),
                        class,
                        self.program.word(),
                    ) =>
                {
                    from = original;
                }
                _ => break,
            }
        }
        let result = self.push_one(Op::Convert { value: from }, class);
        self.program.convertible[result] = Some(Convertible::Converted(from));
        result
    }

    pub(super) fn fit_word(&mut self, class: Class, value: ValueId) -> ValueId {
        if self.fits(self.class(value), class) {
            return self.convert(class, value);
        }
        let result = self.push_one(Op::Convert { value }, class);
        self.program.fitted.insert(result);
        result
    }

    pub fn call(&mut self, function: FunctionId, args: &[ValueId]) -> Vec<ValueId> {
        self.call_from(function, args.iter().copied()).to_vec()
    }

    /// Rebuild a call directly in the operand pool.
    pub(super) fn call_from(
        &mut self,
        function: FunctionId,
        args: impl Iterator<Item = ValueId>,
    ) -> &[ValueId] {
        let results = self.call_run(function, args);
        self.program.values(results)
    }

    /// Retain the run while emitting operations that can grow the pool.
    pub(super) fn call_run(
        &mut self,
        function: FunctionId,
        args: impl Iterator<Item = ValueId>,
    ) -> Range {
        self.open();
        let returns = self.program.functions[function].returns.classes();
        let args = self.store_operands(args);
        let at = super::At(self.program.placed.writing);
        let results = self.program.mint_from(returns);
        self.ops.push(Op::Call { function, args, at });
        self.results.push(results);
        results
    }

    /// Check result arity before appending operands or values.
    ///
    /// # Panics
    /// If the ID is invalid, the region is closed, or arity is not one.
    pub fn call_one(&mut self, function: FunctionId, args: &[ValueId]) -> ValueId {
        self.open();
        let returns = self.program.function(function).returns.classes();
        let &[class] = self.program.signature(returns) else {
            panic!("call_one requires exactly one result");
        };
        let args = self.program.store_operands(args);
        let at = super::At(self.program.placed.writing);
        self.push_one(Op::Call { function, args, at }, class)
    }

    pub fn if_(
        &mut self,
        condition: ValueId,
        results: &[Class],
        then: impl FnOnce(&mut Builder),
        otherwise: impl FnOnce(&mut Builder),
    ) -> Vec<ValueId> {
        let op = self.branch(condition, then, otherwise);
        self.push(op, results)
    }

    /// Build both arms before minting the results, so that a rewrite can
    /// supply their classes directly from the old instruction.
    pub(super) fn branch(
        &mut self,
        condition: ValueId,
        then: impl FnOnce(&mut Builder),
        otherwise: impl FnOnce(&mut Builder),
    ) -> Op {
        Op::If {
            condition,
            then_region: self.region(&[], |builder, _| then(builder)),
            else_region: self.region(&[], |builder, _| otherwise(builder)),
        }
    }

    /// A branch whose arms each yield one value. Use [`Self::if_`] if
    /// either arm exits instead.
    pub fn if_one(
        &mut self,
        condition: ValueId,
        class: Class,
        then: impl FnOnce(&mut Builder) -> ValueId,
        otherwise: impl FnOnce(&mut Builder) -> ValueId,
    ) -> ValueId {
        let op = self.branch(
            condition,
            |b| {
                let value = then(b);
                b.yield_(&[value]);
            },
            |b| {
                let value = otherwise(b);
                b.yield_(&[value]);
            },
        );
        self.push_one(op, class)
    }

    /// Short-circuiting lets a target branch without materializing booleans.
    pub fn both(
        &mut self,
        first: ValueId,
        second: impl FnOnce(&mut Builder) -> ValueId,
    ) -> ValueId {
        self.if_one(first, Class::Word, second, |b| b.constant(Class::Word, 0))
    }

    pub fn when(&mut self, condition: ValueId, then: impl FnOnce(&mut Builder)) {
        self.if_(
            condition,
            &[],
            |b| {
                then(b);
                b.yield_(&[]);
            },
            |b| b.yield_(&[]),
        );
    }

    pub fn unless(&mut self, condition: ValueId, otherwise: impl FnOnce(&mut Builder)) {
        self.if_(
            condition,
            &[],
            |b| b.yield_(&[]),
            |b| {
                otherwise(b);
                b.yield_(&[]);
            },
        );
    }

    /// The callback must close its region.
    pub fn exit_if(&mut self, condition: ValueId, then: impl FnOnce(&mut Builder)) {
        self.if_(condition, &[], then, |b| b.yield_(&[]));
    }

    /// The callback must close its region.
    pub fn exit_unless(&mut self, condition: ValueId, otherwise: impl FnOnce(&mut Builder)) {
        self.if_(condition, &[], |b| b.yield_(&[]), otherwise);
    }

    /// The failure routine must never return.
    pub fn fail_if(&mut self, condition: ValueId, fail: FunctionId) {
        self.exit_if(condition, |b| {
            b.call(fail, &[]);
        });
    }

    /// The failure routine must never return.
    pub fn fail_unless(&mut self, condition: ValueId, fail: FunctionId) {
        self.exit_unless(condition, |b| {
            b.call(fail, &[]);
        });
    }

    /// Break values must fit the declared result classes. The loop stays where
    /// nothing reads its results unless its body says that it ends.
    pub fn loop_(
        &mut self,
        initial: &[ValueId],
        results: &[Class],
        build: impl FnOnce(&mut Builder, &[ValueId]),
    ) -> Vec<ValueId> {
        let classes: Vec<_> = initial
            .iter()
            .map(|&value| self.program.class(value))
            .collect();
        let body = self.region(&classes, build);
        let initial = self.program.store_operands(initial);
        self.push(Op::Loop { initial, body }, results)
    }

    /// A loop holding its parameters at `params`, and starting them with
    /// `initial`. One that holds lists of either of two types may start with
    /// one of them, and is no loop of that type alone.
    pub(super) fn loop_at(
        &mut self,
        params: &[Class],
        initial: &[ValueId],
        results: &[Class],
        build: impl FnOnce(&mut Builder, &[ValueId]),
    ) -> Vec<ValueId> {
        debug_assert_eq!(params.len(), initial.len());
        let initial: Vec<_> = initial
            .iter()
            .zip(params)
            .map(|(&value, &class)| self.convert(class, value))
            .collect();
        let body = self.region(params, build);
        let initial = self.program.store_operands(&initial);
        self.push(Op::Loop { initial, body }, results)
    }

    /// Whether a round of the loop just written breaks out of it, without
    /// which nothing written after it is reached.
    pub(super) fn loop_breaks(&self) -> bool {
        let Some(&Op::Loop { body, .. }) = self.ops.last() else {
            unreachable!("asked of the loop just written");
        };
        self.program.has_exit(body, Exit::Break)
    }

    pub fn ret(&mut self, values: &[ValueId]) {
        self.exit(Exit::Return, values);
    }

    pub fn tail_call(&mut self, function: FunctionId, args: &[ValueId]) {
        self.exit(Exit::TailCall(function), args);
    }

    /// Close the region the way `exit` names.
    pub fn leave(&mut self, exit: Exit, values: &[ValueId]) {
        self.exit(exit, values);
    }

    pub fn yield_(&mut self, values: &[ValueId]) {
        self.exit(Exit::Yield, values);
    }

    pub fn continue_(&mut self, values: &[ValueId]) {
        self.exit(Exit::Continue, values);
    }

    pub fn break_(&mut self, values: &[ValueId]) {
        self.exit(Exit::Break, values);
    }

    /// Say whether the loop this is the body of ends. Writing the body of one
    /// loop into another makes neither surer to end.
    pub(super) fn ends(&mut self, termination: Termination) {
        self.termination = self.termination.max(termination);
    }

    fn exit(&mut self, exit: Exit, values: &[ValueId]) {
        self.exit_with(exit, values.iter().copied());
    }

    fn exit_with(&mut self, exit: Exit, values: impl Iterator<Item = ValueId>) {
        self.open();
        self.terminator = Some(Terminator {
            exit,
            values: self.store_operands(values),
            at: super::At(self.program.placed.writing),
        });
    }

    /// [`Self::leave`] in place of `left`.
    pub(super) fn leave_as(&mut self, left: Terminator, values: impl IntoIterator<Item = ValueId>) {
        let outer = self.write_at(left.at.0);
        self.exit_with(left.exit, values.into_iter());
        self.resume(outer);
    }

    fn open(&self) {
        assert!(
            self.terminator.is_none(),
            "a terminated region cannot be extended"
        );
    }

    fn region(
        &mut self,
        params: &[Class],
        build: impl FnOnce(&mut Builder, &[ValueId]),
    ) -> RegionId {
        self.open();
        let entry = self.program.mint(params.iter().copied());
        let params: Vec<_> = self.program.values(entry).to_vec();

        let mut builder = Builder {
            program: self.program,
            params: entry,
            base: self.ops.len(),
            ops: self.ops,
            results: self.results,
            terminator: None,
            termination: Termination::Unsaid,
        };
        build(&mut builder, &params);
        let region = builder.finish();

        self.program.regions.push(region)
    }

    /// Write `op`, whose results are of `classes`.
    pub(super) fn write(&mut self, op: Op, classes: impl Iterator<Item = Class>) -> Range {
        self.open();
        let results = self.program.mint(classes);
        self.ops.push(op);
        self.results.push(results);
        results
    }

    pub(super) fn store_operands(&mut self, values: impl Iterator<Item = ValueId>) -> Range {
        let start = self.program.operands.len();
        self.program.operands.extend(values);
        Range::of(start, self.program.operands.len() - start)
    }

    pub(super) fn values(&self, run: Range) -> &[ValueId] {
        self.program.values(run)
    }

    /// Avoid allocating a result vector for a single value.
    pub(super) fn push_one(&mut self, op: Op, class: Class) -> ValueId {
        self.open();
        let minted = self.program.mint_one(class);
        self.ops.push(op);
        self.results.push(minted.range);
        minted.value
    }

    fn push(&mut self, op: Op, classes: &[Class]) -> Vec<ValueId> {
        let results = self.write(op, classes.iter().copied());
        self.values(results).to_vec()
    }

    fn finish(self) -> Region {
        let start = self.program.ops.len();
        let len = self.ops.len() - self.base;
        // Most short branch arms contain only a terminator or one operation.
        match len {
            0 => {}
            1 => {
                self.program.ops.push(self.ops[self.base]);
                self.program.results.push(self.results[self.base]);
            }
            _ => {
                self.program.ops.extend_from_slice(&self.ops[self.base..]);
                self.program
                    .results
                    .extend_from_slice(&self.results[self.base..]);
            }
        }
        self.ops.truncate(self.base);
        self.results.truncate(self.base);

        Region {
            params: self.params,
            ops: Range::of(start, len),
            terminator: self.terminator,
            termination: self.termination,
        }
    }
}

/// Whether `number` is the same number as a constant of `class`. A word is
/// at least sixteen bits on every target.
fn holds(class: Class, number: u64) -> bool {
    match class {
        Class::Bounded(bounds) => {
            class.width().is_some()
                && number >= bounds.low
                && bounds.high.is_none_or(|high| number <= high)
        }
        Class::Word => number < 1 << 16,
        Class::Cell(_) | Class::Buffer(_) | Class::Natural | Class::Address | Class::Frame(_) => {
            false
        }
    }
}
