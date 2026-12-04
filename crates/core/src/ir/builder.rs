//! Scoped construction of instruction regions.
//!
//! [`Program::define`] and [`Program::try_define`] start construction; this
//! module owns the temporary instructions, results, and transfer state.

use super::model::{
    Binary, Class, DataId, Direction, Exit, FunctionId, Offset, Op, Range, Region, RegionId,
    Relation, ShapeId, Terminator, ValueId, Width, wrap,
};
use super::program::Program;

/// Accumulates one region.
///
/// Its instructions are appended to the program only when the region is
/// finished, which is what keeps a region's run of them contiguous while
/// nested regions are being built inside it.
#[derive(Debug)]
pub struct Builder<'a> {
    program: &'a mut Program,
    params: Range,
    ops: Vec<Op>,
    results: Vec<Range>,
    terminator: Option<Terminator>,
}

impl Builder<'_> {
    /// Build a root region using its already-reserved parameter values.
    pub(super) fn build<E>(
        program: &mut Program,
        entry: Range,
        build: impl FnOnce(&mut Builder, &[ValueId]) -> Result<(), E>,
    ) -> Result<Region, E> {
        let params = program.values(entry).to_vec();
        let mut builder = Builder {
            program,
            params: entry,
            ops: Vec::new(),
            results: Vec::new(),
            terminator: None,
        };
        build(&mut builder, &params)?;
        Ok(builder.finish())
    }

    /// What class a value has, for a decision that has to be made before
    /// the values it is about are built -- an `if` is told what its arms
    /// leave with before either arm is lowered.
    #[must_use]
    pub fn class(&self, value: ValueId) -> Class {
        self.program.class(value)
    }

    /// The classes a function's parameters were declared at, which is what
    /// a call to it hands over.
    #[must_use]
    pub fn takes(&self, function: FunctionId) -> &[Class] {
        self.program
            .signature(self.program.functions[function].params)
    }

    pub fn constant(&mut self, class: Class, value: u64) -> ValueId {
        let value = wrap(class, value);
        self.push_one(Op::Constant { value }, class)
    }

    /// An arbitrary-precision constant, kept compactly in the data pool.
    pub fn natural(&mut self, value: &num_bigint::BigUint) -> ValueId {
        let data = self.program.intern(&value.to_bytes_le());
        self.push_one(Op::NaturalConstant(data), Class::Natural)
    }

    /// One already placed in the data pool, which is how a pass rebuilding
    /// a program keeps the bytes it was given rather than placing a second
    /// copy of them beside the first.
    pub fn kept_natural(&mut self, data: DataId) -> ValueId {
        self.push_one(Op::NaturalConstant(data), Class::Natural)
    }

    /// Place immutable bytes in the program and return their datum handle.
    pub fn data(&mut self, bytes: &[u8]) -> DataId {
        self.program.intern(bytes)
    }

    pub fn address_of(&mut self, data: DataId) -> ValueId {
        self.push_one(Op::AddressOf(data), Class::Address)
    }

    /// Construct an immutable algebraic object from borrowed fields.
    pub fn cell(&mut self, tag: u32, shape: ShapeId, fields: &[ValueId]) -> ValueId {
        let fields = self.program.hold(fields);
        self.push_one(Op::Cell { tag, fields, shape }, Class::Cell)
    }

    /// The shape whose leaves are `classes`, which an object or a buffer's
    /// elements are stored as.
    pub fn shape(&mut self, classes: &[Class]) -> ShapeId {
        self.program.shape(classes)
    }

    /// Read a cell's constructor tag.
    pub fn cell_tag(&mut self, cell: ValueId) -> ValueId {
        self.push_one(Op::CellTag { cell }, Class::Word)
    }

    /// Read one field of an object of `shape` as `class`.
    pub fn cell_field(
        &mut self,
        (class, shape): (Class, ShapeId),
        cell: ValueId,
        index: u32,
    ) -> ValueId {
        self.push_one(Op::CellField { cell, index, shape }, class)
    }

    /// A buffer holding no elements, which is to hold elements of `shape`.
    pub fn buffer_empty(&mut self, shape: ShapeId) -> ValueId {
        self.push_one(Op::BufferEmpty { shape }, Class::Buffer)
    }

    /// A buffer holding one element per byte of `elements`, each the value
    /// of `shape`'s one scalar leaf, laid out before the program runs.
    pub fn buffer_known(&mut self, elements: DataId, shape: ShapeId, bytes: u8) -> ValueId {
        self.push_one(
            Op::BufferKnown {
                elements,
                shape,
                bytes,
            },
            Class::Buffer,
        )
    }

    /// The object `known` describes, laid out before the program runs: a
    /// cell where it has a tag, and otherwise a buffer. The same object
    /// asked for twice is one object.
    pub fn known(&mut self, known: super::Known) -> ValueId {
        let class = if known.tag.is_some() {
            Class::Cell
        } else {
            Class::Buffer
        };
        let id = self.program.known_object(known);
        self.push_one(Op::Known(id), class)
    }

    /// Where an object known before the program runs is described, the
    /// same id for the same object.
    pub fn known_object(&mut self, known: super::Known) -> super::KnownId {
        self.program.known_object(known)
    }

    /// The object known before the program runs that `id` names.
    pub(super) fn known_of(&self, id: super::KnownId) -> &super::Known {
        self.program.known(id)
    }

    /// The known object `id` already names, as `class`.
    pub(super) fn push_known(&mut self, id: super::KnownId, class: Class) -> ValueId {
        self.push_one(Op::Known(id), class)
    }

    /// The number a constant of this region wrote `value` as, where one did.
    #[must_use]
    pub fn known_number(&self, value: ValueId) -> Option<u64> {
        let at = self
            .results
            .iter()
            .rposition(|&results| self.program.values(results).contains(&value))?;
        match self.ops[at] {
            Op::Constant { value } => Some(value),
            _ => None,
        }
    }

    /// Put one element, as its leaves, before the sequence of `len` elements
    /// from `start` of `buffer`: the buffer and start of the longer one.
    pub fn buffer_push(
        &mut self,
        (buffer, start, len): (ValueId, ValueId, ValueId),
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let mut operands = vec![buffer, start, len];
        operands.extend_from_slice(fields);
        let operands = self.program.hold(&operands);
        self.two(Op::BufferPush { operands, shape })
    }

    /// The sequence `(buffer, start, len)`, its elements of `shape`,
    /// followed by the element whose leaves are `fields`: the buffer and
    /// start of the longer one.
    pub fn buffer_append(
        &mut self,
        (buffer, start, len): (ValueId, ValueId, ValueId),
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let mut operands = vec![buffer, start, len];
        operands.extend_from_slice(fields);
        let operands = self.program.hold(&operands);
        self.two(Op::BufferAppend { operands, shape })
    }

    /// The sequence `(buffer, start, len)`, its elements of `shape`, with
    /// the element at `index`, below `len`, replaced by the one whose leaves
    /// are `fields`: the buffer and start of the sequence written.
    pub fn buffer_replace(
        &mut self,
        (buffer, start, len): (ValueId, ValueId, ValueId),
        index: ValueId,
        shape: ShapeId,
        fields: &[ValueId],
    ) -> [ValueId; 2] {
        let mut operands = vec![buffer, start, len, index];
        operands.extend_from_slice(fields);
        let operands = self.program.hold(&operands);
        self.two(Op::BufferReplace { operands, shape })
    }

    /// The sequence `(buffer, start, len)`, its elements of `shape`, with
    /// the `count` elements from `from` written over those from `to`, no
    /// later than `from`: the buffer and start of the sequence written.
    pub fn buffer_move(
        &mut self,
        (buffer, start, len): (ValueId, ValueId, ValueId),
        (from, count, to): (ValueId, ValueId, ValueId),
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self.program.hold(&[buffer, start, len, from, count, to]);
        self.two(Op::BufferMove { operands, shape })
    }

    /// Put the elements of the sequence `from`, last first, before the
    /// sequence `onto`, each a buffer, a start and a length, their elements
    /// of `shape`: the buffer and start of the joined one.
    pub fn buffer_prepend(
        &mut self,
        (buffer, start, len): (ValueId, ValueId, ValueId),
        (from, from_start, from_len): (ValueId, ValueId, ValueId),
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self
            .program
            .hold(&[buffer, start, len, from, from_start, from_len]);
        self.two(Op::BufferPrepend { operands, shape })
    }

    /// The elements of the sequence `first`, in order, followed by those of
    /// `then`, each a buffer, a start and a length, their elements of
    /// `shape`: the buffer and start of the joined one.
    pub fn buffer_extend(
        &mut self,
        first: (ValueId, ValueId, ValueId),
        then: (ValueId, ValueId, ValueId),
        shape: ShapeId,
    ) -> [ValueId; 2] {
        let operands = self
            .program
            .hold(&[first.0, first.1, first.2, then.0, then.1, then.2]);
        self.two(Op::BufferExtend { operands, shape })
    }

    /// A buffer nothing else holds with room for `count` elements of `shape`,
    /// holding none of them.
    pub fn buffer_room(&mut self, count: ValueId, shape: ShapeId) -> ValueId {
        self.push_one(Op::BufferRoom { count, shape }, Class::Buffer)
    }

    /// Where element `start` of `buffer`, whose elements are of `shape`,
    /// lies.
    pub fn buffer_at(&mut self, (buffer, start): (ValueId, ValueId), shape: ShapeId) -> ValueId {
        self.push_one(
            Op::BufferAt {
                buffer,
                start,
                shape,
            },
            Class::Address,
        )
    }

    /// Hold `value` until here.
    pub fn keep(&mut self, value: ValueId) {
        self.push(Op::Keep { value }, &[]);
    }

    /// Take another claim to `value`.
    pub fn claim(&mut self, value: ValueId) {
        self.push(Op::Claim { value }, &[]);
    }

    /// Give up a claim to `value`.
    pub fn release(&mut self, value: ValueId) {
        self.push(Op::Release { value }, &[]);
    }

    /// An instruction answering a sequence's buffer and start.
    fn two(&mut self, op: Op) -> [ValueId; 2] {
        let [buffer, start] = self.push(op, &[Class::Buffer, Class::Word])[..] else {
            unreachable!("a sequence is answered as a buffer and a start")
        };
        [buffer, start]
    }

    /// Read leaf `index` of element `start` of `buffer`, whose elements are
    /// of `shape`, as `class`.
    pub fn buffer_field(
        &mut self,
        (class, shape): (Class, ShapeId),
        (buffer, start): (ValueId, ValueId),
        index: u32,
    ) -> ValueId {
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

    /// As wide as its left operand, which is what a program building its own
    /// IR means by an operation on two values of one width.
    pub fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> ValueId {
        let class = self.program.class(left);
        self.binary_at(class, op, left, right)
    }

    /// And at a width said outright, for a tier that worked out what the
    /// answer can be before working out what reads it: two and two are two
    /// bits each and four is three.
    pub fn binary_at(
        &mut self,
        class: Class,
        op: Binary,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        self.push_one(Op::Binary { op, left, right }, class)
    }

    /// A value with its bits moved, written at `class`.
    ///
    /// The distance is a number here rather than a value, because a shift is
    /// only ever written by recognising a product or quotient by a power of
    /// two known before the program runs.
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

    /// Unordered-or-less-or-equal, as one comparison: for a machine that
    /// compares IEEE values itself.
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

    /// Unordered-or-less-or-equal, expressed on IEEE bit patterns.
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

    /// A load whose value is known to be one `class` holds: what was written
    /// there was, so reading it as that takes nothing off.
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

    /// `float` of the patterns `operands` hold, a pattern of its format.
    pub fn float(&mut self, float: barb::float::Float, operands: &[ValueId]) -> ValueId {
        let operands = self.program.hold(operands);
        self.push_one(
            Op::Float { float, operands },
            Class::fixed(float.format.bits()),
        )
    }

    /// `count` of the bits of `value`, a number of its width.
    pub fn count(&mut self, count: barb::BitCount, value: ValueId) -> ValueId {
        self.push_one(
            Op::Count { count, value },
            Class::Held(barb::Bounds {
                low: 0,
                high: Some(u64::from(count.bits)),
            }),
        )
    }

    pub fn convert(&mut self, class: Class, value: ValueId) -> ValueId {
        self.push_one(Op::Convert { value }, class)
    }

    pub fn call(&mut self, function: FunctionId, args: &[ValueId]) -> Vec<ValueId> {
        let returns = self.program.functions[function].returns.classes();
        let args = self.program.hold(args);
        self.push_from(Op::Call { function, args }, returns)
    }

    /// Call a function declared to return exactly one value, without building
    /// a temporary result vector. The result class comes from its signature.
    /// Argument and control-flow validity are still checked by validation.
    ///
    /// # Panics
    /// If the function ID is invalid, the region already has an explicit
    /// transfer, or the signature has zero/multiple results or never returns.
    /// Result-arity rejection happens before appending call operands or values.
    pub fn call_one(&mut self, function: FunctionId, args: &[ValueId]) -> ValueId {
        self.open();
        let returns = self.program.function(function).returns.classes();
        let &[class] = self.program.signature(returns) else {
            panic!("call_one requires exactly one result");
        };
        let args = self.program.hold(args);
        self.push_one(Op::Call { function, args }, class)
    }

    pub fn if_(
        &mut self,
        condition: ValueId,
        results: &[Class],
        then: impl FnOnce(&mut Builder),
        otherwise: impl FnOnce(&mut Builder),
    ) -> Vec<ValueId> {
        let then_region = self.region(&[], |builder, _| then(builder));
        let else_region = self.region(&[], |builder, _| otherwise(builder));
        let op = Op::If {
            condition,
            then_region,
            else_region,
        };
        self.push(op, results)
    }

    /// One where `first` holds and then what `second` works out holds,
    /// nought otherwise: `second` is asked only where `first` holds, so a
    /// target tests the two in turn and writes no number for either.
    pub fn both(
        &mut self,
        first: ValueId,
        second: impl FnOnce(&mut Builder) -> ValueId,
    ) -> ValueId {
        self.if_(
            first,
            &[Class::Word],
            |b| {
                let second = second(b);
                b.yield_(&[second]);
            },
            |b| {
                let nought = b.constant(Class::Word, 0);
                b.yield_(&[nought]);
            },
        )[0]
    }

    /// Do `then` where `condition` holds, and nothing where it does not.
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

    /// Do `otherwise` where `condition` does not hold.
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

    /// Where `condition` holds, do `then`, which leaves the region itself:
    /// it returns, breaks, continues or calls what never returns.
    pub fn leave_if(&mut self, condition: ValueId, then: impl FnOnce(&mut Builder)) {
        self.if_(condition, &[], then, |b| b.yield_(&[]));
    }

    /// Where `condition` does not hold, do `otherwise`, which leaves the
    /// region itself.
    pub fn leave_unless(&mut self, condition: ValueId, otherwise: impl FnOnce(&mut Builder)) {
        self.if_(condition, &[], |b| b.yield_(&[]), otherwise);
    }

    /// Call `fail`, which never returns, where `condition` holds.
    pub fn fail_if(&mut self, condition: ValueId, fail: FunctionId) {
        self.leave_if(condition, |b| {
            b.call(fail, &[]);
        });
    }

    /// Call `fail`, which never returns, where `condition` does not hold.
    pub fn fail_unless(&mut self, condition: ValueId, fail: FunctionId) {
        self.leave_unless(condition, |b| {
            b.call(fail, &[]);
        });
    }

    /// The body runs with `initial`, then with whatever each `Continue`
    /// carries. `results` are the classes a `Break` leaves with.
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
        let initial = self.program.hold(initial);
        self.push(Op::Loop { initial, body }, results)
    }

    // Explicit transfers close the region. Its callback returns no token.

    pub fn ret(&mut self, values: &[ValueId]) {
        self.exit(Exit::Return, values);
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

    fn exit(&mut self, exit: Exit, values: &[ValueId]) {
        self.open();
        self.terminator = Some(Terminator {
            exit,
            values: self.program.hold(values),
        });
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
        let entry = self.program.mint(params);
        let params: Vec<_> = self.program.values(entry).to_vec();

        let mut builder = Builder {
            program: self.program,
            params: entry,
            ops: Vec::new(),
            results: Vec::new(),
            terminator: None,
        };
        build(&mut builder, &params);
        let region = builder.finish();

        self.program.regions.push(region)
    }

    /// The same, for results a signature already names.
    fn push_from(&mut self, op: Op, returns: Range) -> Vec<ValueId> {
        self.open();
        let results = self.program.mint_from(returns);
        let values = self.program.values(results).to_vec();
        self.ops.push(op);
        self.results.push(results);
        values
    }

    /// One result, which is every operation but a call and a construct that
    /// carries values out. Answers the value itself, so that the common case
    /// never builds a list to take the first of.
    fn push_one(&mut self, op: Op, class: Class) -> ValueId {
        self.open();
        let (value, results) = self.program.mint_one(class);
        self.ops.push(op);
        self.results.push(results);
        value
    }

    fn push(&mut self, op: Op, classes: &[Class]) -> Vec<ValueId> {
        self.open();
        let results = self.program.mint(classes);
        let values = self.program.values(results).to_vec();
        self.ops.push(op);
        self.results.push(results);
        values
    }

    /// Append this region's instructions to the program, where they become
    /// one contiguous run.
    fn finish(self) -> Region {
        let start = self.program.ops.len();
        let len = self.ops.len();
        self.program.ops.extend_from_slice(&self.ops);
        self.program.results.extend_from_slice(&self.results);

        Region {
            params: self.params,
            ops: Range::of(start, len),
            terminator: self.terminator,
        }
    }
}
