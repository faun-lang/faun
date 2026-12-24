//! Build functions through [`Program::declare`] and [`Program::define`].
//! Validation rejects calls to the entry because only a target can enter it.

use super::builder::Builder;
use super::contract::{Contract, Effects, Frequency};
use super::model::{
    Class, DataId, Definition, Exit, Function, FunctionId, Op, Origin, Parameter, Range, Region,
    RegionId, Returns, ShapeId, Span, Symbol, Terminator, ValueId,
};
use barb::index::{Pool, append_range};
use barb::places::{PlaceId, Places};

/// The first function must have a body and one word result.
#[derive(Clone, Debug, Default)]
pub struct Program {
    pub(super) chunks: Vec<super::byte_lanes::Chunk>,
    pub(super) layout: Option<super::Layout>,
    /// The target's word, from lowering for one target on; none for a
    /// program built for every target.
    pub(super) word: Option<super::WordWidth>,
    /// The widest float, in bits, the target compares itself, or zero:
    /// from lowering for one target on.
    pub(super) compared_floats: u16,
    /// Narrow targets may support cells without the natural runtime.
    pub(super) runtime_cells: bool,
    /// Whether a loop walking down from a cell to one of its fields
    /// borrows the cells: where the target gives up a chain of cells down
    /// its last field in no stack, so that a tree given up after a walk
    /// needs no more of it than one given up during the walk.
    pub(super) walks_borrow: bool,
    pub(super) runtime_naturals: bool,
    /// Targets keep datum offsets and supply only the base address.
    pub(super) data: Vec<u8>,
    pub(super) globals: Vec<u8>,
    pub(super) spans: Pool<DataId, Span>,
    pub(super) functions: Pool<FunctionId, Function>,
    pub(super) classes: Pool<ValueId, Class>,
    pub(super) signature: Vec<Class>,
    pub(super) parameters: Vec<Parameter>,
    pub(super) ops: Vec<Op>,
    /// Separate result storage lets passes read only the instructions.
    pub(super) results: Vec<Range>,
    pub(super) operands: Vec<ValueId>,
    pub(super) regions: Pool<RegionId, Region>,
    /// Names are unique and stored contiguously.
    pub(super) names: Vec<u8>,
    pub(super) symbols: Pool<Symbol, Range>,
    /// Each shape reserves one class per leaf in `shaped`.
    pub(super) shapes: Pool<ShapeId, Range>,
    pub(super) shaped: Vec<Class>,
    pub(super) stored_lists:
        std::collections::BTreeMap<ShapeId, Box<[super::packing::StoredField]>>,
    /// Rebuilt programs share known objects until one adds an object.
    pub(super) known: std::rc::Rc<Knowns>,
    pub(super) types: Types,
    /// What wrote each constant and conversion, so that a builder
    /// converting one again writes the constant or converts the original.
    pub(super) convertible: Pool<ValueId, Option<Convertible>>,
    /// Converts that reclassify a word using the source range proof.
    pub(super) fitted: rustc_hash::FxHashSet<ValueId>,
    /// Where the allocator keeps its blocks, for a test to read after a run.
    pub(super) kept_heap: Option<super::natural::KeptHeap>,
    pub(super) census: Option<FunctionId>,
    pub(super) placed: Placed,
}

/// Where source wrote what the program holds.
#[derive(Clone, Debug, Default)]
pub(super) struct Placed {
    /// Where it wrote what is being written now: the place of each call and
    /// each value written meanwhile.
    pub(super) writing: Option<PlaceId>,
    /// The place of each value, for as many values as the last that has one.
    pub(super) values: Vec<Option<PlaceId>>,
    pub(super) places: Places,
}

impl Placed {
    /// For a program made from this one, with no value yet.
    pub(super) fn emptied(&self) -> Self {
        Self {
            places: self.places.clone(),
            ..Self::default()
        }
    }

    fn note(&mut self, value: ValueId) {
        if let Some(known) = self.values.get_mut(value.index()) {
            *known = self.writing;
        } else if self.writing.is_some() {
            self.values.resize(value.index(), None);
            self.values.push(self.writing);
        }
    }
}

/// What each cell and buffer type holds. Rebuilt programs share the table
/// until one adds a type.
#[derive(Clone, Debug, Default)]
pub(super) struct Types {
    pool: std::rc::Rc<Pool<super::TypeId, super::Type>>,
}

impl Types {
    pub(super) fn get(&self, ty: super::TypeId) -> Option<&super::Type> {
        self.pool.get(ty)
    }

    pub(super) fn declare(&mut self, name: &str, holds: super::Holds) -> super::TypeId {
        std::rc::Rc::make_mut(&mut self.pool).push(super::Type {
            name: name.into(),
            holds,
            members: Box::default(),
        })
    }

    /// A slot type of `members`, named for them.
    fn declare_slot(&mut self, members: &[super::TypeId]) -> super::TypeId {
        let names: Vec<&str> = members.iter().map(|&ty| &*self.pool[ty].name).collect();
        let slot = super::Type {
            name: names.join(" | ").into(),
            holds: self.pool[members[0]].holds,
            members: members.into(),
        };
        std::rc::Rc::make_mut(&mut self.pool).push(slot)
    }

    /// Whether an object of type `actual` may be one of type `expected`:
    /// the two are one type, or one is a slot type the other is a member
    /// of, or both are slot types sharing a member.
    fn overlap(&self, actual: super::TypeId, expected: super::TypeId) -> bool {
        if actual == expected {
            return true;
        }
        let expected = self.members(&expected);
        self.members(&actual).iter().any(|ty| expected.contains(ty))
    }

    /// The types an object held as `ty` may have been built as.
    pub(super) fn members<'a>(&'a self, ty: &'a super::TypeId) -> &'a [super::TypeId] {
        match self.pool.get(*ty).map(|ty| &*ty.members) {
            None | Some([]) => std::slice::from_ref(ty),
            Some(members) => members,
        }
    }

    /// The type of the cells a run of values of `classes` is packed in, one
    /// for each run, so that each leaf keeps its type.
    pub(super) fn packed(&mut self, classes: &[Class]) -> super::TypeId {
        let name = format!("packed {classes:?}");
        self.pool
            .position(|ty| *ty.name == *name)
            .unwrap_or_else(|| self.declare(&name, super::Holds::Cells))
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Convertible {
    Constant(u64),
    Converted(ValueId),
}
#[derive(Clone, Debug, Default)]
pub(super) struct Knowns {
    pub(super) pool: Pool<super::KnownId, super::Known>,
    ids: std::collections::HashMap<super::Known, super::KnownId>,
}

impl Program {
    #[must_use]
    pub const fn layout(&self) -> Option<super::Layout> {
        self.layout
    }

    /// The word of the target this program was lowered for, or for one built
    /// for every target the narrowest any target has.
    #[must_use]
    pub fn word(&self) -> super::WordWidth {
        self.word.unwrap_or(super::WordWidth::NARROWEST)
    }

    /// Say that the program's classes were chosen for a word of `word`.
    ///
    /// # Errors
    /// If they were chosen for another.
    pub fn bind_word(&mut self, word: super::WordWidth) -> Result<(), String> {
        if let Some(expected) = self.word
            && expected != word
        {
            return Err(format!(
                "program was lowered for a {} bit word, not {}",
                expected.bits(),
                word.bits()
            ));
        }
        self.word = Some(word);
        Ok(())
    }

    /// Targets may need to distinguish natural object addresses from scalars.
    #[must_use]
    pub const fn has_runtime_naturals(&self) -> bool {
        self.runtime_naturals
    }

    /// Whether the program lays out objects of the runtime in its data or
    /// its globals: naturals, whose handles set bit 0 of their addresses,
    /// and cells, whose addresses may hold their tags in their low bits.
    /// A target then starts each on a word.
    #[must_use]
    pub const fn has_runtime_objects(&self) -> bool {
        self.runtime_naturals || self.runtime_cells
    }

    /// Check that the target can read serialized data, and holds numbers in
    /// the word the program was lowered for.
    ///
    /// # Errors
    /// If the target layout differs from the layout or the word already bound.
    pub fn check_layout(&self, actual: super::Layout) -> Result<(), String> {
        let expected = self.layout.or_else(|| {
            self.word.map(|word| super::Layout {
                word_bits: word.bits(),
            })
        });
        if let Some(expected) = expected
            && expected != actual
        {
            return Err(format!(
                "program requires layout {expected:?}, not {actual:?}"
            ));
        }
        Ok(())
    }

    pub(crate) fn bind_layout(&mut self, layout: super::Layout) -> Result<(), String> {
        self.check_layout(layout)?;
        self.bind_word(super::WordWidth::new(layout.word_bits))?;
        self.layout = Some(layout);
        Ok(())
    }

    pub(super) fn store_operands(&mut self, values: &[ValueId]) -> Range {
        append_range(&mut self.operands, values)
    }

    /// Every read of an object must use its construction shape. A shape is a
    /// layout: objects of two types laid out alike share one.
    pub fn shape(&mut self, classes: &[Class]) -> ShapeId {
        self.shape_storing(classes, &[])
    }

    pub(super) fn shape_storing(
        &mut self,
        classes: &[Class],
        stored: &[super::packing::StoredField],
    ) -> ShapeId {
        let erased: std::borrow::Cow<'_, [Class]> = if classes.iter().any(|class| class.is_object())
        {
            classes.iter().map(|class| class.erased()).collect()
        } else {
            classes.into()
        };
        if let Some(found) = self.shapes.ids().find(|&id| {
            self.shaped[self.shapes[id].range()] == *erased
                && self.stored_lists.get(&id).map_or(&[][..], |list| list) == stored
        }) {
            return found;
        }
        let range = append_range(&mut self.shaped, &erased);
        let shape = self.shapes.push(range);
        if !stored.is_empty() {
            self.stored_lists.insert(shape, stored.into());
        }
        shape
    }

    /// A new type of cells or buffers, named for reading.
    pub fn declare_type(&mut self, name: &str, holds: super::Holds) -> super::TypeId {
        self.types.declare(name, holds)
    }

    /// A new slot type: a value of it is an object of one of `members`,
    /// two or more types of one kind that are built.
    pub fn declare_slot(&mut self, members: &[super::TypeId]) -> super::TypeId {
        self.types.declare_slot(members)
    }

    /// Whether a value of class `actual` may be read as `expected`: as
    /// [`Class::fits`] says, or a cell or buffer whose type is the other's,
    /// a slot type the other is a member of, or a member of the other. A
    /// value read from a slot as a member is narrowed: a match arm reads it
    /// so where it has tested the tag.
    #[must_use]
    pub fn fits(&self, actual: Class, expected: Class) -> bool {
        match (actual, expected) {
            (Class::Cell(actual), Class::Cell(expected))
            | (Class::Buffer(actual), Class::Buffer(expected)) => {
                self.types.overlap(actual, expected)
            }
            _ => actual.fits(expected, self.word()),
        }
    }

    /// # Panics
    /// If `ty` is not one of this program's types.
    #[must_use]
    pub fn type_(&self, ty: super::TypeId) -> &super::Type {
        &self.types.pool[ty]
    }

    pub fn type_ids(&self) -> impl Iterator<Item = super::TypeId> + use<> {
        self.types.pool.ids()
    }

    /// Read the leaves in storage order.
    ///
    /// # Panics
    /// If `shape` is not one of this program’s.
    #[must_use]
    pub fn shaped(&self, shape: ShapeId) -> &[Class] {
        &self.shaped[self.shapes[shape].range()]
    }

    pub fn shape_ids(&self) -> impl Iterator<Item = ShapeId> + '_ {
        self.shapes.ids()
    }

    /// Read a range in the signature pool.
    ///
    /// # Panics
    /// If the range is outside the signature pool.
    #[must_use]
    pub fn signature(&self, range: Range) -> &[Class] {
        &self.signature[range.range()]
    }

    /// Iterate in signature order.
    pub fn parameter_names(&self, function: FunctionId) -> impl Iterator<Item = &str> {
        self.parameters[self.functions[function].parameters.range()]
            .iter()
            .map(|parameter| self.name(parameter.name))
    }

    /// Look up a parameter by its signature position.
    ///
    /// # Panics
    /// If `function` is invalid or `at` is outside its signature.
    #[must_use]
    pub fn parameter_name(&self, function: FunctionId, at: usize) -> &str {
        self.parameter_names(function)
            .nth(at)
            .expect("a parameter in the function signature")
    }

    /// Look up a symbol in this program.
    ///
    /// # Panics
    /// If the symbol came from another program.
    #[must_use]
    pub fn name(&self, symbol: Symbol) -> &str {
        let at = self.symbols[symbol];
        std::str::from_utf8(&self.names[at.range()]).expect("a name was written as text")
    }

    /// Returns an empty slice when the region cannot fall through.
    #[must_use]
    pub fn outgoing(&self, region: RegionId) -> &[ValueId] {
        self.region(region)
            .terminator
            .map_or(&[], |term| self.values(term.values))
    }

    /// Only a yielding arm supplies values to the enclosing branch.
    pub(super) fn yielded(&self, region: RegionId) -> Option<&[ValueId]> {
        let end = self.region(region).terminator?;
        (end.exit == Exit::Yield).then(|| self.values(end.values))
    }

    /// The numbers `region` yields, where it writes nothing but constants.
    pub(super) fn yielded_numbers(&self, region: RegionId) -> Option<Vec<u64>> {
        let values = self.yielded(region)?;
        let constants = |op: &Op| matches!(op, Op::Constant { .. });
        self.ops(region).iter().all(constants).then_some(())?;
        values
            .iter()
            .map(|&value| self.constant_value(value))
            .collect()
    }

    /// What each `exit` of the loop of `body` carries: those in its arms,
    /// and not those of a loop within it, which are that loop's.
    pub(super) fn exits(&self, body: RegionId, exit: Exit) -> Vec<Vec<ValueId>> {
        let mut found = Vec::new();
        let mut regions = vec![body];
        while let Some(region) = regions.pop() {
            for op in self.ops(region) {
                if let Op::If {
                    then_region,
                    else_region,
                    ..
                } = *op
                {
                    regions.extend([then_region, else_region]);
                }
            }
            if let Some(end) = self.region(region).terminator
                && end.exit == exit
            {
                found.push(self.values(end.values).to_vec());
            }
        }
        found
    }

    #[must_use]
    pub fn values(&self, operands: Range) -> &[ValueId] {
        &self.operands[operands.range()]
    }

    /// Includes reads by instructions and explicit region exits.
    #[must_use]
    pub fn use_counts(&self) -> Vec<usize> {
        let mut counts = vec![0; self.values_count()];
        let operands = self.ops.iter().flat_map(|op| self.operands(op));
        let exits = self
            .regions
            .ids()
            .flat_map(|r| self.outgoing(r).iter().copied());
        for value in operands.chain(exits) {
            counts[value.index()] += 1;
        }
        counts
    }

    /// Iterate in operand order without allocating or descending into regions.
    ///
    /// # Panics
    /// If an operand range is out of bounds.
    #[expect(clippy::too_many_lines, reason = "one exhaustive arm per operation")]
    pub fn operands<'a>(&'a self, op: &'a Op) -> impl Iterator<Item = ValueId> + 'a {
        let then = match op {
            Op::Select { then, .. } => Some(*then),
            _ => None,
        };
        let (first, rest): (Option<ValueId>, &[ValueId]) = match op {
            Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::AddressOf(_)
            | Op::Frame { .. }
            | Op::BufferEmpty { .. }
            | Op::Known(_) => (None, &[]),
            Op::Cell { fields, .. }
            | Op::BufferPush {
                operands: fields, ..
            }
            | Op::BufferAppend {
                operands: fields, ..
            }
            | Op::BufferReplace {
                operands: fields, ..
            }
            | Op::BufferMove {
                operands: fields, ..
            }
            | Op::BufferPrepend {
                operands: fields, ..
            }
            | Op::BufferExtend {
                operands: fields, ..
            }
            | Op::BufferConcat {
                operands: fields, ..
            }
            | Op::BufferReserve {
                operands: fields, ..
            }
            | Op::BufferDifference {
                operands: fields, ..
            }
            | Op::BufferRepeat {
                operands: fields, ..
            }
            | Op::Call { args: fields, .. }
            | Op::Block {
                operands: fields, ..
            }
            | Op::Float {
                operands: fields, ..
            }
            | Op::Loop {
                initial: fields, ..
            } => (None, self.values(*fields)),
            Op::CellTag { cell: value }
            | Op::CellField { cell: value, .. }
            | Op::BufferRoom { count: value, .. }
            | Op::Keep { value }
            | Op::Claim { value }
            | Op::Release { value }
            | Op::Load { address: value, .. }
            | Op::Convert { value }
            | Op::Shift { value, .. }
            | Op::Count { value, .. }
            | Op::Truncate { value, .. }
            | Op::If {
                condition: value, ..
            } => (None, std::slice::from_ref(value)),
            Op::Binary { left, right, .. }
            | Op::Compare { left, right, .. }
            | Op::BufferField {
                buffer: left,
                start: right,
                ..
            }
            | Op::BufferAt {
                buffer: left,
                start: right,
                ..
            }
            | Op::Store {
                address: left,
                value: right,
                ..
            }
            | Op::Select {
                condition: left,
                otherwise: right,
                ..
            } => (Some(*left), std::slice::from_ref(right)),
        };
        first.into_iter().chain(then).chain(rest.iter().copied())
    }

    #[must_use]
    pub fn ops(&self, region: RegionId) -> &[Op] {
        let ops = self.regions[region].ops;
        &self.ops[ops.range()]
    }

    /// Reverse iteration lets passes inspect uses before definitions.
    pub fn walk(&self, region: RegionId) -> impl DoubleEndedIterator<Item = (&Op, &[ValueId])> {
        let ops = self.regions[region].ops;
        self.ops[ops.range()]
            .iter()
            .zip(&self.results[ops.range()])
            .map(|(op, results)| (op, &self.operands[results.range()]))
    }

    pub fn every(&self, region: RegionId) -> impl Iterator<Item = &Op> {
        self.nested(region).map(|(_, op)| op)
    }

    /// Visits operations and their results in nested regions.
    ///
    /// # Panics
    /// Panics if `region` is outside the program.
    pub fn walk_within(&self, region: RegionId) -> impl Iterator<Item = (&Op, &[ValueId])> {
        self.nested(region)
            .map(|(at, op)| (op, &self.operands[self.results[at].range()]))
    }

    // Keep the current run in the cursor. Straight-line functions never
    // allocate a stack. Visit else before then, as in the original walk.
    fn nested(&self, region: RegionId) -> impl Iterator<Item = (usize, &Op)> {
        let mut current = self.regions[region].ops.range();
        let mut pending = Vec::new();
        std::iter::from_fn(move || {
            loop {
                let Some(at) = current.next() else {
                    current = pending.pop()?;
                    continue;
                };
                let op = &self.ops[at];
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => {
                        if !current.is_empty() {
                            pending.push(current.clone());
                        }
                        pending.push(self.regions[then_region].ops.range());
                        current = self.regions[else_region].ops.range();
                    }
                    Op::Loop { body, .. } => {
                        if !current.is_empty() {
                            pending.push(current.clone());
                        }
                        current = self.regions[body].ops.range();
                    }
                    _ => {}
                }
                return Some((at, op));
            }
        })
    }

    #[must_use]
    pub fn calls(&self, function: FunctionId) -> bool {
        self.functions
            .iter()
            .filter_map(Function::body)
            .any(|body| {
                self.every(body).any(
                    |op| matches!(*op, Op::Call { function: called, .. } if called == function),
                ) || self
                    .tail_calls_within(body)
                    .any(|called| called == function)
            })
    }

    /// The functions that regions within `region` end by becoming.
    pub fn tail_calls_within(&self, region: RegionId) -> impl Iterator<Item = FunctionId> + '_ {
        let exits = self.exits_within(region);
        exits.filter_map(|terminator| match terminator.exit {
            Exit::TailCall(function) => Some(function),
            Exit::Yield | Exit::Continue | Exit::Break | Exit::Return => None,
        })
    }

    /// What ends each region within `region`, that one included.
    pub(super) fn exits_within(&self, region: RegionId) -> impl Iterator<Item = Terminator> + '_ {
        let held = self.every(region).flat_map(|op| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => vec![then_region, else_region],
            Op::Loop { body, .. } => vec![body],
            _ => Vec::new(),
        });
        let every = std::iter::once(region).chain(held);
        every.filter_map(|region| self.regions[region].terminator)
    }

    /// The name of the routine each call of one makes, as often as it is
    /// called.
    pub fn called_externals(&self) -> impl Iterator<Item = &str> + '_ {
        self.functions
            .iter()
            .filter_map(Function::body)
            .flat_map(|body| self.every(body))
            .filter_map(|op| match *op {
                Op::Call { function, .. } => self.functions[function].external(),
                _ => None,
            })
            .map(|symbol| self.name(symbol))
    }

    #[must_use]
    pub fn region(&self, region: RegionId) -> Region {
        self.regions[region]
    }

    /// Look up a function regardless of its definition state.
    ///
    /// # Panics
    /// If the ID is outside this program’s function table.
    #[must_use]
    pub fn function(&self, id: FunctionId) -> &Function {
        &self.functions[id]
    }

    #[must_use]
    pub fn functions(&self) -> &[Function] {
        self.functions.as_slice()
    }

    pub(super) fn bodies(&self) -> impl Iterator<Item = RegionId> {
        self.functions.iter().filter_map(Function::body)
    }

    /// A default program must declare a function before using this ID.
    #[must_use]
    pub const fn entry(&self) -> FunctionId {
        FunctionId(0)
    }

    #[must_use]
    pub fn data(&self) -> &[u8] {
        &self.data
    }

    #[must_use]
    pub fn globals(&self) -> &[u8] {
        &self.globals
    }

    #[must_use]
    pub fn datum(&self, data: DataId) -> Span {
        self.spans[data]
    }

    /// Read the initial bytes of a datum.
    ///
    /// # Panics
    /// If the datum lies beyond what the host addresses.
    #[must_use]
    pub fn datum_bytes(&self, data: DataId) -> &[u8] {
        let span = self.spans[data];
        let blob = match span.origin {
            Origin::Data => &self.data,
            Origin::Globals => &self.globals,
        };
        let start = usize::try_from(span.start).expect("a datum within the host");
        let len = usize::try_from(span.len).expect("a datum within the host");
        &blob[start..start + len]
    }

    #[must_use]
    pub fn class(&self, value: ValueId) -> Class {
        self.classes[value]
    }

    pub(super) fn constant_value(&self, value: ValueId) -> Option<u64> {
        match self.convertible[value] {
            Some(Convertible::Constant(number)) => Some(number),
            _ => None,
        }
    }

    #[must_use]
    pub const fn values_count(&self) -> usize {
        self.classes.len()
    }

    /// Declarations without a body are assumed to return.
    #[must_use]
    pub fn can_return(&self, function: FunctionId) -> bool {
        let Some(body) = self.functions[function].body() else {
            return true;
        };
        let mut pending = vec![body];
        while let Some(region) = pending.pop() {
            let region = self.regions[region];
            if region
                .terminator
                .is_some_and(|terminator| match terminator.exit {
                    Exit::Return => true,
                    Exit::TailCall(callee) => self.functions[callee].returns != Returns::Never,
                    Exit::Yield | Exit::Continue | Exit::Break => false,
                })
            {
                return true;
            }
            for op in &self.ops[region.ops.range()] {
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => pending.extend([then_region, else_region]),
                    Op::Loop { body, .. } => pending.push(body),
                    _ => {}
                }
            }
        }
        false
    }
}

struct ParameterRanges {
    classes: Range,
    names: Range,
}

pub(super) struct MintedValue {
    pub(super) value: ValueId,
    pub(super) range: Range,
}

impl Program {
    /// The parameterless entry is declared to return one word.
    #[must_use]
    pub fn new(entry: &str) -> (Self, FunctionId) {
        Self::new_with_params(entry, &[])
    }

    /// No target passes its entry anything, so only an evaluator can run one that
    /// takes parameters.
    #[must_use]
    pub fn new_with_params(entry: &str, params: &[(&str, Class)]) -> (Self, FunctionId) {
        let mut program = Self::default();
        let entry = program.declare_named(entry, params, &[Class::Word]);
        (program, entry)
    }

    /// Store immutable data.
    ///
    /// # Panics
    /// If the program’s data outgrows the 4 GiB a target can address.
    pub fn intern(&mut self, bytes: &[u8]) -> DataId {
        Self::place(&mut self.data, &mut self.spans, Origin::Data, bytes)
    }

    pub(super) fn known_object(&mut self, known: super::Known) -> super::KnownId {
        if let Some(&id) = self.known.ids.get(&known) {
            return id;
        }
        let knowns = std::rc::Rc::make_mut(&mut self.known);
        let id = knowns.pool.push(known.clone());
        knowns.ids.insert(known, id);
        id
    }

    #[must_use]
    pub fn known(&self, id: super::KnownId) -> &super::Known {
        &self.known.pool[id]
    }

    /// Store writable data with its initial contents in the image.
    ///
    /// # Panics
    /// If the program’s data outgrows the 4 GiB a target can address.
    pub fn global(&mut self, bytes: &[u8]) -> DataId {
        Self::place(&mut self.globals, &mut self.spans, Origin::Globals, bytes)
    }

    fn place(
        blob: &mut Vec<u8>,
        spans: &mut Pool<DataId, Span>,
        origin: Origin,
        bytes: &[u8],
    ) -> DataId {
        let start = u32::try_from(blob.len()).expect("data within 4 GiB");
        let len = u32::try_from(bytes.len()).expect("a datum within 4 GiB");
        blob.extend_from_slice(bytes);
        spans.push(Span { origin, start, len })
    }

    /// Names are interned at declarations, outside the instruction path.
    ///
    /// # Panics
    /// If the program exceeds the symbol pool’s capacity.
    pub fn symbol(&mut self, name: &str) -> Symbol {
        let matches_name = |at: &Range| &self.names[at.range()] == name.as_bytes();
        if let Some(id) = self.symbols.position(matches_name) {
            return id;
        }
        let name = append_range(&mut self.names, name.as_bytes());
        self.symbols.push(name)
    }

    /// The name is the provider’s symbol after source aliases are resolved.
    pub fn external(
        &mut self,
        name: &str,
        params: &[Class],
        returns: Returns<&[Class]>,
    ) -> FunctionId {
        let names: Vec<_> = (0..params.len()).map(|at| format!("v{at}")).collect();
        let params: Vec<_> = names
            .iter()
            .zip(params)
            .map(|(name, &class)| (name.as_str(), class))
            .collect();
        self.external_named(name, &params, returns)
    }

    /// Record where source defines `function`.
    pub fn note_written(&mut self, function: FunctionId, place: PlaceId) {
        self.functions[function].written = Some(place);
    }

    /// Record which parameter source wrote each of `function`'s is part of.
    pub(super) fn note_parameters(
        &mut self,
        function: FunctionId,
        written: impl IntoIterator<Item = Option<usize>>,
    ) {
        let range = self.functions[function].parameters.range();
        for (parameter, written) in self.parameters[range].iter_mut().zip(written) {
            parameter.written = written;
        }
    }

    /// Unused calls of this function may be removed.
    pub fn mark_inert(&mut self, function: FunctionId) {
        self.functions[function].contract.effects = Effects::Inert;
    }

    pub fn mark_cold(&mut self, function: FunctionId) {
        self.functions[function].contract.frequency = Frequency::Rare;
    }

    pub fn external_named(
        &mut self,
        name: &str,
        params: &[(&str, Class)],
        returns: Returns<&[Class]>,
    ) -> FunctionId {
        let name = self.symbol(name);
        let ParameterRanges {
            classes: params,
            names: parameters,
        } = self.sign_named(params);
        let returns = match returns {
            Returns::Never => Returns::Never,
            Returns::Values(classes) => Returns::Values(self.sign(classes)),
        };
        self.functions.push(Function {
            tree_role: None,
            written: None,
            name,
            params,
            parameters,
            returns,
            definition: Definition::External,
            contract: Contract::default(),
        })
    }

    /// Reserve a body slot so later definitions can call each other.
    pub fn declare(&mut self, name: &str, params: &[Class], returns: &[Class]) -> FunctionId {
        let names: Vec<_> = (0..params.len()).map(|at| format!("v{at}")).collect();
        let params: Vec<_> = names
            .iter()
            .zip(params)
            .map(|(name, &class)| (name.as_str(), class))
            .collect();
        self.declare_named(name, &params, returns)
    }

    pub fn declare_named(
        &mut self,
        name: &str,
        params: &[(&str, Class)],
        returns: &[Class],
    ) -> FunctionId {
        let classes: Vec<_> = params.iter().map(|(_, class)| *class).collect();
        let values = self.mint(&classes);
        let ParameterRanges {
            classes: params,
            names: parameters,
        } = self.sign_named(params);
        let body = self.regions.push(Region {
            params: values,
            ops: Range::default(),
            terminator: None,
            may_hang: false,
        });
        let name = self.symbol(name);
        let returns = self.sign(returns);
        self.functions.push(Function {
            tree_role: None,
            written: None,
            name,
            params,
            parameters,
            returns: Returns::Values(returns),
            definition: Definition::Declared(body),
            contract: Contract::default(),
        })
    }

    /// Validation requires a definition even if there are no callers.
    pub fn declare_never(&mut self, name: &str, params: &[Class]) -> FunctionId {
        let names: Vec<_> = (0..params.len()).map(|at| format!("v{at}")).collect();
        let params: Vec<_> = names
            .iter()
            .zip(params)
            .map(|(name, &class)| (name.as_str(), class))
            .collect();
        self.declare_never_named(name, &params)
    }

    pub fn declare_never_named(&mut self, name: &str, params: &[(&str, Class)]) -> FunctionId {
        let id = self.declare_named(name, params, &[]);
        self.functions[id].returns = Returns::Never;
        id
    }

    /// The callback can omit a transfer after a nonreturning instruction.
    ///
    /// # Panics
    /// If `function` is invalid or external.
    pub fn define(&mut self, function: FunctionId, build: impl FnOnce(&mut Builder, &[ValueId])) {
        let result: Result<(), std::convert::Infallible> =
            self.try_define(function, |b, params| {
                build(b, params);
                Ok(())
            });
        match result {
            Ok(()) => {}
            Err(never) => match never {},
        }
    }

    /// A failed build leaves appended pool entries available for validation.
    ///
    /// # Errors
    /// Returns the callback’s error without replacing the previous definition.
    ///
    /// # Panics
    /// If `function` is invalid or external.
    pub fn try_define<E>(
        &mut self,
        function: FunctionId,
        build: impl FnOnce(&mut Builder, &[ValueId]) -> Result<(), E>,
    ) -> Result<(), E> {
        let body = match self.functions[function].definition {
            Definition::Declared(body) | Definition::Body(body) => body,
            Definition::External => panic!("an external function cannot be defined"),
        };
        let entry = self.regions[body].params;
        // A body written while something else is being written is not at
        // that line.
        let outer = self.placed.writing.take();
        let region = Builder::build(self, entry, build);
        self.placed.writing = outer;
        self.regions[body] = region?;
        self.functions[function].definition = Definition::Body(body);
        Ok(())
    }

    fn sign(&mut self, classes: &[Class]) -> Range {
        append_range(&mut self.signature, classes)
    }

    fn sign_named(&mut self, params: &[(&str, Class)]) -> ParameterRanges {
        let classes: Vec<_> = params.iter().map(|(_, class)| *class).collect();
        let classes = self.sign(&classes);
        let names: Vec<_> = params.iter().map(|(name, _)| self.symbol(name)).collect();
        let start = self.parameters.len();
        self.parameters
            .extend(names.into_iter().map(|name| Parameter {
                name,
                passing: None,
                written: None,
            }));
        ParameterRanges {
            classes,
            names: Range::of(start, params.len()),
        }
    }

    fn mint_value(&mut self, class: Class) -> ValueId {
        self.convertible.push(None);
        let value = self.classes.push(class);
        self.placed.note(value);
        value
    }

    /// Where source wrote what wrote `value`, if anywhere.
    #[must_use]
    pub fn place_of(&self, value: ValueId) -> Option<PlaceId> {
        self.placed.values.get(value.index()).copied()?
    }

    #[must_use]
    pub const fn places(&self) -> &Places {
        &self.placed.places
    }

    /// The line a debugger shows for `op`, whose results are `results`.
    #[must_use]
    pub fn line(&self, op: Op, results: &[ValueId]) -> super::Line {
        self.places().line(self.written_at(op, results)?)
    }

    /// Where source wrote `op`, whose results are `results`: a call's own
    /// place, and otherwise the place of what it wrote. A loop that gives
    /// nothing has the place of what it carries.
    #[must_use]
    pub fn written_at(&self, op: Op, results: &[ValueId]) -> Option<PlaceId> {
        match op {
            Op::Call { at, .. } => at.0,
            Op::Loop { body, .. } if results.is_empty() => {
                let params = self.values(self.region(body).params);
                self.place_of(*params.first()?)
            }
            _ => self.place_of(*results.first()?),
        }
    }

    /// Write what follows for what source wrote at `place`, within whatever
    /// was being written. Returns what to pass [`Self::resume`] afterwards.
    pub(super) fn write_at(&mut self, place: Option<PlaceId>) -> Option<PlaceId> {
        let outer = self.placed.writing;
        self.placed.writing = self.places().join(place, outer);
        outer
    }

    pub(super) const fn resume(&mut self, outer: Option<PlaceId>) {
        self.placed.writing = outer;
    }

    pub(super) fn mint_one(&mut self, class: Class) -> MintedValue {
        let start = self.operands.len();
        let value = self.mint_value(class);
        self.operands.push(value);
        MintedValue {
            value,
            range: Range::of(start, 1),
        }
    }

    pub(super) fn mint_from(&mut self, signature: Range) -> Range {
        let start = self.operands.len();
        for at in signature.range() {
            let class = self.signature[at];
            let value = self.mint_value(class);
            self.operands.push(value);
        }
        Range::of(start, signature.len())
    }

    pub(super) fn mint(&mut self, classes: &[Class]) -> Range {
        let start = self.operands.len();
        for &class in classes {
            let value = self.mint_value(class);
            self.operands.push(value);
        }
        Range::of(start, classes.len())
    }
}
