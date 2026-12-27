//! Functions are built with [`Program::declare`] and [`Program::define`].
//! Validation rejects a call to the entry, because only a target can enter it.

use super::builder::Builder;
use super::contract::{Contract, Effects, Frequency};
use super::model::{
    Class, DataId, Definition, Exit, Function, FunctionId, Op, Origin, Parameter, Range, Reads,
    Region, RegionId, Returns, ShapeId, Span, Symbol, Termination, Terminator, ValueId,
};
use barb::index::{Pool, append_range};
use barb::places::{PlaceId, Places};

/// The destination and new element shared by insertion and replacement.
pub(super) struct BufferWrite<'a> {
    pub slice: super::BufferSlice,
    pub shape: ShapeId,
    pub fields: &'a [ValueId],
}

/// A machine IR program. Its first function is the entry, which must have a
/// body and return one word.
#[derive(Clone, Debug, Default)]
pub struct Program {
    pub(super) chunks: Vec<super::byte_lanes::Chunk>,
    pub(super) layout: Option<super::Layout>,
    /// The word of the target that the program was lowered for, or `None` if it
    /// was built for every target.
    pub(super) word: Option<super::WordWidth>,
    /// The widest float, in bits, that the target has an instruction to
    /// compare, or zero. Lowering for a target sets it.
    pub(super) compared_floats: u16,
    /// A narrow target can have cells without the natural runtime.
    pub(super) runtime_cells: bool,
    pub(super) runtime_naturals: bool,
    pub(super) data: Vec<u8>,
    pub(super) globals: Vec<u8>,
    pub(super) spans: Pool<DataId, Span>,
    pub(super) functions: Pool<FunctionId, Function>,
    pub(super) classes: Pool<ValueId, Class>,
    pub(super) signature: Vec<Class>,
    pub(super) parameters: Vec<Parameter>,
    pub(super) ops: Vec<Op>,
    /// Parallel to `ops`, so a pass can read only the instructions.
    pub(super) results: Vec<Range>,
    pub(super) operands: Vec<ValueId>,
    pub(super) regions: Pool<RegionId, Region>,
    /// The text of every symbol, end to end. No name is stored twice.
    pub(super) names: Vec<u8>,
    pub(super) symbols: Pool<Symbol, Range>,
    /// The range of each shape's classes in `shaped`, one class per leaf.
    pub(super) shapes: Pool<ShapeId, Range>,
    pub(super) shaped: Vec<Class>,
    pub(super) stored_lists:
        std::collections::BTreeMap<ShapeId, Box<[super::packing::StoredField]>>,
    /// A rebuilt program shares these until it adds one.
    pub(super) known: std::rc::Rc<Knowns>,
    pub(super) types: Types,
    /// Each value that is a constant or a conversion. If the builder converts
    /// it again, it can write a constant or convert the original value instead.
    pub(super) convertible: Pool<ValueId, Option<Convertible>>,
    /// Conversions to a narrower class that are known to keep the value,
    /// because its range is known.
    pub(super) fitted: rustc_hash::FxHashSet<ValueId>,
    /// Lets a test find the allocator's blocks after a run.
    pub(super) kept_heap: Option<super::natural::KeptHeap>,
    pub(super) census: Option<FunctionId>,
    pub(super) placed: Placed,
}

/// The source locations of the values and calls.
#[derive(Clone, Debug, Default)]
pub(super) struct Placed {
    /// The place that new calls and values are given.
    pub(super) writing: Option<PlaceId>,
    /// The place of each value. It ends at the last value that has a place, so
    /// it can be shorter than the list of values.
    pub(super) values: Vec<Option<PlaceId>>,
    pub(super) places: Places,
}

impl Placed {
    /// The same places without any values, for a program rebuilt from this one.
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

/// The type of each cell and buffer. A rebuilt program shares the table until
/// it adds a type.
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

    /// Declares a slot type of `members`, whose name lists theirs.
    fn declare_slot(&mut self, members: &[super::TypeId]) -> super::TypeId {
        let names: Vec<&str> = members.iter().map(|&ty| &*self.pool[ty].name).collect();
        let slot = super::Type {
            name: names.join(" | ").into(),
            holds: self.pool[members[0]].holds,
            members: members.into(),
        };
        std::rc::Rc::make_mut(&mut self.pool).push(slot)
    }

    /// Returns whether an object of type `actual` can also be of type
    /// `expected`. It can if the types are equal or share a member. A type that
    /// isn't a slot type is its own only member.
    pub(super) fn overlap(&self, actual: super::TypeId, expected: super::TypeId) -> bool {
        if actual == expected {
            return true;
        }
        let expected = self.members(&expected);
        self.members(&actual).iter().any(|ty| expected.contains(ty))
    }

    /// Returns the types that an object held as `ty` can have been built as.
    pub(super) fn members<'a>(&'a self, ty: &'a super::TypeId) -> &'a [super::TypeId] {
        match self.pool.get(*ty).map(|ty| &*ty.members) {
            None | Some([]) => std::slice::from_ref(ty),
            Some(members) => members,
        }
    }

    /// Returns the type of the cells that pack a run of values of `classes`.
    /// Each list of classes has its own type, so every leaf keeps its class.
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
    ids: rustc_hash::FxHashMap<super::Known, super::KnownId>,
}

/// A function exit can occur inside a nested loop. A loop exit belongs
/// only to its innermost loop.
#[derive(Clone, Copy, Debug)]
pub enum Within {
    Function,
    Loop,
}

impl Program {
    #[must_use]
    pub const fn layout(&self) -> Option<super::Layout> {
        self.layout
    }

    /// Returns the word of the target that the program was lowered for. A
    /// program built for every target gets the narrowest word that any target
    /// has.
    #[must_use]
    pub fn word(&self) -> super::WordWidth {
        self.word.unwrap_or(super::WordWidth::NARROWEST)
    }

    /// Records that the program's classes were chosen for a word of `word`.
    ///
    /// # Errors
    /// If they were chosen for another word.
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

    /// Returns whether the program's data or globals hold runtime objects. If
    /// so, the target must start each object on a word boundary.
    ///
    /// The low bits of an object's address are in use: a natural's handle sets
    /// bit 0, and a cell's address can hold its tag.
    #[must_use]
    pub const fn has_runtime_objects(&self) -> bool {
        self.runtime_naturals || self.runtime_cells
    }

    /// Checks that the target reads serialized data in the program's layout and
    /// has the word that the program was lowered for.
    ///
    /// # Errors
    /// If the target's layout differs from the layout or word already bound.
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

    /// Returns the shape for `classes`, the layout of an object's leaves. An
    /// object must be read with the shape it was built with. Objects of two
    /// types that are laid out alike share a shape.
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

    /// Declares a type of cells or buffers. The name is only for people to
    /// read.
    pub fn declare_type(&mut self, name: &str, holds: super::Holds) -> super::TypeId {
        self.types.declare(name, holds)
    }

    /// Declares a slot type, whose values are objects of any one of `members`.
    /// There must be two or more members, all cells or all buffers, that the
    /// program builds.
    pub fn declare_slot(&mut self, members: &[super::TypeId]) -> super::TypeId {
        self.types.declare_slot(members)
    }

    /// Returns whether a value of class `actual` can be read as `expected`.
    ///
    /// Two cells or two buffers fit if their types are equal or share a member.
    /// So a match arm that has tested the tag can read a slot's value as one
    /// member of the slot type. Other classes follow [`Class::fits`].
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

    /// Returns the classes of the leaves in storage order.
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

    /// Returns a range of the signature pool.
    ///
    /// # Panics
    /// If the range is outside the signature pool.
    #[must_use]
    pub fn signature(&self, range: Range) -> &[Class] {
        &self.signature[range.range()]
    }

    pub fn parameter_names(&self, function: FunctionId) -> impl Iterator<Item = &str> {
        self.parameters[self.functions[function].parameters.range()]
            .iter()
            .map(|parameter| self.name(parameter.name))
    }

    /// Returns the text of `symbol`.
    ///
    /// # Panics
    /// If the symbol came from another program.
    #[must_use]
    pub fn name(&self, symbol: Symbol) -> &str {
        let at = self.symbols[symbol];
        std::str::from_utf8(&self.names[at.range()]).expect("a name was written as text")
    }

    /// The values bound on entry to the region, in parameter order.
    #[must_use]
    pub fn params(&self, region: RegionId) -> &[ValueId] {
        self.values(self.region(region).params)
    }

    /// Returns the values that `region` ends with, or none if it has no
    /// terminator.
    #[must_use]
    pub fn outgoing(&self, region: RegionId) -> &[ValueId] {
        self.region(region)
            .terminator
            .map_or(&[], |term| self.values(term.values))
    }

    /// Returns the values that `region` yields to the branch around it, or
    /// `None` if it ends another way.
    pub(super) fn yielded(&self, region: RegionId) -> Option<&[ValueId]> {
        let end = self.region(region).terminator?;
        (end.exit == Exit::Yield).then(|| self.values(end.values))
    }

    /// Returns the numbers that `region` yields, if it contains only constants.
    pub(super) fn yielded_numbers(&self, region: RegionId) -> Option<Vec<u64>> {
        let values = self.yielded(region)?;
        let constants = |op: &Op| matches!(op, Op::Constant { .. });
        self.ops(region).iter().all(constants).then_some(())?;
        values
            .iter()
            .map(|&value| self.constant_value(value))
            .collect()
    }

    /// Lists the regions that can exit this function or loop, body first.
    #[must_use]
    pub fn regions(&self, body: RegionId, within: Within) -> Vec<RegionId> {
        let mut found = vec![body];
        let mut at = 0;
        while let Some(&region) = found.get(at) {
            for op in self.ops(region) {
                if matches!(within, Within::Function) || !matches!(op, Op::Loop { .. }) {
                    found.extend(op.regions());
                }
            }
            at += 1;
        }
        found
    }

    /// Is there a matching exit outside any nested loops?
    pub(super) fn has_exit(&self, body: RegionId, exit: Exit) -> bool {
        self.region(body)
            .terminator
            .is_some_and(|end| end.exit == exit)
            || self.ops(body).iter().any(|op| {
                op.branch()
                    .is_some_and(|(_, arms)| arms.into_iter().any(|arm| self.has_exit(arm, exit)))
            })
    }

    /// Tests whether every continue passes the parameter at a position
    /// unchanged. Collect the back edges once, only if a position is tested.
    pub(super) fn unchanged(&self, body: RegionId) -> impl Fn(usize) -> bool + '_ {
        let rounds = std::cell::OnceCell::new();
        move |at| {
            let param = self.params(body)[at];
            rounds
                .get_or_init(|| self.exits(body, Exit::Continue))
                .iter()
                .all(|round| round[at] == param)
        }
    }

    /// Returns the values passed by each `exit` of the loop with `body`. This
    /// includes exits in the arms of branches, but not those of nested loops.
    pub(super) fn exits(&self, body: RegionId, exit: Exit) -> Vec<Vec<ValueId>> {
        let mut found = Vec::new();
        let mut regions = vec![body];
        while let Some(region) = regions.pop() {
            for op in self.ops(region) {
                if let Some((_, arms)) = op.branch() {
                    regions.extend(arms);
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

    /// Counts the reads of each value by instructions and by region exits.
    #[must_use]
    pub fn use_counts(&self) -> Vec<usize> {
        let mut counts = vec![0; self.values_count()];
        for mut op in self.ops.iter().copied() {
            match op.reads() {
                Reads::Inline(values) => {
                    for value in values.into_iter().flatten() {
                        counts[value.index()] += 1;
                    }
                }
                Reads::Run(run) => {
                    for value in self.values(*run) {
                        counts[value.index()] += 1;
                    }
                }
            }
        }
        for region in self.regions.ids() {
            for value in self.outgoing(region) {
                counts[value.index()] += 1;
            }
        }
        counts
    }

    pub(super) fn buffer_write(&self, op: Op) -> Option<BufferWrite<'_>> {
        match op {
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                let write = super::BufferInsertion::read(self.values(operands));
                Some(BufferWrite {
                    slice: write.slice,
                    shape,
                    fields: write.fields,
                })
            }
            Op::BufferReplace { operands, shape } => {
                let write = super::BufferReplacement::read(self.values(operands));
                Some(BufferWrite {
                    slice: write.slice,
                    shape,
                    fields: write.fields,
                })
            }
            _ => None,
        }
    }

    /// Iterates over the operands of `op` in order, without allocating.
    /// Operands of instructions inside its regions aren't included.
    ///
    /// # Panics
    /// If an operand range is out of bounds.
    #[inline]
    pub fn operands(&self, op: &Op) -> impl Iterator<Item = ValueId> + use<'_> {
        let mut op = *op;
        let (inline, run) = match op.reads() {
            Reads::Inline(values) => (values.map(Option::<&mut _>::copied), Range::EMPTY),
            Reads::Run(run) => ([None; 3], *run),
        };
        let run = self.values(run).iter().copied();
        inline.into_iter().flatten().chain(run)
    }

    #[must_use]
    pub fn ops(&self, region: RegionId) -> &[Op] {
        let ops = self.regions[region].ops;
        &self.ops[ops.range()]
    }

    /// Both merging and threading branches require two in the same region.
    pub(super) fn branching_regions(&self) -> impl Iterator<Item = RegionId> {
        self.regions.ids().filter(|&region| {
            let branch = |op: &&Op| matches!(op, Op::If { .. });
            self.ops(region).iter().filter(branch).nth(1).is_some()
        })
    }

    /// Iterates over a region's operations and their results. A pass can go in
    /// reverse to see the uses of a value before its definition.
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

    /// Iterates over operations and their results, including those in nested
    /// regions.
    ///
    /// # Panics
    /// Panics if `region` is outside the program.
    pub fn walk_within(&self, region: RegionId) -> impl Iterator<Item = (&Op, &[ValueId])> {
        self.nested(region)
            .map(|(at, op)| (op, &self.operands[self.results[at].range()]))
    }

    // `pending` stays empty in a function without branches or loops, so walking
    // one doesn't allocate. An else region is visited before its then region.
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

    /// Returns the functions that `region`, or a region within it, tail-calls.
    pub fn tail_calls_within(&self, region: RegionId) -> impl Iterator<Item = FunctionId> + '_ {
        let exits = self.exits_within(region);
        exits.filter_map(|terminator| match terminator.exit {
            Exit::TailCall(function) => Some(function),
            Exit::Yield | Exit::Continue | Exit::Break | Exit::Return => None,
        })
    }

    /// Returns the terminators of `region` and of every region within it.
    pub(super) fn exits_within(&self, region: RegionId) -> impl Iterator<Item = Terminator> + '_ {
        self.regions_within(region)
            .filter_map(|id| self.regions[id].terminator)
    }

    /// Visit the body first and nested regions as their enclosing operations are read.
    pub(super) fn regions_within(&self, region: RegionId) -> impl Iterator<Item = RegionId> + '_ {
        std::iter::once(region).chain(self.every(region).flat_map(Op::regions))
    }

    /// Returns the name of the external routine that each call uses. A routine
    /// called twice is listed twice.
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

    /// Returns a function, whether or not it is defined yet.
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

    /// Returns the first function. A program made with `default` has none until
    /// one is declared.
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

    /// Returns the initial bytes of a datum.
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

    /// Returns whether two pairs hold the same values or equal constants, in
    /// either order.
    pub(super) fn are_same(&self, pair: [ValueId; 2], other: [ValueId; 2]) -> bool {
        let is_same = |a: ValueId, b: ValueId| {
            a == b
                || self
                    .constant_value(a)
                    .is_some_and(|a| self.constant_value(b) == Some(a))
        };
        let [first, second] = other;
        [[first, second], [second, first]]
            .iter()
            .any(|&other| is_same(pair[0], other[0]) && is_same(pair[1], other[1]))
    }

    #[must_use]
    pub const fn values_count(&self) -> usize {
        self.classes.len()
    }

    /// Returns whether a call to `function` can come back. A function without a
    /// body is assumed to return.
    #[must_use]
    pub fn can_return(&self, function: FunctionId) -> bool {
        let Some(body) = self.functions[function].body() else {
            return true;
        };
        self.exits_within(body)
            .any(|terminator| match terminator.exit {
                Exit::Return => true,
                Exit::TailCall(callee) => self.functions[callee].returns != Returns::Never,
                Exit::Yield | Exit::Continue | Exit::Break => false,
            })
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
    /// Creates a program whose entry takes no parameters and returns one word.
    #[must_use]
    pub fn new(entry: &str) -> (Self, FunctionId) {
        Self::new_with_params(entry, &[])
    }

    /// Creates a program whose entry takes `params`. Only an evaluator can run
    /// it, since no target passes anything to the entry.
    #[must_use]
    pub fn new_with_params(entry: &str, params: &[(&str, Class)]) -> (Self, FunctionId) {
        let mut program = Self::default();
        let entry = program.declare_named(entry, params, &[Class::Word]);
        (program, entry)
    }

    /// Stores immutable data.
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

    /// Stores writable data with these initial contents.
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

    /// Returns the symbol for `name`, adding it if it is new. The search is
    /// linear, so call this for a declaration and not for each instruction.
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

    /// Declares an external function. `name` is the provider’s symbol, not a
    /// source alias.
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

    pub fn note_written(&mut self, function: FunctionId, place: PlaceId) {
        self.functions[function].written = Some(place);
    }

    /// Records, for each parameter of `function`, which source parameter it is
    /// or is a part of.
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

    /// Allows a call of `function` to be removed if nothing reads its results.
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

    /// Declares a function to define later. Functions declared first can call
    /// each other.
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
        let values = self.mint(classes.iter().copied());
        let ParameterRanges {
            classes: params,
            names: parameters,
        } = self.sign_named(params);
        let body = self.regions.push(Region {
            params: values,
            ops: Range::default(),
            terminator: None,
            termination: Termination::Unsaid,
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

    /// Declares a function that never returns. Validation requires a definition
    /// even if nothing calls it.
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

    /// Defines a declared function. `build` can leave out the terminator after
    /// an instruction that never returns.
    ///
    /// # Panics
    /// If `function` is invalid or external.
    pub fn define(&mut self, function: FunctionId, build: impl FnOnce(&mut Builder, &[ValueId])) {
        self.batch().define(function, build);
    }

    /// Defines a declared function with a callback that can fail. What a failed
    /// build added to the program's pools stays there.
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
        self.batch().try_define(function, build)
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

    /// Returns the source location of `value`, if it has one.
    #[must_use]
    pub fn place_of(&self, value: ValueId) -> Option<PlaceId> {
        self.placed.values.get(value.index()).copied()?
    }

    #[must_use]
    pub const fn places(&self) -> &Places {
        &self.placed.places
    }

    /// Returns the line that a debugger shows for `op`, whose results are
    /// `results`.
    #[must_use]
    pub fn line(&self, op: Op, results: &[ValueId]) -> super::Line {
        self.places().line(self.written_at(op, results)?)
    }

    /// Returns the source location of `op`, whose results are `results`.
    ///
    /// A call has its own location. Any other operation has the location of its
    /// first result, or for a loop without results, of its first parameter.
    #[must_use]
    pub fn written_at(&self, op: Op, results: &[ValueId]) -> Option<PlaceId> {
        match op {
            Op::Call { at, .. } => at.0,
            Op::Loop { body, .. } if results.is_empty() => {
                let params = self.params(body);
                self.place_of(*params.first()?)
            }
            _ => self.place_of(*results.first()?),
        }
    }

    /// Gives the values written from here on the location `place`, within the
    /// current one. Returns the previous location to pass to [`Self::resume`].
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

    pub(super) fn mint(&mut self, classes: impl Iterator<Item = Class>) -> Range {
        let start = self.operands.len();
        for class in classes {
            let value = self.mint_value(class);
            self.operands.push(value);
        }
        Range::of(start, self.operands.len() - start)
    }
}
