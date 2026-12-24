//! A deterministic reference interpreter for machine IR.
//! Execution validates only the paths it takes.

use super::natural::Run;
use super::{
    Binary, Class, Definition, Direction, Exit, FunctionId, Offset, Op, Origin, Program, Range,
    RegionId, Relation, Returns, Terminator, ValueId, Width,
};
use crate::platform::WIDE_PRODUCT;
use crate::platform::memory::MemoryRoutine;
use num_bigint::BigUint;
use number::Number;
use stack::Stack;
use std::collections::BTreeMap;
use system_memory::SystemMemory;

mod block;
mod number;
mod stack;
mod system_memory;

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub word_bits: u16,
    pub fuel: u64,
    pub max_natural_bits: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            word_bits: 64,
            fuel: 100_000,
            max_natural_bits: 1_048_576,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidConfig,
    LayoutMismatch {
        expected: super::Layout,
        actual: super::Layout,
    },
    InvalidProgram(&'static str),
    FuelExhausted,
    SizeLimit,
    DoesNotFit(Class),
    InvalidMemory,
    ReadOnlyMemory,
    Host(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for Error {}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Vec<BigUint>),
    /// A host halt payload is independent of the function signature.
    Halted(Vec<BigUint>),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Evaluation {
    pub outcome: Outcome,
    pub globals: Vec<u8>,
    /// What each mapping left at the end holds, by where it lies.
    pub mappings: BTreeMap<u64, Vec<u8>>,
    pub fuel_remaining: u64,
    pub counts: Counts,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Calls made to each function, by function; the evaluated function's
    /// own entry included.
    pub calls: Vec<u64>,
    pub stores: u64,
    pub stored_bytes: u64,
    /// Block copies run.
    pub copies: u64,
}

impl Counts {
    /// Several generated functions can share a name.
    #[must_use]
    pub fn calls_to(&self, program: &Program, name: &str) -> u64 {
        program
            .functions
            .iter_enumerated()
            .filter(|(_, function)| program.name(function.name) == name)
            .map(|(id, _)| self.calls.get(id.index()).copied().unwrap_or(0))
            .sum()
    }
}

impl Evaluation {
    #[must_use]
    pub fn returned(&self) -> Option<&[BigUint]> {
        match &self.outcome {
            Outcome::Returned(values) => Some(values),
            Outcome::Halted(_) => None,
        }
    }

    #[must_use]
    pub fn halted(&self) -> Option<&[BigUint]> {
        match &self.outcome {
            Outcome::Halted(values) => Some(values),
            Outcome::Returned(_) => None,
        }
    }
}

#[derive(Debug)]
pub enum HostResult {
    Return(Vec<BigUint>),
    Halt(Vec<BigUint>),
}

pub trait Host {
    /// # Errors
    /// A host may reject an unsupported operation or invalid arguments/memory.
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        memory: &mut Memory<'_>,
    ) -> Result<HostResult, Error>;
}

#[derive(Debug)]
pub struct RejectHost;
impl Host for RejectHost {
    fn call(&mut self, name: &str, _: &[BigUint], _: &mut Memory<'_>) -> Result<HostResult, Error> {
        Err(Error::Host(format!(
            "unsupported platform routine `{name}`"
        )))
    }
}

/// Data starts above zero, with at least a byte before globals, and frame
/// slots lie at the top of the address space.
#[derive(Debug)]
pub struct Memory<'a> {
    data: &'a [u8],
    globals: Vec<u8>,
    globals_base: u64,
    system: SystemMemory,
    fuel: u64,
    stack: Stack,
}
impl Memory<'_> {
    /// Hosts that count work read the shared fuel budget.
    #[must_use]
    pub const fn fuel_remaining(&self) -> u64 {
        self.fuel
    }

    fn locate(&self, address: u64, len: usize) -> Result<(Origin, std::ops::Range<usize>), Error> {
        let (origin, base, size) = if address >= self.globals_base {
            (Origin::Globals, self.globals_base, self.globals.len())
        } else {
            (Origin::Data, DATA_BASE, self.data.len())
        };
        let start = address
            .checked_sub(base)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(Error::InvalidMemory)?;
        let end = start
            .checked_add(len)
            .filter(|&end| end <= size)
            .ok_or(Error::InvalidMemory)?;
        Ok((origin, start..end))
    }

    /// # Errors
    /// Rejects addresses outside the two pools and the frame slots of
    /// activations that have not returned, accesses crossing their ends, and
    /// reads of slots nothing wrote.
    pub fn read(&self, address: u64, len: usize) -> Result<&[u8], Error> {
        if address >= self.stack.lowest() {
            return self.stack.read(address, len);
        }
        if self.system.holds(address) {
            return self.system.read(address, len);
        }
        let (origin, range) = self.locate(address, len)?;
        Ok(match origin {
            Origin::Data => &self.data[range],
            Origin::Globals => &self.globals[range],
        })
    }

    /// Allocations are zeroed and aligned to eight bytes.
    fn grow(&mut self, bytes: usize) -> Result<u64, Error> {
        let start = self.globals.len().next_multiple_of(8);
        let end = start.checked_add(bytes).ok_or(Error::InvalidMemory)?;
        if self.globals_end(end)? > self.stack.lowest() {
            return Err(Error::InvalidMemory);
        }
        self.globals.resize(end, 0);
        self.globals_base
            .checked_add(u64::try_from(start).map_err(|_| Error::InvalidMemory)?)
            .ok_or(Error::InvalidMemory)
    }

    /// # Errors
    /// Rejects out-of-bounds accesses and writes to read-only Data.
    pub fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), Error> {
        if address >= self.stack.lowest() {
            return self.stack.write(address, bytes);
        }
        if self.system.holds(address) {
            return self.system.write(address, bytes);
        }
        let (origin, range) = self.locate(address, bytes.len())?;
        if origin == Origin::Data {
            return Err(Error::ReadOnlyMemory);
        }
        self.globals[range].copy_from_slice(bytes);
        Ok(())
    }

    fn globals_end(&self, len: usize) -> Result<u64, Error> {
        u64::try_from(len)
            .ok()
            .and_then(|len| self.globals_base.checked_add(len))
            .ok_or(Error::InvalidMemory)
    }

    /// The base of `bytes` of frame slots for an activation being entered.
    fn enter(&mut self, bytes: u32) -> Result<u64, Error> {
        let floor = self.globals_end(self.globals.len())?;
        self.stack.push(bytes, floor)
    }
}

// A shared continuation stack keeps interpreted calls off the Rust stack.
enum Task {
    Region {
        id: RegionId,
        at: usize,
    },
    If {
        results: Range,
    },
    Loop {
        body: RegionId,
        results: Range,
    },
    Call {
        results: Option<Range>,
        returns: Returns<Range>,
    },
}

enum ExternalOutcome {
    Halt(Vec<BigUint>),
    Return(Vec<Number>),
}

#[derive(Clone, Debug)]
struct CellValue {
    tag: u32,
    fields: Vec<Number>,
}

/// Sequence elements are in slice order, with one entry per leaf.
type BufferValue = Vec<Vec<Number>>;

#[derive(Clone, Copy)]
struct Frame {
    function: FunctionId,
    base: usize,
    /// Where the activation's frame slots begin in memory.
    slots: u64,
}

#[derive(Clone, Copy)]
struct FrameSlot {
    function: FunctionId,
    offset: u32,
}

struct Machine<'a, H> {
    program: &'a Program,
    config: Config,
    host: &'a mut H,
    memory: Memory<'a>,
    owned_heap: Option<u64>,
    slots: Vec<Option<Number>>,
    frames: Vec<Frame>,
    /// Frame slots are assigned to their defining function.
    places: Vec<Option<FrameSlot>>,
    sizes: Vec<Option<u32>>,
    layouts: Vec<Option<super::FrameLayout>>,
    regions: Vec<Option<FunctionId>>,
    cells: Vec<CellValue>,
    buffers: Vec<BufferValue>,
    tasks: Vec<Task>,
    counts: Counts,
}

/// Evaluate a function with fresh globals.
///
/// # Errors
/// Reports invalid executed IR, host failures, or resource exhaustion.
pub fn evaluate(
    program: &Program,
    function: FunctionId,
    args: &[BigUint],
    config: Config,
    host: &mut impl Host,
) -> Result<Evaluation, Error> {
    if !matches!(config.word_bits, 16 | 32 | 64) || config.max_natural_bits == 0 {
        return Err(Error::InvalidConfig);
    }
    let actual = super::Layout {
        word_bits: config.word_bits,
    };
    if let Some(expected) = program.layout()
        && expected != actual
    {
        return Err(Error::LayoutMismatch { expected, actual });
    }
    let mut machine = Machine {
        program,
        config,
        host,
        memory: memory(program, config)?,
        owned_heap: None,
        slots: Vec::new(),
        frames: Vec::new(),
        places: vec![None; program.classes.len()],
        sizes: vec![None; program.functions.len()],
        layouts: vec![None; program.functions.len()],
        regions: vec![None; program.regions.len()],
        cells: Vec::new(),
        buffers: Vec::new(),
        tasks: Vec::new(),
        counts: Counts {
            calls: vec![0; program.functions.len()],
            ..Counts::default()
        },
    };
    let args: Vec<Number> = args.iter().map(Number::from).collect();
    if let Some(outcome) = machine.call(function, &args, None)? {
        return Ok(machine.finish(outcome));
    }
    machine.run()
}

/// No data address is zero, and each is word-aligned.
pub const DATA_BASE: u64 = 8;

/// Leave padding between data and globals and align the globals to eight bytes.
///
/// # Errors
/// If the data do not fit an address.
pub fn globals_base(program: &Program) -> Result<u64, Error> {
    u64::try_from(program.data.len())
        .ok()
        .and_then(|n| n.checked_add(DATA_BASE + 1))
        .map(|n| n.next_multiple_of(8))
        .ok_or(Error::InvalidMemory)
}

/// Program memory must fit the target's address width.
fn memory(program: &Program, config: Config) -> Result<Memory<'_>, Error> {
    let globals_base = globals_base(program)?;
    let end = globals_base
        .checked_add(u64::try_from(program.globals.len()).map_err(|_| Error::InvalidMemory)?)
        .ok_or(Error::InvalidMemory)?;
    if config.word_bits < 64 && end > (1u64 << config.word_bits) {
        return Err(Error::InvalidMemory);
    }
    let top = if config.word_bits == 64 {
        1 << 63
    } else {
        1 << config.word_bits
    };
    Ok(Memory {
        data: &program.data,
        globals: program.globals.clone(),
        globals_base,
        system: SystemMemory::new(config.word_bits),
        fuel: config.fuel,
        stack: Stack::new(top),
    })
}

const fn invalid(what: &'static str) -> Error {
    Error::InvalidProgram(what)
}

/// Slots belong to one function's frame.
fn place(
    places: &mut [Option<FrameSlot>],
    function: FunctionId,
    size: &mut u32,
    ids: &[ValueId],
) -> Result<(), Error> {
    for &id in ids {
        match places.get_mut(id.index()) {
            Some(Some(slot)) if slot.function == function => {}
            Some(Some(_)) => return Err(invalid("value defined in two functions")),
            Some(slot @ None) => {
                *slot = Some(FrameSlot {
                    function,
                    offset: *size,
                });
                *size += 1;
            }
            None => return Err(invalid("value id")),
        }
    }
    Ok(())
}

impl<H: Host> Machine<'_, H> {
    fn ids(&self, range: Range) -> Result<&[ValueId], Error> {
        self.program
            .operands
            .get(range.range())
            .ok_or_else(|| invalid("operand range"))
    }

    fn class(&self, id: ValueId) -> Result<Class, Error> {
        self.program
            .classes
            .get(id)
            .copied()
            .ok_or_else(|| invalid("value id"))
    }

    fn width(&self, class: Class) -> Result<Option<u16>, Error> {
        match class {
            Class::Natural => Ok(None),
            Class::Cell(_) | Class::Buffer(_) | Class::Word | Class::Address | Class::Frame(_) => {
                Ok(Some(self.config.word_bits))
            }
            // A target may hold a number wider than its word whole.
            Class::Bounded(_) => class.width().map(Some).ok_or(Error::DoesNotFit(class)),
        }
    }

    fn fit(&self, class: Class, value: &Number) -> Result<(), Error> {
        match self.width(class)? {
            Some(bits) if value.bits() > u64::from(bits) => Err(Error::DoesNotFit(class)),
            None if value.bits() > self.config.max_natural_bits => Err(Error::SizeLimit),
            _ => Ok(()),
        }
    }

    fn convert(&self, class: Class, value: Number) -> Result<Number, Error> {
        let value = if let Some(bits) = self.width(class)? {
            value.low(bits)
        } else {
            value
        };
        self.fit(class, &value)?;
        Ok(value)
    }

    fn slot(&self, id: ValueId) -> Option<usize> {
        let frame = self.frames.last()?;
        match *self.places.get(id.index())? {
            Some(FrameSlot { function, offset }) if function == frame.function => {
                Some(frame.base + usize::try_from(offset).ok()?)
            }
            _ => None,
        }
    }

    fn value(&self, id: ValueId) -> Result<Number, Error> {
        self.slot(id)
            .and_then(|at| self.slots.get(at))
            .and_then(Option::as_ref)
            .cloned()
            .ok_or_else(|| invalid("undefined value"))
    }

    fn size(&mut self, function: FunctionId, body: RegionId) -> Result<usize, Error> {
        if let Some(size) = self.sizes[function.index()] {
            return usize::try_from(size).map_err(|_| invalid("frame size"));
        }
        let program = self.program;
        let ids = |range: Range| {
            program
                .operands
                .get(range.range())
                .ok_or_else(|| invalid("operand range"))
        };
        let mut size = 0u32;
        let mut pending = vec![body];
        while let Some(id) = pending.pop() {
            match self.regions.get_mut(id.index()) {
                Some(owner @ None) => *owner = Some(function),
                Some(Some(_)) => return Err(invalid("region entered twice")),
                None => return Err(invalid("region id")),
            }
            let region = program.regions[id];
            place(&mut self.places, function, &mut size, ids(region.params)?)?;
            for index in region.ops.range() {
                let (op, results) = self.instruction(index)?;
                place(&mut self.places, function, &mut size, ids(results)?)?;
                match op {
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
        self.sizes[function.index()] = Some(size);
        usize::try_from(size).map_err(|_| invalid("frame size"))
    }

    fn values(&self, range: Range) -> Result<Vec<Number>, Error> {
        self.ids(range)?.iter().map(|&id| self.value(id)).collect()
    }

    fn layout(&mut self, function: FunctionId, body: RegionId) -> &super::FrameLayout {
        let program = self.program;
        self.layouts[function.index()].get_or_insert_with(|| super::FrameLayout::of(program, body))
    }

    /// The address of the slot `results` names, which holds nothing until
    /// something writes it.
    fn frame(&mut self, bytes: u32, results: Range) -> Result<Number, Error> {
        let [slot] = *self.ids(results)? else {
            return Err(invalid("frame slot result arity"));
        };
        let frame = *self
            .frames
            .last()
            .ok_or_else(|| invalid("a slot outside a call"))?;
        let offset = self.layouts[frame.function.index()]
            .as_ref()
            .ok_or_else(|| invalid("a slot of a function not entered"))?
            .offset(slot);
        let address = frame.slots + u64::from(offset);
        let len = usize::try_from(bytes).map_err(|_| Error::SizeLimit)?;
        self.memory.stack.forget(address, len)?;
        Ok(Number::from(address))
    }

    fn bind(&mut self, range: Range, values: &[Number]) -> Result<(), Error> {
        let program = self.program;
        let ids = program
            .operands
            .get(range.range())
            .ok_or_else(|| invalid("operand range"))?;
        if ids.len() != values.len() {
            return Err(invalid("result arity"));
        }
        for (&id, value) in ids.iter().zip(values) {
            self.fit(self.class(id)?, value)?;
        }
        for (&id, value) in ids.iter().zip(values) {
            let at = self.slot(id).ok_or_else(|| invalid("value id"))?;
            self.slots[at] = Some(value.clone());
        }
        Ok(())
    }

    /// `id` as an instruction reads it: a value is bound and passed on
    /// whatever its class says, as a placeholder or a field loaded before
    /// the test that says it is there is, but it is read only within its
    /// class.
    fn read(&self, id: ValueId) -> Result<(), Error> {
        let class = self.class(id)?;
        let value = self.value(id)?;
        if !is_within(class, &value) {
            return Err(Error::DoesNotFit(class));
        }
        Ok(())
    }

    /// A store passes its value on to memory without reading it.
    fn read_operands(&self, op: Op) -> Result<(), Error> {
        let passed = match op {
            Op::Store { value, .. } => Some(value),
            _ => None,
        };
        for operand in self.program.operands(&op) {
            if Some(operand) != passed {
                self.read(operand)?;
            }
        }
        Ok(())
    }

    fn signature(&self, range: Range, values: &[Number]) -> Result<(), Error> {
        let classes = self
            .program
            .signature
            .get(range.range())
            .ok_or_else(|| invalid("signature range"))?;
        if classes.len() != values.len() {
            return Err(invalid("signature arity"));
        }
        for (&class, value) in classes.iter().zip(values) {
            self.fit(class, value)?;
        }
        Ok(())
    }

    fn region(&mut self, id: RegionId, args: &[Number]) -> Result<(), Error> {
        let region = self
            .program
            .regions
            .get(id)
            .ok_or_else(|| invalid("region id"))?;
        self.bind(region.params, args)?;
        self.tasks.push(Task::Region { id, at: 0 });
        Ok(())
    }

    fn call(
        &mut self,
        id: FunctionId,
        args: &[Number],
        results: Option<Range>,
    ) -> Result<Option<Outcome>, Error> {
        let function = self
            .program
            .functions
            .get(id)
            .ok_or_else(|| invalid("function id"))?;
        self.signature(function.params, args)?;
        self.counts.calls[id.index()] += 1;
        match function.definition {
            Definition::Declared(_) => Err(invalid("function has not been defined")),
            Definition::Body(body) => {
                let base = self.slots.len();
                let size = self.size(id, body)?;
                self.slots.resize(base + size, None);
                let bytes = self.layout(id, body).bytes();
                let slots = self.memory.enter(bytes)?;
                self.frames.push(Frame {
                    function: id,
                    base,
                    slots,
                });
                self.tasks.push(Task::Call {
                    results,
                    returns: function.returns,
                });
                self.region(body, args)?;
                Ok(None)
            }
            Definition::External => {
                if results.is_none() {
                    self.config.fuel = self
                        .config
                        .fuel
                        .checked_sub(1)
                        .ok_or(Error::FuelExhausted)?;
                }
                let outcome = self.external(function.name, function.returns, args)?;
                self.apply_external_outcome(outcome, results)
            }
        }
    }

    /// A host halt bypasses normal result binding.
    fn apply_external_outcome(
        &mut self,
        outcome: ExternalOutcome,
        results: Option<Range>,
    ) -> Result<Option<Outcome>, Error> {
        match (outcome, results) {
            (ExternalOutcome::Halt(values), _) => Ok(Some(Outcome::Halted(values))),
            (ExternalOutcome::Return(values), Some(results)) => {
                self.bind(results, &values)?;
                Ok(None)
            }
            (ExternalOutcome::Return(values), None) => Ok(Some(Outcome::Returned(
                values.iter().map(Number::to_big).collect(),
            ))),
        }
    }

    fn finish(self, outcome: Outcome) -> Evaluation {
        Evaluation {
            outcome,
            globals: self.memory.globals,
            mappings: self.memory.system.into_mappings(),
            fuel_remaining: self.config.fuel,
            counts: self.counts,
        }
    }

    fn run(mut self) -> Result<Evaluation, Error> {
        loop {
            let Some(Task::Region { id, at }) = self.tasks.pop() else {
                return Err(invalid("missing region continuation"));
            };
            self.config.fuel = self
                .config
                .fuel
                .checked_sub(1)
                .ok_or(Error::FuelExhausted)?;
            let region = *self
                .program
                .regions
                .get(id)
                .ok_or_else(|| invalid("region id"))?;
            if at == region.ops.len() {
                let terminator = region
                    .terminator
                    .ok_or_else(|| invalid("missing region terminator"))?;
                if let Some(outcome) = self.leave(terminator)? {
                    return Ok(self.finish(outcome));
                }
                continue;
            }
            let index = region
                .ops
                .range()
                .start
                .checked_add(at)
                .ok_or_else(|| invalid("instruction range"))?;
            let (op, results) = self.instruction(index)?;
            self.tasks.push(Task::Region { id, at: at + 1 });
            if let Some(outcome) = self.step(op, results)? {
                return Ok(self.finish(outcome));
            }
        }
    }

    fn instruction(&self, index: usize) -> Result<(Op, Range), Error> {
        let op = self
            .program
            .ops
            .get(index)
            .ok_or_else(|| invalid("instruction range"))?;
        let results = self
            .program
            .results
            .get(index)
            .ok_or_else(|| invalid("results range"))?;
        Ok((*op, *results))
    }

    fn leave(&mut self, terminator: Terminator) -> Result<Option<Outcome>, Error> {
        let values = self.values(terminator.values)?;
        if let Exit::TailCall(function) = terminator.exit {
            return self.tail_call(function, &values);
        }
        let returned = self.apply_exit(terminator.exit, values)?;
        Ok(returned.map(|values| Outcome::Returned(values.iter().map(Number::to_big).collect())))
    }

    /// Leaves the caller's frame before entering `function`, so a chain of
    /// tail calls holds one frame.
    fn tail_call(
        &mut self,
        function: FunctionId,
        args: &[Number],
    ) -> Result<Option<Outcome>, Error> {
        while let Some(task) = self.tasks.pop() {
            if let Task::Call { results, .. } = task {
                if let Some(frame) = self.frames.pop() {
                    self.slots.truncate(frame.base);
                }
                return self.call(function, args, results);
            }
        }
        Err(invalid("tail call has no enclosing call"))
    }

    fn apply_exit(
        &mut self,
        exit: Exit,
        values: Vec<Number>,
    ) -> Result<Option<Vec<Number>>, Error> {
        while let Some(task) = self.tasks.pop() {
            match (task, exit) {
                (Task::If { results }, Exit::Yield) | (Task::Loop { results, .. }, Exit::Break) => {
                    self.bind(results, &values)?;
                    return Ok(None);
                }
                (Task::Loop { body, results }, Exit::Continue) => {
                    self.tasks.push(Task::Loop { body, results });
                    self.region(body, &values)?;
                    return Ok(None);
                }
                (Task::Region { .. }, _)
                | (Task::If { .. }, Exit::Return | Exit::Break | Exit::Continue)
                | (Task::Loop { .. }, Exit::Return) => {}
                (Task::Call { results, returns }, Exit::Return) => {
                    let Returns::Values(returns) = returns else {
                        return Err(invalid("non-returning function returned"));
                    };
                    self.signature(returns, &values)?;
                    if let Some(frame) = self.frames.pop() {
                        self.slots.truncate(frame.base);
                        self.memory.stack.pop();
                    }
                    if let Some(results) = results {
                        self.bind(results, &values)?;
                        return Ok(None);
                    }
                    return Ok(Some(values));
                }
                _ => return Err(invalid("exit crosses the wrong construct")),
            }
        }
        Err(invalid("exit has no enclosing construct"))
    }

    fn address(&self, id: ValueId, offset: Offset) -> Result<u64, Error> {
        let value = self.value(id)?;
        self.fit(Class::Address, &value)?;
        let base = value.small().ok_or(Error::InvalidMemory)?;
        let offset = match offset {
            Offset::Bytes(n) => i64::from(n),
            Offset::Words(n) => i64::from(n) * i64::from(self.config.word_bits / 8),
        };
        let address = base
            .checked_add_signed(offset)
            .ok_or(Error::InvalidMemory)?;
        if self.config.word_bits < 64 && address >= (1u64 << self.config.word_bits) {
            return Err(Error::InvalidMemory);
        }
        Ok(address)
    }

    fn result_class(&self, results: Range) -> Result<Class, Error> {
        let [id] = self.ids(results)? else {
            return Err(invalid("scalar result arity"));
        };
        self.class(*id)
    }
    /// A monus can have wider operands than its result, and a shift's
    /// count need not have the value's class.
    fn operands_fit(
        &self,
        op: Binary,
        class: Class,
        left: &Number,
        right: &Number,
    ) -> Result<(), Error> {
        match op {
            Binary::Monus => Ok(()),
            Binary::ShiftUp | Binary::ShiftDown => self.fit(class, left),
            _ => {
                self.fit(class, left)?;
                self.fit(class, right)
            }
        }
    }

    fn binary(
        &self,
        op: Binary,
        class: Class,
        left: Number,
        right: &Number,
    ) -> Result<Number, Error> {
        self.operands_fit(op, class, &left, right)?;
        let value = match op {
            Binary::Add => left.add(right),
            Binary::Mul => self.multiply(class, &left, right)?,
            Binary::MulHigh => left.mul(right).shr(self.config.word_bits),
            Binary::Div => {
                if right.is_zero() {
                    Number::ZERO
                } else {
                    left.div(right)
                }
            }
            Binary::Mod => {
                if right.is_zero() {
                    left
                } else {
                    left.rem(right)
                }
            }
            Binary::And => left.bits_with(right, |a, b| a & b, |a, b| a & b),
            Binary::Or => left.bits_with(right, |a, b| a | b, |a, b| a | b),
            Binary::Xor => left.bits_with(right, |a, b| a ^ b, |a, b| a ^ b),
            Binary::ShiftUp | Binary::ShiftDown => moved(op, class, &left, right)?,
            Binary::Sub | Binary::Monus if left >= *right => left.sub(right),
            Binary::Sub if class == Class::Natural => Number::ZERO,
            Binary::Monus => Number::ZERO,
            // For word operands, the difference wraps at the target width.
            Binary::Sub if class == Class::Word || class.wraps() => {
                wrapping_sub(class, &left, right)?
            }
            Binary::Sub => return Err(Error::DoesNotFit(class)),
        };
        if class == Class::Word || (class.wraps() && drops_high_bits(op, class, right)) {
            self.convert(class, value)
        } else {
            self.fit(class, &value)?;
            Ok(value)
        }
    }

    /// A left shift can exceed the result class.
    fn shifted(
        &self,
        direction: Direction,
        class: Class,
        value: &Number,
        by: u16,
    ) -> Result<Number, Error> {
        self.fit(class, value)?;
        let shifted = match direction {
            Direction::Up => value.shl(by),
            Direction::Down => value.shr(by),
        };
        if class == Class::Word || class.wraps() {
            self.convert(class, shifted)
        } else {
            self.fit(class, &shifted)?;
            Ok(shifted)
        }
    }

    fn multiply(&self, class: Class, left: &Number, right: &Number) -> Result<Number, Error> {
        // The product bit-length lower bound avoids computing obvious
        // overflows.
        if left.is_zero() || right.is_zero() {
            return Ok(Number::ZERO);
        }
        if class == Class::Natural
            && left
                .bits()
                .checked_add(right.bits())
                .and_then(|bits| bits.checked_sub(1))
                .is_none_or(|bits| bits > self.config.max_natural_bits)
        {
            return Err(Error::SizeLimit);
        }
        Ok(left.mul(right))
    }

    fn known(&mut self, id: super::KnownId) -> Number {
        let known = self.program.known(id).clone();
        let leaves: Vec<Number> = known
            .leaves
            .iter()
            .map(|leaf| match leaf {
                super::KnownLeaf::Number(n) => Number::from(n),
                super::KnownLeaf::Natural(magnitude) => {
                    Number::from(&BigUint::from_bytes_le(&magnitude))
                }
                super::KnownLeaf::Object(object) => self.known(object),
            })
            .collect();
        if let Some(tag) = known.tag {
            self.cells.push(CellValue {
                tag,
                fields: leaves,
            });
            return Number::from(self.cells.len());
        }
        let per = self.program.shaped(known.shape).len();
        let elements = if per == 0 {
            vec![Vec::new(); usize::try_from(known.count).expect("a count fits")]
        } else {
            leaves.chunks(per).map(<[Number]>::to_vec).collect()
        };
        self.buffers.push(elements);
        Number::from(self.buffers.len())
    }

    fn constant(&self, class: Class, value: u64) -> Result<Number, Error> {
        let value = Number::from(value);
        self.fit(class, &value)?;
        Ok(value)
    }

    // A host halt propagates outside the interpreted call.
    fn step(&mut self, op: Op, results: Range) -> Result<Option<Outcome>, Error> {
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.read(condition)?;
                let region = if self.value(condition)? == Number::ZERO {
                    else_region
                } else {
                    then_region
                };
                self.tasks.push(Task::If { results });
                self.region(region, &[])?;
            }
            Op::Loop { initial, body } => {
                let args = self.values(initial)?;
                self.tasks.push(Task::Loop { body, results });
                self.region(body, &args)?;
            }
            Op::Call { function, args, .. } => {
                // The host reads what it is passed.
                let external = self
                    .program
                    .functions
                    .get(function)
                    .is_some_and(|called| matches!(called.definition, Definition::External));
                if external {
                    for &arg in self.ids(args)? {
                        self.read(arg)?;
                    }
                }
                let args = self.values(args)?;
                return self.call(function, &args, Some(results));
            }
            _ => {
                self.read_operands(op)?;
                self.scalar(op, results)?;
            }
        }
        Ok(None)
    }

    fn compared(&self, relation: Relation, left: ValueId, right: ValueId) -> Result<Number, Error> {
        let (left, right) = (self.value(left)?, self.value(right)?);
        Ok(Number::from(u8::from(match relation {
            Relation::Equal => left == right,
            Relation::Less => left < right,
            Relation::FloatNotAbove(format) => {
                let number = |v: Number| -> Result<f64, Error> {
                    let bits = v.small().ok_or_else(|| invalid("a float's operand"))?;
                    Ok(match format {
                        barb::float::Format::Binary64 => f64::from_bits(bits),
                        barb::float::Format::Binary32 => f64::from(f32::from_bits(
                            u32::try_from(bits).map_err(|_| invalid("a binary32 operand"))?,
                        )),
                    })
                };
                number(left)?.partial_cmp(&number(right)?) != Some(std::cmp::Ordering::Greater)
            }
        })))
    }

    fn concat_bytes(
        &mut self,
        operands: Range,
        format: super::ConcatFormat,
    ) -> Result<Number, Error> {
        let mut elements = Vec::new();
        let values = self.ids(operands)?;
        for (at, (part, source)) in values
            .as_chunks::<3>()
            .0
            .iter()
            .zip(self.program.values(operands).as_chunks::<3>().0)
            .enumerate()
        {
            self.concat_piece(
                part,
                self.program.class(source[0]).is_number(),
                format,
                at,
                &mut elements,
            )?;
        }
        self.buffers.push(elements);
        Ok(Number::from(self.buffers.len()))
    }

    fn concat_piece(
        &self,
        part: &[ValueId],
        is_word: bool,
        format: super::ConcatFormat,
        at: usize,
        elements: &mut Vec<Vec<Number>>,
    ) -> Result<(), Error> {
        use super::sequence::{DECIMAL_FLAGS, DECIMAL_TAG, NEGATIVE_TAG};
        let dynamic = format.dynamic() & (1 << at) != 0;
        let raw = if dynamic {
            self.value(part[2])?
                .small()
                .ok_or_else(|| invalid("decimal length"))?
        } else {
            0
        };
        let negative = format.has_sign() && raw & NEGATIVE_TAG != 0;
        if negative {
            elements.push(vec![Number::from(u64::from(b'-'))]);
        }
        let magnitude = if is_word {
            Some(part[0])
        } else if raw & DECIMAL_TAG != 0 {
            Some(part[1])
        } else {
            None
        };
        if let Some(magnitude) = magnitude {
            let number = self
                .value(magnitude)?
                .small()
                .ok_or_else(|| invalid("decimal word"))?;
            let text = number.to_string();
            elements.extend(text.bytes().map(|byte| vec![Number::from(u64::from(byte))]));
        } else if dynamic {
            let count = (raw & !DECIMAL_FLAGS)
                .checked_sub(u64::from(negative))
                .and_then(|count| usize::try_from(count).ok())
                .ok_or_else(|| invalid("decimal length"))?;
            elements.extend_from_slice(self.elements_count(part[0], part[1], count)?);
        } else {
            elements.extend_from_slice(self.elements(Sequence::read(part))?);
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per instruction; the length is the patterns"
    )]
    /// Run an instruction that neither branches nor calls, binding what it
    /// returns to `results`.
    #[expect(
        clippy::cognitive_complexity,
        reason = "predates the complexity limit and is still to split"
    )]
    fn scalar(&mut self, op: Op, results: Range) -> Result<(), Error> {
        let value = match op {
            Op::Constant { value } => self.constant(self.result_class(results)?, value)?,
            Op::NaturalConstant(id) => self.natural(id)?,
            Op::AddressOf(id) => Number::from(self.datum_address(id)?),
            Op::Frame { bytes, .. } => self.frame(bytes, results)?,
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                let chosen = if self.value(condition)? == Number::ZERO {
                    otherwise
                } else {
                    then
                };
                self.value(chosen)?
            }
            Op::Cell { tag, fields, .. } => {
                let fields = self.values(fields)?;
                self.cells.push(CellValue { tag, fields });
                Number::from(self.cells.len())
            }
            Op::CellTag { cell } => Number::from(self.cell(cell)?.tag),
            Op::BufferEmpty { .. } | Op::BufferRoom { .. } => {
                self.buffers.push(Vec::new());
                Number::from(self.buffers.len())
            }
            Op::Known(id) => self.known(id),
            Op::BufferAt { .. } => return Err(invalid("a buffer's address before layout")),
            Op::BufferRepeat { operands, .. } => {
                let o = self.ids(operands)?.to_vec();
                let count = self
                    .value(o[0])?
                    .index()
                    .ok_or_else(|| invalid("repeat count"))?;
                let element = o[1..]
                    .iter()
                    .map(|&id| self.value(id))
                    .collect::<Result<Vec<_>, _>>()?;
                self.buffers.push(vec![element; count]);
                Number::from(self.buffers.len())
            }
            Op::BufferDifference { operands, .. } => {
                let o = self.ids(operands)?.to_vec();
                let left = self.elements(Sequence::read(&o))?;
                let right = self.elements(Sequence::read(&o[3..]))?;
                let same = left.iter().zip(right).take_while(|(l, r)| l == r).count();
                Number::from(same)
            }
            Op::MayNotEnd | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => {
                return self.bind(results, &[]);
            }
            Op::BufferPush { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let (sequence, fields) = operands.split_at(3);
                let first = fields
                    .iter()
                    .map(|&id| self.value(id))
                    .collect::<Result<Vec<_>, _>>()?;
                let rest = self.elements(Sequence::read(sequence))?;
                let mut elements = Vec::with_capacity(rest.len() + 1);
                elements.push(first);
                elements.extend_from_slice(rest);
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferAppend { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let (sequence, fields) = operands.split_at(3);
                let last = fields
                    .iter()
                    .map(|&id| self.value(id))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut elements = self.elements(Sequence::read(sequence))?.to_vec();
                elements.push(last);
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferReplace { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let (sequence, fields) = operands.split_at(4);
                let written = fields
                    .iter()
                    .map(|&id| self.value(id))
                    .collect::<Result<Vec<_>, _>>()?;
                let index = self.value(sequence[3])?;
                let mut elements = self.elements(Sequence::read(sequence))?.to_vec();
                let slot = index
                    .index()
                    .and_then(|index| elements.get_mut(index))
                    .ok_or_else(|| invalid("a replacement past its sequence"))?;
                *slot = written;
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferMove { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let mut elements = self.elements(Sequence::read(&operands))?.to_vec();
                let counts = [3, 4, 5].map(|at| {
                    self.value(operands[at])
                        .ok()
                        .and_then(|number| number.index())
                });
                let [Some(from), Some(count), Some(to)] = counts else {
                    return Err(invalid("a move by more than a sequence holds"));
                };
                if to > from || from + count > elements.len() {
                    return Err(invalid("a move past its sequence, or away from its front"));
                }
                for at in 0..count {
                    let moved = elements[from + at].clone();
                    elements[to + at] = moved;
                }
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferReserve { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let elements = self.elements(Sequence::read(&operands))?.to_vec();
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferPrepend { operands, .. } | Op::BufferExtend { operands, .. } => {
                let operands = self.ids(operands)?.to_vec();
                let [first, then] = [0, 3].map(|at| Sequence::read(&operands[at..]));
                let (first, then) = if matches!(op, Op::BufferPrepend { .. }) {
                    (then, first)
                } else {
                    (first, then)
                };
                let mut elements = self.elements(first)?.to_vec();
                if matches!(op, Op::BufferPrepend { .. }) {
                    elements.reverse();
                }
                elements.extend_from_slice(self.elements(then)?);
                self.buffers.push(elements);
                let sequence = [Number::from(self.buffers.len()), Number::ZERO];
                return self.bind(results, &sequence);
            }
            Op::BufferConcat {
                operands, format, ..
            } => self.concat_bytes(operands, format)?,
            Op::BufferField {
                buffer,
                start,
                index,
                ..
            } => self
                .element(buffer, start)?
                .get(usize::try_from(index).map_err(|_| invalid("buffer field"))?)
                .cloned()
                .ok_or_else(|| invalid("buffer field"))?,
            Op::CellField { cell, index, .. } => self
                .cell(cell)?
                .fields
                .get(usize::try_from(index).map_err(|_| invalid("cell field index"))?)
                .cloned()
                .ok_or_else(|| invalid("cell field index"))?,
            Op::Binary { op, left, right } => self.binary(
                op,
                self.result_class(results)?,
                self.value(left)?,
                &self.value(right)?,
            )?,
            Op::Shift {
                direction,
                value,
                by,
            } => self.shifted(
                direction,
                self.result_class(results)?,
                &self.value(value)?,
                by,
            )?,
            Op::Compare {
                relation,
                left,
                right,
            } => self.compared(relation, left, right)?,
            Op::Convert { value } => {
                self.convert(self.result_class(results)?, self.value(value)?)?
            }
            Op::Float { float, operands } => {
                let patterns = self
                    .values(operands)?
                    .iter()
                    .map(|pattern| pattern.small().ok_or_else(|| invalid("a float's operand")))
                    .collect::<Result<Vec<_>, _>>()?;
                Number::from(float.calculate(&patterns))
            }
            Op::Truncate { format, value } => {
                let pattern = self
                    .value(value)?
                    .small()
                    .ok_or_else(|| invalid("a truncated pattern"))?;
                let whole = format
                    .truncated(pattern)
                    .filter(|&whole| pattern < format.sign() && whole < 1 << 63)
                    .ok_or_else(|| invalid("a pattern whose integer part fits a signed word"))?;
                Number::from(whole)
            }
            Op::Count { count, value } => {
                let value = self
                    .value(value)?
                    .small()
                    .ok_or_else(|| invalid("a counted word"))?;
                Number::from(count.calculate(value))
            }
            Op::Load {
                width,
                address,
                offset,
            } => self.load(width, address, offset)?,
            Op::Block { block, operands } => {
                let &[first, second, third] = self.ids(operands)? else {
                    return Err(invalid("a block operation's operands"));
                };
                return match self.block(block, [first, second, third])? {
                    Some(index) => self.bind(results, &[index]),
                    None => self.bind(results, &[]),
                };
            }
            Op::Store {
                width,
                address,
                offset,
                value,
            } => {
                self.store(width, address, offset, value)?;
                return self.bind(results, &[]);
            }
            _ => return Err(invalid("expected scalar instruction")),
        };
        self.bind(results, std::slice::from_ref(&value))
    }

    fn elements(&self, Sequence { buffer, start, len }: Sequence) -> Result<&[Vec<Number>], Error> {
        let len = self
            .value(len)?
            .index()
            .ok_or_else(|| invalid("buffer length"))?;
        self.elements_count(buffer, start, len)
    }

    fn elements_count(
        &self,
        buffer: ValueId,
        start: ValueId,
        len: usize,
    ) -> Result<&[Vec<Number>], Error> {
        let elements = self.buffer(buffer)?;
        let start = self
            .value(start)?
            .index()
            .ok_or_else(|| invalid("buffer start"))?;
        start
            .checked_add(len)
            .and_then(|end| elements.get(start..end))
            .ok_or_else(|| invalid("buffer length"))
    }

    fn element(&self, buffer: ValueId, start: ValueId) -> Result<&[Number], Error> {
        let elements = self.buffer(buffer)?;
        let start = self
            .value(start)?
            .index()
            .ok_or_else(|| invalid("buffer start"))?;
        elements
            .get(start)
            .map(Vec::as_slice)
            .ok_or_else(|| invalid("buffer start"))
    }

    fn buffer(&self, buffer: ValueId) -> Result<&[Vec<Number>], Error> {
        let handle = self
            .value(buffer)?
            .index()
            .ok_or_else(|| invalid("buffer handle"))?;
        handle
            .checked_sub(1)
            .and_then(|at| self.buffers.get(at))
            .map(Vec::as_slice)
            .ok_or_else(|| invalid("buffer handle"))
    }

    fn cell(&self, id: ValueId) -> Result<&CellValue, Error> {
        let handle = self
            .value(id)?
            .index()
            .ok_or_else(|| invalid("cell handle"))?;
        let index = handle
            .checked_sub(1)
            .ok_or_else(|| invalid("cell handle"))?;
        self.cells.get(index).ok_or_else(|| invalid("cell handle"))
    }

    fn natural(&self, id: super::DataId) -> Result<Number, Error> {
        let span = self
            .program
            .spans
            .get(id)
            .ok_or_else(|| invalid("data id"))?;
        if span.origin != Origin::Data {
            return Err(invalid("natural constant outside Data"));
        }
        let address = self.datum_address(id)?;
        let len = usize::try_from(span.len).map_err(|_| Error::InvalidMemory)?;
        let value = Number::from_bytes_le(self.memory.read(address, len)?);
        self.fit(Class::Natural, &value)?;
        Ok(value)
    }

    fn datum_address(&self, id: super::DataId) -> Result<u64, Error> {
        let span = self
            .program
            .spans
            .get(id)
            .ok_or_else(|| invalid("data id"))?;
        let base = match span.origin {
            Origin::Data => DATA_BASE,
            Origin::Globals => self.memory.globals_base,
        };
        let address = base
            .checked_add(u64::from(span.start))
            .ok_or(Error::InvalidMemory)?;
        let len = usize::try_from(span.len).map_err(|_| Error::InvalidMemory)?;
        let (origin, _) = self.memory.locate(address, len)?;
        if origin != span.origin {
            return Err(Error::InvalidMemory);
        }
        Ok(address)
    }

    fn load(&self, width: Width, address: ValueId, offset: Offset) -> Result<Number, Error> {
        let bytes = self
            .memory
            .read(self.address(address, offset)?, self.bytes(width))?;
        Ok(Number::from_bytes_le(bytes))
    }

    fn bytes(&self, width: Width) -> usize {
        usize::from(width.bytes(self.config.word_bits))
    }

    fn store(
        &mut self,
        width: Width,
        address: ValueId,
        offset: Offset,
        value: ValueId,
    ) -> Result<(), Error> {
        let address = self.address(address, offset)?;
        let value = self.value(value)?;
        let class = if width == Width::Bits64 {
            Class::fixed(64)
        } else {
            Class::Word
        };
        self.fit(class, &value)?;
        let mut bytes = value.to_bytes_le();
        bytes.resize(self.bytes(width), 0);
        self.counts.stores += 1;
        self.counts.stored_bytes += u64::try_from(bytes.len()).expect("a width in bytes");
        self.memory.write(address, &bytes)
    }

    fn external(
        &mut self,
        symbol: super::model::Symbol,
        returns: Returns<Range>,
        args: &[Number],
    ) -> Result<ExternalOutcome, Error> {
        let symbol = self
            .program
            .symbols
            .get(symbol)
            .ok_or_else(|| invalid("symbol id"))?;
        let name = self
            .program
            .names
            .get(symbol.range())
            .and_then(|n| std::str::from_utf8(n).ok())
            .ok_or_else(|| invalid("platform name"))?;
        let result = match Own::named(name) {
            Some(Own::Grow) => {
                let [bytes] = args else {
                    return Err(invalid("grow takes one size"));
                };
                let bytes = bytes.index().ok_or(Error::InvalidMemory)?;
                vec![Number::from(self.memory.grow(bytes)?)]
            }
            Some(Own::Memory(routine)) => self.memory.perform(routine, args)?,
            Some(Own::HeapStart) => vec![Number::from(self.owned_heap()?)],
            Some(Own::HeapBytes) => vec![Number::from(OWNED_HEAP_BYTES)],
            Some(Own::Digits(run)) => vec![Number::from(self.digit_run(run, args)?)],
            Some(Own::WideProduct) => self.wide_product(args),
            None => {
                let args: Vec<BigUint> = args.iter().map(Number::to_big).collect();
                self.memory.fuel = self.config.fuel;
                match self.host.call(name, &args, &mut self.memory)? {
                    HostResult::Halt(values) => return Ok(ExternalOutcome::Halt(values)),
                    HostResult::Return(values) => values.iter().map(Number::from).collect(),
                }
            }
        };
        let Returns::Values(classes) = returns else {
            return Err(invalid("non-returning host returned"));
        };
        self.signature(classes, &result)?;
        Ok(ExternalOutcome::Return(result))
    }
}

/// This fits beside a small program in a 16-bit address space.
const OWNED_HEAP_BYTES: u64 = 16 * 1024;

/// A routine the interpreter performs itself, as a target performs its own:
/// it owns memory beyond the globals and computes runs of digits. The host
/// performs every other routine.
#[derive(Clone, Copy)]
enum Own {
    Grow,
    Memory(MemoryRoutine),
    HeapStart,
    HeapBytes,
    Digits(Run),
    WideProduct,
}

/// The interpreter's table of the routines it performs itself, beside those
/// [`MemoryRoutine`] and [`Run`] name.
const OWN: [(&str, Own); 4] = [
    ("grow", Own::Grow),
    ("heap_start", Own::HeapStart),
    ("heap_bytes", Own::HeapBytes),
    (WIDE_PRODUCT, Own::WideProduct),
];

impl Own {
    fn named(name: &str) -> Option<Self> {
        OWN.iter()
            .find(|&&(routine, _)| routine == name)
            .map(|&(_, own)| own)
            .or_else(|| MemoryRoutine::named(name).map(Self::Memory))
            .or_else(|| {
                Run::ALL
                    .into_iter()
                    .find(|run| run.name() == name)
                    .map(Self::Digits)
            })
    }
}

impl<H: Host> Machine<'_, H> {
    fn owned_heap(&mut self) -> Result<u64, Error> {
        if let Some(start) = self.owned_heap {
            return Ok(start);
        }
        let bytes = usize::try_from(OWNED_HEAP_BYTES).map_err(|_| Error::InvalidMemory)?;
        let start = self.memory.grow(bytes)?;
        self.owned_heap = Some(start);
        Ok(start)
    }

    /// The words of the low half of the product of two numbers in words.
    fn wide_product(&self, args: &[Number]) -> Vec<Number> {
        let bits = self.config.word_bits;
        let joined = |words: &[Number]| {
            let joined = words.iter().rev();
            joined.fold(BigUint::ZERO, |high, low| (high << bits) + low.to_big())
        };
        let (x, y) = args.split_at(args.len() / 2);
        let product = joined(x) * joined(y);
        let word = (BigUint::from(1u8) << bits) - 1u8;
        (0..x.len())
            .map(|at| Number::from(&((&product >> (at * usize::from(bits))) & &word)))
            .collect()
    }

    /// Overlapping runs observe each digit write before reading the next digit.
    fn digit_run(&mut self, run: Run, args: &[Number]) -> Result<u64, Error> {
        let [out, a, third, fourth] = args else {
            return Err(invalid("a digit run takes four values"));
        };
        let small = |n: &Number| n.small().ok_or(Error::InvalidMemory);
        let (out, a) = (small(out)?, small(a)?);
        let (n, other) = if run.pairs() {
            (small(fourth)?, small(third)?)
        } else {
            (small(third)?, small(fourth)?)
        };
        let bits = self.config.word_bits;
        let word = u64::from(bits / 8);
        let mut carry = 0u128;
        for i in 0..n {
            let offset = i * word;
            let x = self.digit(a + offset)?;
            let at = out + offset;
            let y = match run {
                Run::Add | Run::Sub => self.digit(other + offset)?,
                Run::MulAdd | Run::MulSub => self.digit(at)?,
                Run::Mul => 0,
            };
            let step = digit_step(
                run,
                bits,
                DigitOperands {
                    input: x,
                    other: y,
                    multiplier: u128::from(other),
                },
                carry,
            );
            let bytes = step.digit.to_le_bytes();
            self.memory.write(at, &bytes[..usize::from(bits / 8)])?;
            carry = step.carry;
        }
        u64::try_from(carry).map_err(|_| invalid("a carry wider than a word"))
    }

    fn digit(&self, address: u64) -> Result<u128, Error> {
        let bytes = self
            .memory
            .read(address, usize::from(self.config.word_bits / 8))?;
        Ok(bytes
            .iter()
            .rev()
            .fold(0, |sum, &byte| (sum << 8) | u128::from(byte)))
    }
}

struct Sequence {
    buffer: ValueId,
    start: ValueId,
    len: ValueId,
}

impl Sequence {
    const fn read(values: &[ValueId]) -> Self {
        Self {
            buffer: values[0],
            start: values[1],
            len: values[2],
        }
    }
}

#[derive(Clone, Copy)]
struct DigitOperands {
    input: u128,
    other: u128,
    multiplier: u128,
}

struct DigitStep {
    digit: u128,
    carry: u128,
}

impl DigitStep {
    const fn from_total(total: u128, base: u128) -> Self {
        Self {
            digit: total % base,
            carry: total / base,
        }
    }
}

fn digit_step(run: Run, bits: u16, operands: DigitOperands, carry: u128) -> DigitStep {
    let DigitOperands {
        input,
        other,
        multiplier,
    } = operands;
    let base = 1u128 << bits;
    match run {
        Run::Add => DigitStep::from_total(input + other + carry, base),
        Run::Sub => {
            let subtrahend = other + carry;
            DigitStep {
                digit: (input + base - subtrahend) % base,
                carry: u128::from(input < subtrahend),
            }
        }
        Run::Mul => DigitStep::from_total(input * multiplier + carry, base),
        Run::MulAdd => DigitStep::from_total(input * multiplier + other + carry, base),
        Run::MulSub => {
            let product = input * multiplier + carry;
            let low = product % base;
            DigitStep {
                digit: (other + base - low) % base,
                carry: product / base + u128::from(other < low),
            }
        }
    }
}

/// Whether `value` is one `class` says it can be. A class of 64 bits may
/// wrap past its least and greatest.
fn is_within(class: Class, value: &Number) -> bool {
    let Class::Bounded(bounds) = class else {
        return true;
    };
    if class.wraps() {
        return true;
    }
    value
        .small()
        .is_some_and(|value| value >= bounds.low && bounds.high.is_none_or(|high| value <= high))
}

/// Whether `op` by `right` at a wrapping `class` drops the bits past its
/// width. A shift up by the width or more must fit instead, as only zero
/// does: an instruction moves by the distance modulo the width.
fn drops_high_bits(op: Binary, class: Class, right: &Number) -> bool {
    op != Binary::ShiftUp
        || class
            .width()
            .is_some_and(|bits| *right < Number::from(u64::from(bits)))
}

fn wrapping_sub(class: Class, left: &Number, right: &Number) -> Result<Number, Error> {
    match (left.small(), right.small()) {
        (Some(left), Some(right)) => Ok(Number::from(left.wrapping_sub(right))),
        _ => Err(Error::DoesNotFit(class)),
    }
}

/// `left` with its bits moved `right` places, up or down as `op` says: a
/// distance a word does not hold moves every bit out.
fn moved(op: Binary, class: Class, left: &Number, right: &Number) -> Result<Number, Error> {
    let by = right.small().and_then(|by| u16::try_from(by).ok());
    Ok(match (op, by) {
        (Binary::ShiftUp, Some(by)) => left.shl(by),
        (_, Some(by)) => left.shr(by),
        (Binary::ShiftUp, None) if left.is_zero() => Number::ZERO,
        (Binary::ShiftUp, None) => return Err(Error::DoesNotFit(class)),
        (_, None) => Number::ZERO,
    })
}
