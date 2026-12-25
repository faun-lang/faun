//! Lowers machine IR to a WebAssembly module for WASI, with [`lower`].
//!
//! Wasm has `if` and `loop`, so the structure of the machine IR carries over
//! directly. A word is an `i32`. A wider number is usually an `i64`, and
//! [`local_types`] has the exceptions.
//!
//! - To move several values between locals at once, the code pushes all of them
//!   before it sets any. No value is overwritten before it's read.
//! - Returning from `_start` exits with status zero. A program that only ever
//!   exits with zero therefore doesn't need `proc_exit`. That matters because
//!   imports can take up most of a small module.

use super::system;
use super::{Body, CALL, Code, DROP, END, F64, I32, I32_CONST, I64, Segment};
use crate::WORD_BITS;
use barb::float::{Float, Format, Operation};
use faun_machine::ir::block::{Block, BlockKind};
use faun_machine::ir::word_rotates::{self as rotates, Rotate};
use faun_machine::ir::{
    Binary, Class, DataId, Direction, Exit, FrameLayout, FunctionId, Offset, Op, Origin, Program,
    Range, RegionId, Relation, Returns, Terminator, ValueFacts, ValueId, Width,
};
use faun_machine::platform::WideFloat;
use faun_machine::targets::bytes::{Bytes, len32};
use faun_machine::targets::find_routine;

/// The first directory that the runner passes to the program. The program uses
/// it as its working directory.
const PREOPENED: i32 = 3;
const SYMLINK_FOLLOW: i32 = 1;

/// The cell where `fd_write` and `fd_read` write their byte count.
///
/// It's at the start of linear memory. After it come [`COUNT`], the WASI
/// vectors, scratch memory for some routines, and then the program's data.
const NWRITTEN: i32 = 0;
/// The cell where `args_sizes_get` and `environ_sizes_get` write the number of
/// strings. The size of the strings goes in [`NWRITTEN`]. No call overwrites
/// either cell while its value is still needed.
const COUNT: i32 = 4;
const IOVECS: u32 = 8;

/// Strings the runner passes a program, which WASI counts and then writes to
/// the program's memory.
#[derive(Clone, Copy)]
pub(crate) enum Strings {
    Arguments,
    Environment,
}

impl Strings {
    const fn sizes(self) -> &'static str {
        match self {
            Self::Arguments => "args_sizes_get",
            Self::Environment => "environ_sizes_get",
        }
    }

    const fn get(self) -> &'static str {
        match self {
            Self::Arguments => "args_get",
            Self::Environment => "environ_get",
        }
    }
}

/// The memory that a sleep uses: WASI's `subscription`, the `event` that it
/// returns, and the number of events, rounded up to eight bytes.
const SUBSCRIPTION_BYTES: u32 = 48;
const EVENT_BYTES: u32 = 32;
const SLEEP_SCRATCH: u32 = SUBSCRIPTION_BYTES + EVENT_BYTES + 8;
const SUBSCRIPTION_CLOCK_ABSTIME: i32 = 1;
const IOVEC_LEN: u32 = 8;
const FILESTAT_BYTES: u32 = 64;
const FILESTAT_SIZE: i32 = 32;

const UNREACHABLE: u8 = 0x00;
const BLOCK: u8 = 0x02;
const LOOP: u8 = 0x03;
const IF: u8 = 0x04;
const ELSE: u8 = 0x05;
const BR: u8 = 0x0C;
const RETURN: u8 = 0x0F;
/// Part of the tail call proposal, which WebAssembly 3.0 includes.
const RETURN_CALL: u8 = 0x12;
const LOCAL_GET: u8 = 0x20;
const LOCAL_SET: u8 = 0x21;
const LOCAL_TEE: u8 = 0x22;
const I32_LOAD: u8 = 0x28;
const I32_LOAD8_U: u8 = 0x2D;
const I32_STORE: u8 = 0x36;
const I32_STORE8: u8 = 0x3A;
const I32_LOAD16_U: u8 = 0x2F;
const I32_STORE16: u8 = 0x3B;
const I64_LOAD: u8 = 0x29;
const I64_STORE: u8 = 0x37;
const LOADS: WidthOpcodes = WidthOpcodes {
    byte: I32_LOAD8_U,
    half: I32_LOAD16_U,
    word: I32_LOAD,
};
const STORES: WidthOpcodes = WidthOpcodes {
    byte: I32_STORE8,
    half: I32_STORE16,
    word: I32_STORE,
};
const I32_CLZ: u8 = 0x67;
const I32_CTZ: u8 = 0x68;
const I32_POPCNT: u8 = 0x69;
const I32_AND: u8 = 0x71;
const I32_OR: u8 = 0x72;
const I32_XOR: u8 = 0x73;
const I32_SHL: u8 = 0x74;
const I32_SHR_U: u8 = 0x76;
const I32_ROTL: u8 = 0x77;
const I64_EXTEND_I32_U: u8 = 0xAD;
const I32_EQZ: u8 = 0x45;
const I64_CONST: u8 = 0x42;
const I64_EQZ: u8 = 0x50;
const I64_SUB: u8 = 0x7D;
const F64_CONST: u8 = 0x44;
const I64_NE: u8 = 0x52;
const I32_WRAP_I64: u8 = 0xA7;
const F32_GT: u8 = 0x5E;
const F64_GT: u8 = 0x64;
const I32_REINTERPRET_F32: u8 = 0xBC;
const I64_REINTERPRET_F64: u8 = 0xBD;
const F32_REINTERPRET_I32: u8 = 0xBE;
const F64_REINTERPRET_I64: u8 = 0xBF;
const MEMORY_GROW: u8 = 0x40;
/// The prefix of the bulk memory instructions from WebAssembly 2.0. The number
/// of the instruction follows it.
const BULK: u8 = 0xFC;
const MEMORY_COPY: u32 = 10;
const MEMORY_FILL: u32 = 11;

const ALIGN: u32 = 4;

const WORD: i32 = 4;
const PAGE_BITS: i32 = 16;
const I32_ADD: u8 = 0x6A;
const I32_SUB: u8 = 0x6B;
const I32_MUL: u8 = 0x6C;
const I32_DIV_U: u8 = 0x6E;
const I32_REM_U: u8 = 0x70;
const I32_EQ: u8 = 0x46;
const I32_LT_U: u8 = 0x49;
const I32_GE_U: u8 = 0x4F;
const SELECT: u8 = 0x1B;
const EMPTY: u8 = 0x40;
const GLOBAL_GET: u8 = 0x23;
const GLOBAL_SET: u8 = 0x24;
/// The index of the global that holds the stack pointer. The stack is for frame
/// slots.
const STACK_POINTER: u32 = 0;

/// The size of the stack for frame slots.
///
/// A large one costs little, because only the pages that a program writes take
/// up memory. The engine's own stack usually runs out first, since it keeps
/// much more for each call than a typical frame's slots. This one runs out
/// first only if frames consist mostly of slots.
const STACK_BYTES: u32 = 1 << 20;

const fn float_opcode(float: Float) -> u8 {
    let binary32 = match float.operation {
        Operation::Sqrt => 0x91,
        Operation::Add => 0x92,
        Operation::Sub => 0x93,
        Operation::Mul => 0x94,
        Operation::Div => 0x95,
        // WebAssembly's core instructions have no fused multiply-add. The one
        // in relaxed SIMD may round twice. So `fma` and the error of a product
        // are compiled from their definitions.
        Operation::Fma | Operation::ProductError | Operation::MulSub => {
            panic!("wasm32 computes a fused operation by its definition")
        }
        Operation::Integral(_) => {
            panic!("this target says it rounds no float to an integer itself")
        }
    };
    match float.format {
        Format::Binary32 => binary32,
        // Each opcode for binary64 is 14 above the one for binary32.
        Format::Binary64 => binary32 + 14,
    }
}

fn bits(class: Class) -> u16 {
    class.bits(WORD_BITS)
}

/// The width of the widest value.
const ALL_BITS: u16 = 64;

/// The type of the local that holds a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ValueType {
    I32,
    I64,
    /// The bits of a binary64 number that only float routines read.
    F64,
}

impl ValueType {
    fn of(class: Class) -> Self {
        if class.width().is_some_and(|bits| bits > WORD_BITS) {
            Self::I64
        } else {
            Self::I32
        }
    }

    const fn code(self) -> u8 {
        match self {
            Self::I32 => I32,
            Self::I64 => I64,
            Self::F64 => F64,
        }
    }

    /// Returns the instruction for this type that corresponds to an `i32` one.
    ///
    /// In the specification's numbering, an `i64` comparison is 11 above its
    /// `i32` form, and an `i64` count or arithmetic instruction is 18 above.
    const fn opcode(self, i32_opcode: u8) -> u8 {
        match (self, i32_opcode) {
            (Self::I32, _) => i32_opcode,
            (Self::I64, 0x45..=0x4F) => i32_opcode + 0x0B,
            (Self::I64, 0x67..=0x78) => i32_opcode + 0x12,
            (Self::I64 | Self::F64, _) => panic!("no such instruction at this type"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct WidthOpcodes {
    byte: u8,
    half: u8,
    word: u8,
}

#[derive(Clone, Copy)]
enum Source {
    Const(u64),
    Addr(DataId),
    Local(u32),
    /// An index among the body's `i64` locals, which come after all its `i32`
    /// locals.
    Wide(u32),
    /// An index among the body's `f64` locals, which come after all its `i64`
    /// locals.
    Double(u32),
}

#[expect(
    clippy::too_many_lines,
    reason = "memory scratch and import indices must be planned before bodies"
)]
pub(crate) fn lower(program: &Program) -> Code {
    let facts = ValueFacts::of(program);
    let bits_read = low_bits_read(program, &facts);
    let plan = Plan::new(program, &bits_read);

    let mut data_start = IOVECS + IOVEC_LEN * len32(plan.iovec_count);
    // WASI needs a sleep's subscription, its event and the number of events to
    // be aligned to eight bytes.
    let sleep_scratch = plan.required_imports.contains(&"poll_oneoff").then(|| {
        let at = data_start.next_multiple_of(8);
        data_start = at + SLEEP_SCRATCH;
        at
    });

    // WASI needs a `filestat` to be aligned to eight bytes.
    let filestat_scratch = plan.required_imports.contains(&"fd_filestat_get").then(|| {
        let at = data_start.next_multiple_of(8);
        data_start = at + FILESTAT_BYTES;
        at
    });

    let [arguments, environment] = [Strings::Arguments, Strings::Environment].map(|strings| {
        plan.required_imports.contains(&strings.get()).then(|| {
            let at = data_start.next_multiple_of(4);
            data_start = at + 4;
            i32::try_from(at).expect("the first bytes of memory")
        })
    });

    let required_imports = plan.required_imports.clone();
    let mut state = Lowering {
        program,
        entry: program.entry(),
        role: FunctionRole::Entry,
        function: program.entry(),
        frame: Frame::default(),
        stack: None,
        iovecs: vec![None; plan.iovec_count],
        sleep_scratch,
        filestat_scratch,
        arguments,
        environment,
        plan,
        data_start,
        body: Bytes::default(),
        next_iovec: 0,
        depth: 0,
        open_ifs: Vec::new(),
        loops: Vec::new(),
        imports: Vec::new(),
        facts,
        last_set: None,
        kept: Vec::new(),
        reads: Vec::new(),
        sets: Vec::new(),
        returned: None,
        result_types: Vec::new(),
        is_read: read_anywhere(program),
        rotates: rotates::Plan::of_widths(program, WORD_BITS, &[32, 64]),
        bits_read,
        stored_bits: stored_bits(program),
    };

    // A function's index depends on how many imports there are. So all imports
    // have to be known before any call is written.
    for import in [
        "fd_write",
        "fd_read",
        "fd_pread",
        "fd_pwrite",
        "path_open",
        "path_rename",
        "path_unlink_file",
        "fd_close",
        "fd_sync",
        "random_get",
        "fd_filestat_get",
        "clock_time_get",
        "poll_oneoff",
        "args_sizes_get",
        "args_get",
        "environ_sizes_get",
        "environ_get",
    ] {
        if required_imports.contains(&import) {
            state.imports.push(import);
        }
    }
    if state.needs_proc_exit() {
        state.imports.push("proc_exit");
    }

    let globals_end = data_start + state.globals_offset() + len32(program.globals().len());
    let has_slots = state
        .plan
        .functions
        .iter()
        .flatten()
        .any(|frame| frame.slots.is_some());
    state.stack = has_slots.then(|| Stack {
        start: globals_end.next_multiple_of(16),
        deep: len32(state.imports.len()) + len32(state.plan.functions.iter().flatten().count()),
    });
    let mut bodies = state.bodies();
    let memory_end = state.stack.map_or(globals_end, |stack| {
        bodies.push(Body {
            params: Vec::new(),
            returns: Vec::new(),
            locals: 0,
            wides: 0,
            doubles: 0,
            code: {
                let mut code = Bytes::default();
                code.byte(CALL);
                code.uleb(stack.deep);
                code.finish()
            },
        });
        stack.start + STACK_BYTES
    });

    Code {
        data: state.segments(data_start),
        memory_end,
        stack_top: state.stack.map(|_| memory_end),
        // WASI doesn't run a module that has imports but doesn't export a
        // memory, even if no import uses the memory.
        has_memory: !state.imports.is_empty() || state.stack.is_some(),
        entry: state.entry.index(),
        imports: state.imports,
        bodies,
    }
}

/// Chooses the type of each value's local.
///
/// A number wider than a word gets an `f64` if only float routines read it. It
/// gets an `i64` if any other code reads more than its low word, and otherwise
/// an `i32`.
fn local_types(program: &Program, bits_read: &[u16]) -> Vec<ValueType> {
    let floats_only = read_by_floats_only(program);
    (0..program.values_count())
        .map(|at| match ValueType::of(program.class(ValueId::at(at))) {
            ValueType::I64 if bits_read[at] <= WORD_BITS => ValueType::I32,
            ValueType::I64 if floats_only[at] => ValueType::F64,
            held => held,
        })
        .collect()
}

/// Finds the values that only float routines read. Each is the bits of a
/// binary64 number, so a float instruction can use it directly from an `f64`
/// local.
fn read_by_floats_only(program: &Program) -> Vec<bool> {
    let mut by_floats = vec![0; program.values_count()];
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for op in program.every(body) {
            if let Op::Call { function, args, .. } = *op
                && let Some(symbol) = program.function(function).external()
                && WideFloat::named(program.name(symbol)).is_some()
            {
                for &arg in program.values(args) {
                    by_floats[arg.index()] += 1;
                }
            }
        }
    }
    let uses = program.use_counts();
    uses.iter()
        .zip(by_floats)
        .map(|(&uses, by_floats)| uses > 0 && uses == by_floats)
        .collect()
}

fn tally(counts: &mut Vec<u32>, local: u32) {
    let at = usize::try_from(local).expect("a local index fits");
    if counts.len() <= at {
        counts.resize(at + 1, 0);
    }
    counts[at] += 1;
}

fn stored_bits(program: &Program) -> Vec<u16> {
    (0..program.values_count())
        .map(|at| stored(program.class(ValueId::at(at))))
        .collect()
}

/// Returns how many low bits of a new value of `class` can be set.
fn stored(class: Class) -> u16 {
    if class == Class::Natural {
        WORD_BITS
    } else {
        bits(class)
    }
}

/// Finds how many low bits of each value are read.
///
/// A value that a transfer passes on counts as read in full, because a
/// comparison may later see bits that a conversion would have cleared. Any
/// other reader comes after the value's definition, so one backward pass finds
/// all of them.
fn low_bits_read(program: &Program, facts: &ValueFacts) -> Vec<u16> {
    let mut low = vec![0u16; program.values_count()];
    let mut ops = Vec::new();
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for region in regions_within(program, body) {
            if let Some(terminator) = program.region(region).terminator {
                for &value in program.values(terminator.values) {
                    low[value.index()] = ALL_BITS;
                }
            }
        }
        ops.extend(program.walk_within(body));
    }
    for (op, results) in ops.into_iter().rev() {
        let result_bits_read = results
            .first()
            .map_or(ALL_BITS, |result| low[result.index()]);
        for OperandRead { value, bits } in
            low_bits_of_operands(program, facts, op, results, result_bits_read)
        {
            let read = &mut low[value.index()];
            *read = (*read).max(bits);
        }
    }
    low
}

fn low_bits_of_operands(
    program: &Program,
    facts: &ValueFacts,
    op: &Op,
    results: &[ValueId],
    result_bits_read: u16,
) -> Vec<OperandRead> {
    let read = |value, bits| OperandRead { value, bits };
    match *op {
        // If a conversion doesn't clear any bits, its result also has the
        // higher bits of its operand. So it reads as many bits as are read of
        // its result.
        Op::Convert { value } => {
            let kept = bits(program.class(results[0]));
            let narrows = !facts.is_lossless(results[0]) && kept < stored(program.class(value));
            let bits = if narrows {
                result_bits_read.min(kept)
            } else {
                result_bits_read
            };
            vec![read(value, bits)]
        }
        Op::Binary {
            op: Binary::Add | Binary::Sub | Binary::Mul | Binary::And | Binary::Or | Binary::Xor,
            left,
            right,
        } => vec![read(left, result_bits_read), read(right, result_bits_read)],
        Op::Shift {
            direction: Direction::Up,
            value,
            ..
        } => vec![read(value, result_bits_read)],
        _ => program
            .operands(op)
            .map(|value| read(value, ALL_BITS))
            .collect(),
    }
}

#[derive(Clone, Copy, Debug)]
struct OperandRead {
    value: ValueId,
    bits: u16,
}

fn read_anywhere(program: &Program) -> Vec<bool> {
    let mut read = vec![false; program.values_count()];
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for region in regions_within(program, body) {
            if let Some(terminator) = program.region(region).terminator {
                for &value in program.values(terminator.values) {
                    read[value.index()] = true;
                }
            }
            for op in program.ops(region) {
                for value in program.operands(op) {
                    read[value.index()] = true;
                }
            }
        }
    }
    read
}

fn regions_within(program: &Program, region: RegionId) -> Vec<RegionId> {
    let mut found = vec![region];
    let mut at = 0;
    while let Some(&region) = found.get(at) {
        at += 1;
        for op in program.ops(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => found.extend([then_region, else_region]),
                Op::Loop { body, .. } => found.push(body),
                _ => {}
            }
        }
    }
    found
}

#[derive(Clone, Copy, Default)]
struct Frame {
    /// The function's position among the functions with bodies.
    index: u32,
    slots: Option<Slots>,
    /// The number of `i32` locals, including the parameters.
    words: u32,
    /// The number of `i64` locals, which come after the `i32` locals. The `f64`
    /// locals come after those.
    wides: u32,
    doubles: u32,
}

/// A body's frame slots. `base` is the `i32` local with the address of the
/// first slot, and `bytes` is the size of all of them.
#[derive(Clone, Copy)]
struct Slots {
    base: u32,
    bytes: u32,
}

/// The stack of frame slots.
///
/// It must not grow below the address `start`. If it would, the body calls the
/// function `deep`, which calls itself until the engine's own stack runs out.
/// So the program ends in the same way as with any other deep recursion.
#[derive(Clone, Copy)]
struct Stack {
    start: u32,
    deep: u32,
}

struct Plan {
    source: Vec<Source>,
    /// Indexed by function.
    layouts: Vec<FrameLayout>,
    /// Indexed by value. See [`local_types`].
    types: Vec<ValueType>,
    locals: u32,
    wides: u32,
    doubles: u32,
    iovec_count: usize,
    required_imports: Vec<&'static str>,
    functions: Vec<Option<Frame>>,
}

impl Plan {
    /// Numbers the locals of each body from zero, starting with its parameters.
    fn new(program: &Program, bits_read: &[u16]) -> Self {
        let mut plan = Self {
            source: vec![Source::Local(0); program.values_count()],
            layouts: Vec::new(),
            types: local_types(program, bits_read),
            locals: 0,
            wides: 0,
            doubles: 0,
            iovec_count: 0,
            required_imports: Vec::new(),
            functions: Vec::new(),
        };
        let mut index = 0;
        for function in program.functions() {
            let frame = function.body().map(|body| {
                let frame = plan.plan_body(program, body, index);
                index += 1;
                frame
            });
            if frame.is_none() {
                plan.layouts.push(FrameLayout::default());
            }
            plan.functions.push(frame);
        }
        plan
    }

    fn plan_body(&mut self, program: &Program, body: RegionId, index: u32) -> Frame {
        self.locals = 0;
        self.wides = 0;
        self.doubles = 0;
        // The first locals are the parameters, even those that aren't `i32`.
        for &param in program.values(program.region(body).params) {
            self.source[param.index()] = Source::Local(self.locals);
            self.types[param.index()] = ValueType::of(program.class(param));
            self.locals += 1;
        }
        self.plan_ops(program, body);
        let layout = FrameLayout::of(program, body);
        let slots = (layout.bytes() > 0).then(|| {
            self.locals += 1;
            Slots {
                base: self.locals - 1,
                bytes: layout.bytes().next_multiple_of(8),
            }
        });
        self.layouts.push(layout);
        Frame {
            index,
            slots,
            words: self.locals,
            wides: self.wides,
            doubles: self.doubles,
        }
    }

    /// Records the imports that `routine` calls, and reserves a WASI vector if
    /// it uses one. This has to be done before any body is lowered.
    fn plan_call(&mut self, routine: &str) {
        let routine =
            find_routine(system::ROUTINES, routine).expect("acceptance rejects any other routine");
        if routine.iovec {
            self.iovec_count += 1;
        }
        for &import in routine.imports {
            self.require(import);
        }
    }

    fn require(&mut self, import: &'static str) {
        if !self.required_imports.contains(&import) {
            self.required_imports.push(import);
        }
    }

    fn plan_region(&mut self, program: &Program, region: RegionId) {
        for &param in program.values(program.region(region).params) {
            self.give_local(param);
        }
        self.plan_ops(program, region);
    }

    fn plan_ops(&mut self, program: &Program, region: RegionId) {
        for (op, results) in program.walk(region) {
            match *op {
                Op::Constant { value, .. } => {
                    self.source[results[0].index()] = Source::Const(value);
                }
                Op::AddressOf(data) => self.source[results[0].index()] = Source::Addr(data),
                _ => {
                    for &result in results {
                        self.give_local(result);
                    }
                }
            }
            if let Op::Call { function, .. } = *op
                && let Some(symbol) = program.function(function).external()
            {
                self.plan_call(program.name(symbol));
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.plan_region(program, then_region);
                    self.plan_region(program, else_region);
                }
                Op::Loop { body, .. } => self.plan_region(program, body),
                _ => {}
            }
        }
    }

    fn give_local(&mut self, value: ValueId) {
        self.source[value.index()] = match self.types[value.index()] {
            ValueType::I32 => {
                self.locals += 1;
                Source::Local(self.locals - 1)
            }
            ValueType::I64 => {
                self.wides += 1;
                Source::Wide(self.wides - 1)
            }
            ValueType::F64 => {
                self.doubles += 1;
                Source::Double(self.doubles - 1)
            }
        };
    }
}

struct LoopFrame {
    params: Vec<ValueId>,
    continue_label: usize,
    results: Vec<ValueId>,
    break_label: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionRole {
    Entry,
    Function,
}

impl FunctionRole {
    fn at(index: usize, entry: FunctionId) -> Self {
        if index == entry.index() {
            Self::Entry
        } else {
            Self::Function
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Interior,
    EntryEnd,
}

#[derive(Debug)]
struct OpenIf {
    results: Vec<ValueId>,
}

#[derive(Clone, Copy, Debug, Default)]
struct Iovec {
    base: u32,
    length: u32,
}

#[derive(Clone, Copy, Debug)]
struct LocalSet {
    start: usize,
    end: usize,
    local: u32,
}

#[derive(Debug)]
struct FinishedBody {
    code: Vec<u8>,
    named: u32,
}

struct Lowering<'a> {
    program: &'a Program,
    data_start: u32,
    entry: FunctionId,
    role: FunctionRole,
    /// The function whose body is being written.
    function: FunctionId,
    frame: Frame,
    /// Present if any body has frame slots.
    stack: Option<Stack>,
    plan: Plan,
    body: Bytes,
    /// One for each call that moves bytes. It's absent if the address and the
    /// length weren't constant.
    iovecs: Vec<Option<Iovec>>,
    /// Present only if the program sleeps.
    sleep_scratch: Option<u32>,
    filestat_scratch: Option<u32>,
    /// The address of the cell that points to the saved arguments.
    arguments: Option<i32>,
    /// The same for the environment's entries.
    environment: Option<i32>,
    next_iovec: usize,
    depth: usize,
    open_ifs: Vec<OpenIf>,
    loops: Vec<LoopFrame>,
    imports: Vec<&'static str>,
    facts: ValueFacts,
    /// The last instruction, if it set a local. If the next one reads the same
    /// local, both can be replaced.
    last_set: Option<LocalSet>,
    kept: Vec<LocalSet>,
    reads: Vec<u32>,
    sets: Vec<u32>,
    /// The position after the last return. Code that starts there isn't
    /// reachable.
    returned: Option<usize>,
    /// The result types of the body being written.
    result_types: Vec<ValueType>,
    is_read: Vec<bool>,
    rotates: rotates::Plan,
    bits_read: Vec<u16>,
    /// How many low bits of each value can be set.
    stored_bits: Vec<u16>,
}

impl Lowering<'_> {
    fn needs_proc_exit(&self) -> bool {
        self.program
            .functions()
            .iter()
            .enumerate()
            .any(|(id, function)| {
                function.body().is_some_and(|body| {
                    self.region_needs_proc_exit(body, FunctionRole::at(id, self.entry))
                })
            })
    }

    /// Returns whether the region needs `proc_exit`. To exit with zero,
    /// `_start` can just return, which takes one byte.
    fn region_needs_proc_exit(&self, region: RegionId, role: FunctionRole) -> bool {
        let returns_nonzero_status = role == FunctionRole::Entry
            && self
                .program
                .region(region)
                .terminator
                .is_some_and(|t| t.exit == Exit::Return)
            && self
                .program
                .outgoing(region)
                .first()
                .is_some_and(|&value| self.known(value) != Some(0));
        returns_nonzero_status
            || self.program.ops(region).iter().any(|op| match *op {
                Op::Call { function, args, .. } => {
                    self.program
                        .function(function)
                        .external()
                        .and_then(|symbol| {
                            find_routine(system::ROUTINES, self.program.name(symbol))
                        })
                        .is_some_and(|routine| routine.ends)
                        && !(role == FunctionRole::Entry && self.is_zero_status(args))
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region_needs_proc_exit(then_region, role)
                        || self.region_needs_proc_exit(else_region, role)
                }
                Op::Loop { body, .. } => self.region_needs_proc_exit(body, role),
                _ => false,
            })
    }

    fn is_zero_status(&self, args: Range) -> bool {
        self.program
            .values(args)
            .first()
            .is_some_and(|&value| self.known(value) == Some(0))
    }

    /// Writes the body of every function. `_start` has no results even if the
    /// entry function does, because WASI takes the status through `proc_exit`.
    fn bodies(&mut self) -> Vec<Body> {
        let mut bodies = Vec::new();
        for (id, function) in self.program.functions().iter().enumerate() {
            let Some(body) = function.body() else {
                continue;
            };
            self.role = FunctionRole::at(id, self.entry);
            self.function = FunctionId::at(id);
            self.frame = self.plan.functions[id].expect("a body has a frame");
            self.result_types = self.types(function.returns.classes());
            self.body = Bytes::default();
            self.begin_body();
            self.region(body);
            // Validation doesn't work out that both branches of an `if` return,
            // or that an import without results never returns. After
            // `unreachable`, it accepts the end of the body.
            if self.role != FunctionRole::Entry
                && !function.returns.classes().is_empty()
                && self.program.region(body).terminator.is_none()
            {
                self.body.byte(UNREACHABLE);
            }

            let codes = |types: Vec<ValueType>| types.into_iter().map(ValueType::code).collect();
            let (params, returns) = if self.role == FunctionRole::Entry {
                (Vec::new(), Vec::new())
            } else {
                let params = self.types(function.params);
                (codes(params), codes(self.result_types.clone()))
            };
            let FinishedBody { code, named } = self.finish_body();
            let count = len32(params.len());
            bodies.push(Body {
                params,
                locals: named.max(count) - count,
                wides: self.frame.wides,
                doubles: self.frame.doubles,
                returns,
                code,
            });
        }
        bodies
    }

    fn types(&self, classes: Range) -> Vec<ValueType> {
        let classes = self.program.signature(classes).iter();
        classes.map(|&class| ValueType::of(class)).collect()
    }

    fn segments(&self, data_start: u32) -> Vec<Segment> {
        let mut vectors = Vec::new();
        for iovec in &self.iovecs {
            // If the address and length weren't constant, the code writes them
            // to the vector just before the call.
            let Iovec { base, length } = iovec.unwrap_or_default();
            vectors.extend_from_slice(&base.to_le_bytes());
            vectors.extend_from_slice(&length.to_le_bytes());
        }

        let mut blob = self.program.data().to_vec();
        blob.resize(
            usize::try_from(self.globals_offset()).expect("an offset"),
            0,
        );
        blob.extend_from_slice(self.program.globals());
        let mut data = written_runs(&vectors, IOVECS);
        data.extend(written_runs(&blob, data_start));
        data
    }

    fn region(&mut self, region: RegionId) {
        let program = self.program;
        let terminator = program.region(region).terminator;
        let ending = self.role == FunctionRole::Entry && self.depth == 0 && terminator.is_none();
        let last = program.ops(region).len();
        for (at, (op, results)) in program.walk(region).enumerate() {
            let position = if ending && at + 1 == last {
                Position::EntryEnd
            } else {
                Position::Interior
            };
            self.instruction(op, results, position);
        }
        if let Some(terminator) = terminator {
            self.terminator(terminator);
        } else if self.depth > 0 && self.returned != Some(self.body.len()) {
            self.body.byte(UNREACHABLE);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one call per op; the length is the patterns"
    )]
    fn instruction(&mut self, op: &Op, results: &[ValueId], position: Position) {
        let program = self.program;
        if let [result] = *results {
            if self.rotates.omitted.contains(&result) {
                return;
            }
            if let Some(&rotate) = self.rotates.roots.get(&result) {
                return self.rotate(rotate, result);
            }
        }
        match op {
            Op::NaturalConstant(_) => unreachable!("target acceptance rejects arbitrary precision"),
            Op::Float { float, operands } => {
                assert_eq!(float.format, Format::Binary32, "a wider float is a routine");
                for &operand in program.values(*operands) {
                    self.push(operand);
                    self.body.byte(F32_REINTERPRET_I32);
                }
                self.body.byte(float_opcode(*float));
                self.body.byte(I32_REINTERPRET_F32);
                self.set(results[0]);
            }
            Op::Cell { .. }
            | Op::CellTag { .. }
            | Op::CellField { .. }
            | Op::BufferEmpty { .. }
            | Op::Known(_)
            | Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferReplace { .. }
            | Op::BufferMove { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferReserve { .. }
            | Op::BufferConcat { .. }
            | Op::BufferRoom { .. }
            | Op::BufferAt { .. }
            | Op::BufferDifference { .. }
            | Op::BufferRepeat { .. }
            | Op::Keep { .. }
            | Op::Claim { .. }
            | Op::Release { .. }
            | Op::BufferField { .. } => {
                unreachable!("target preparation legalizes abstract cells")
            }
            Op::Constant { .. } | Op::AddressOf(_) => {}
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                let at = self.widest(&[*then, *otherwise, results[0]]);
                self.push_as(*then, at);
                self.push_as(*otherwise, at);
                self.push_as(*condition, ValueType::I32);
                self.body.byte(SELECT);
                self.set_from(at, results[0]);
            }
            Op::Frame { .. } => {
                let offset = self.plan.layouts[self.function.index()].offset(results[0]);
                self.frame_base();
                if offset > 0 {
                    self.constant_i32(offset.cast_signed());
                    self.body.byte(I32_ADD);
                }
                self.set(results[0]);
            }
            Op::Binary { op, left, right } => {
                let at = if matches!(op, Binary::ShiftUp | Binary::ShiftDown) {
                    self.widest_class(&[*left, results[0]])
                } else {
                    self.widest(&[*left, *right, results[0]])
                };
                let opcode = match op {
                    Binary::Add => I32_ADD,
                    Binary::Sub => I32_SUB,
                    Binary::Mul => I32_MUL,
                    Binary::And => I32_AND,
                    Binary::Or => I32_OR,
                    Binary::Xor => I32_XOR,
                    // Preparation leaves only shifts by less than the width.
                    Binary::ShiftUp => I32_SHL,
                    Binary::ShiftDown => I32_SHR_U,
                    Binary::Monus => {
                        self.monus(at, *left, *right, results[0]);
                        return;
                    }
                    Binary::MulHigh => {
                        unreachable!("high-half multiplication requires target support")
                    }
                    Binary::Div | Binary::Mod => {
                        self.divide(at, *op, [*left, *right], results[0]);
                        return;
                    }
                };
                self.push_as(*left, at);
                self.push_as(*right, at);
                self.body.byte(at.opcode(opcode));
                self.set_from(at, results[0]);
            }
            Op::Shift {
                direction,
                value,
                by,
            } => {
                let at = self.widest_class(&[*value, results[0]]);
                self.push_as(*value, at);
                self.constant(at, u64::from(*by));
                self.body.byte(at.opcode(match direction {
                    Direction::Up => I32_SHL,
                    Direction::Down => I32_SHR_U,
                }));
                self.set_from(at, results[0]);
            }
            Op::Count { count, value } => self.bit_count(*count, *value, results[0]),
            Op::SwapBytes { .. } => unreachable!("this target says it swaps no bytes itself"),
            Op::Truncate { .. } => unreachable!("this target says it truncates no float itself"),
            Op::Block { block, operands } => self.block(*block, program.values(*operands)),
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let at = self.widest(&[*left, *right]);
                let opcode = match relation {
                    Relation::Equal => I32_EQ,
                    Relation::Less => I32_LT_U,
                    Relation::FloatNotAbove(format) => {
                        assert_eq!(*format, Format::Binary32, "a wider float is a routine");
                        for operand in [*left, *right] {
                            self.push(operand);
                            self.body.byte(F32_REINTERPRET_I32);
                        }
                        self.body.byte(F32_GT);
                        self.body.byte(I32_EQZ);
                        self.set(results[0]);
                        return;
                    }
                };
                self.push_as(*left, at);
                self.push_as(*right, at);
                self.body.byte(at.opcode(opcode));
                self.set(results[0]);
            }
            Op::Load {
                width,
                address,
                offset,
            } => self.load_at(*width, *address, *offset, results[0]),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => self.store_at(*width, *address, *offset, *value),
            // If the result is in an `f64` for float routines, the conversion
            // is done on an `i64` with the same bits.
            Op::Convert { value } => {
                let at = self.widest(&results[..1]);
                self.push_as(*value, at);
                let kept = bits(self.program.class(results[0]));
                if kept < self.stored_bits[value.index()]
                    && !self.facts.is_lossless(results[0])
                    && self.bits_read[results[0].index()] > kept
                {
                    self.narrow(at, kept);
                }
                self.set_from(at, results[0]);
            }
            Op::Call { function, args, .. } => {
                if let Some(symbol) = program.function(*function).external() {
                    self.platform_named(
                        program.name(symbol),
                        program.values(*args),
                        results,
                        position,
                    );
                    return;
                }
                let callee = program.function(*function);
                self.push_args(*function, program.values(*args));
                self.call(self.function_index(*function));
                let returned = program.signature(callee.returns.classes());
                for (&result, &class) in results.iter().zip(returned).rev() {
                    self.set_from(ValueType::of(class), result);
                }
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => self.conditional(*condition, *then_region, *else_region, results),
            Op::Loop { initial, body } => {
                self.repeat(program.values(*initial), *body, results);
            }
        }
    }

    fn rotate(&mut self, Rotate { value, bits, count }: Rotate, result: ValueId) {
        let at = if bits > WORD_BITS {
            ValueType::I64
        } else {
            ValueType::I32
        };
        self.push_as(value, at);
        match count {
            rotates::Count::Immediate(by) => self.constant(at, by.into()),
            rotates::Count::Register(by) => self.push_as(by, at),
        }
        self.body.byte(at.opcode(I32_ROTL));
        self.set_from(at, result);
    }

    fn load_at(&mut self, width: Width, address: ValueId, offset: Offset, result: ValueId) {
        self.push(address);
        if width == Width::Bits64 {
            self.access_wide(I64_LOAD, offset);
            self.set_from(ValueType::I64, result);
        } else {
            self.access(width, offset, LOADS);
            self.set_from(ValueType::I32, result);
        }
    }

    fn store_at(&mut self, width: Width, address: ValueId, offset: Offset, value: ValueId) {
        self.push(address);
        if width == Width::Bits64 {
            self.push_as(value, ValueType::I64);
            self.access_wide(I64_STORE, offset);
        } else {
            self.push_as(value, ValueType::I32);
            self.access(width, offset, STORES);
        }
    }

    fn narrow(&mut self, at: ValueType, kept: u16) {
        let mask = match at {
            ValueType::I32 if kept < WORD_BITS => u64::from((1u32 << kept) - 1),
            ValueType::I64 if kept < 64 => (1u64 << kept) - 1,
            _ => return,
        };
        self.constant(at, mask);
        self.body.byte(at.opcode(I32_AND));
    }

    fn monus(&mut self, at: ValueType, left: ValueId, right: ValueId, result: ValueId) {
        self.push_as(left, at);
        self.push_as(right, at);
        self.body.byte(at.opcode(I32_SUB));
        self.constant(at, 0);
        self.push_as(left, at);
        self.push_as(right, at);
        self.body.byte(at.opcode(I32_GE_U));
        self.body.byte(SELECT);
        self.set_from(at, result);
    }

    /// WebAssembly traps if the divisor is zero, but the machine IR defines a
    /// result for that case.
    fn divide(&mut self, at: ValueType, op: Binary, [left, right]: [ValueId; 2], result: ValueId) {
        self.push_as(right, at);
        if at == ValueType::I64 {
            self.constant(at, 0);
            self.body.byte(I64_NE);
        }
        self.body.byte(IF);
        self.body.byte(at.code());
        self.open();
        self.push_as(left, at);
        self.push_as(right, at);
        self.body.byte(at.opcode(if op == Binary::Div {
            I32_DIV_U
        } else {
            I32_REM_U
        }));
        self.body.byte(ELSE);
        if op == Binary::Div {
            self.constant(at, 0);
        } else {
            self.push_as(left, at);
        }
        self.close();
        self.set_from(at, result);
    }

    fn conditional(
        &mut self,
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
        results: &[ValueId],
    ) {
        self.push(condition);
        self.body.byte(IF);
        self.body.byte(EMPTY);
        self.open();

        self.open_ifs.push(OpenIf {
            results: results.to_vec(),
        });
        self.region(then_region);
        self.body.byte(ELSE);
        self.region(else_region);
        self.open_ifs.pop();

        self.close();
    }

    fn repeat(&mut self, initial: &[ValueId], body: RegionId, results: &[ValueId]) {
        let program = self.program;
        let params = program.values(program.region(body).params);
        self.transfer(initial, params);
        self.body.byte(BLOCK);
        self.body.byte(EMPTY);
        self.open();
        let break_label = self.depth - 1;
        self.body.byte(LOOP);
        self.body.byte(EMPTY);
        self.open();
        let continue_label = self.depth - 1;

        self.loops.push(LoopFrame {
            params: params.to_vec(),
            continue_label,
            results: results.to_vec(),
            break_label,
        });
        self.region(body);
        self.loops.pop();

        self.close();
        self.close();
    }

    fn terminator(&mut self, terminator: Terminator) {
        let program = self.program;
        let values = program.values(terminator.values);
        match terminator.exit {
            // Execution continues after the `if`, so no branch is needed.
            Exit::Yield => {
                let open_if = self.open_ifs.last().expect("a yield inside an if");
                let results = open_if.results.clone();
                self.transfer(values, &results);
            }
            Exit::Continue => {
                let frame = self.loops.last().expect("a continue inside a loop");
                let (params, continue_label) = (frame.params.clone(), frame.continue_label);
                self.transfer(values, &params);
                self.branch(continue_label);
            }
            Exit::Break => {
                let frame = self.loops.last().expect("a break inside a loop");
                let (results, break_label) = (frame.results.clone(), frame.break_label);
                self.transfer(values, &results);
                self.branch(break_label);
            }
            Exit::Return => self.return_values(values),
            Exit::TailCall(function) => self.tail_call(function, values),
        }
    }

    fn return_values(&mut self, values: &[ValueId]) {
        if self.role == FunctionRole::Entry {
            // `_start` has no results, so the status is passed to `proc_exit`.
            if let Some(index) = self.import("proc_exit") {
                for &value in values {
                    self.push(value);
                }
                self.call(index);
            } else if self.depth > 0 {
                self.ret();
            }
        } else {
            for (at, &value) in values.iter().enumerate() {
                self.push_as(value, self.result_types[at]);
            }
            self.leave_frame();
            self.ret();
        }
    }

    /// Ends the body with a call to `function`.
    ///
    /// `return_call` needs the callee to have the same results as the caller. A
    /// callee that never returns has none, so if the caller has some, this is
    /// an ordinary call. It keeps the caller's frame, but can happen only once.
    fn tail_call(&mut self, function: FunctionId, args: &[ValueId]) {
        self.push_args(function, args);
        if self.program.function(function).returns == Returns::Never
            && !self.result_types.is_empty()
        {
            self.call(self.function_index(function));
            self.body.byte(UNREACHABLE);
            return;
        }
        self.leave_frame();
        self.body.byte(RETURN_CALL);
        self.body.uleb(self.function_index(function));
    }

    /// Ends the program. In `_start`, a status of zero only needs a return, or
    /// nothing at all if this is the end of the body.
    fn exit(&mut self, status: ValueId, position: Position) {
        if self.role == FunctionRole::Entry && self.known(status) == Some(0) {
            if position != Position::EntryEnd {
                self.ret();
            }
        } else if let Some(index) = self.import("proc_exit") {
            self.push(status);
            self.call(index);
        }
    }

    /// Writes the number of strings to [`COUNT`] and their size in bytes to
    /// [`NWRITTEN`].
    fn measure_strings(&mut self, strings: Strings) {
        self.constant_i32(COUNT);
        self.constant_i32(NWRITTEN);
        let sizes = self
            .import(strings.sizes())
            .expect("reading the strings imports their sizes");
        self.call(sizes);
        self.body.byte(DROP); // There is nobody to report the errno to.
    }

    fn string_count(&mut self, strings: Strings, result: ValueId) {
        self.measure_strings(strings);
        self.constant_i32(COUNT);
        let width = match self.bits_read[result.index()] {
            0..=8 => Width::Byte,
            9..=16 => Width::Bits16,
            _ => Width::Word,
        };
        self.access(width, Offset::Bytes(0), LOADS);
        self.stored_bits[result.index()] = match width {
            Width::Byte => 8,
            Width::Bits16 => 16,
            Width::Bits32 | Width::Word => WORD_BITS,
            Width::Bits64 => unreachable!("a count of strings is read at a word or less"),
        };
        self.set(result);
    }

    /// Saves the strings in new memory, starting with their addresses. The
    /// address of that memory goes in `cell`.
    fn keep_strings(&mut self, strings: Strings, cell: i32) {
        self.measure_strings(strings);
        self.constant_i32(cell);
        self.push_addresses_size();
        self.constant_i32(NWRITTEN);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.body.byte(I32_ADD);
        self.grow_memory();
        self.access(Width::Word, Offset::Bytes(0), STORES);
        self.constant_i32(cell);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.constant_i32(cell);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.push_addresses_size();
        self.body.byte(I32_ADD);
        let get = self
            .import(strings.get())
            .expect("reading the strings imports them");
        self.call(get);
        self.body.byte(DROP); // There is nobody to report the errno to.
    }

    fn push_addresses_size(&mut self) {
        self.constant_i32(COUNT);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.constant_i32(WORD);
        self.body.byte(I32_MUL);
    }

    /// Copies or fills a block of memory. `memory.copy` allows the source and
    /// the destination to overlap in either direction.
    fn block(&mut self, block: Block, operands: &[ValueId]) {
        let &[first, second, third] = operands else {
            unreachable!("a block operation takes three operands");
        };
        let (operands, instruction) = match block.kind {
            BlockKind::Copy(_) => ([second, first, third], MEMORY_COPY),
            BlockKind::Fill => ([first, third, second], MEMORY_FILL),
            BlockKind::Difference
            | BlockKind::Equal
            | BlockKind::Find(_)
            | BlockKind::Remainder(_) => {
                unreachable!("preparation writes out comparisons and searches")
            }
        };
        for operand in operands {
            self.push_as(operand, ValueType::I32);
        }
        self.body.byte(BULK);
        self.body.uleb(instruction);
        // A copy has two memory indices, one for each side.
        if matches!(block.kind, BlockKind::Copy(_)) {
            self.body.uleb(0);
        }
        self.body.uleb(0);
    }

    /// Replaces a number of bytes on the stack with the address of that much
    /// new memory.
    fn grow_memory(&mut self) {
        self.constant_i32((1 << PAGE_BITS) - 1);
        self.body.byte(I32_ADD);
        self.constant_i32(PAGE_BITS);
        self.body.byte(I32_SHR_U);
        self.body.byte(MEMORY_GROW);
        self.body.uleb(0);
        self.constant_i32(PAGE_BITS);
        self.body.byte(I32_SHL);
    }

    /// Writes a load or a store. WebAssembly encodes the alignment as a power
    /// of two.
    fn access(&mut self, width: Width, offset: Offset, opcodes: WidthOpcodes) {
        let bytes = match offset {
            Offset::Bytes(bytes) => bytes,
            Offset::Words(words) => words * WORD,
        };
        let (opcode, align) = match width {
            Width::Byte => (opcodes.byte, 0),
            Width::Bits16 => (opcodes.half, 1),
            Width::Bits32 | Width::Word => (opcodes.word, 2),
            Width::Bits64 => unreachable!("a 64-bit number is loaded and stored apart"),
        };
        self.body.byte(opcode);
        self.body.uleb(align);
        self.body
            .uleb(u32::try_from(bytes).expect("a non-negative offset in range"));
    }

    /// Writes a load or a store of 64 bits. It's aligned to four bytes, like
    /// the fields of an object.
    fn access_wide(&mut self, opcode: u8, offset: Offset) {
        let bytes = match offset {
            Offset::Bytes(bytes) => bytes,
            Offset::Words(words) => words * WORD,
        };
        self.body.byte(opcode);
        self.body.uleb(2);
        self.body
            .uleb(u32::try_from(bytes).expect("a non-negative offset in range"));
    }

    fn platform_named(
        &mut self,
        name: &str,
        args: &[ValueId],
        results: &[ValueId],
        position: Position,
    ) {
        let routine =
            find_routine(system::ROUTINES, name).expect("acceptance rejects any other routine");
        (routine.body)(&mut Site {
            lowering: self,
            operands: args,
            results,
            position,
        });
    }

    fn wide_float(&mut self, float: WideFloat, args: &[ValueId], results: &[ValueId]) {
        for &pattern in args {
            self.push_as(pattern, ValueType::F64);
        }
        match float {
            WideFloat::Operation(operation) => {
                self.body.byte(float_opcode(Float {
                    operation,
                    format: Format::Binary64,
                }));
                self.set_from(ValueType::F64, results[0]);
            }
            // If either number is a NaN, `f64.gt` gives zero, so "not above"
            // gives one.
            WideFloat::NotAbove => {
                self.body.byte(F64_GT);
                self.body.byte(I32_EQZ);
                self.set(results[0]);
            }
        }
    }

    /// Moves bytes with `import`. The result is how many were moved, or
    /// `-errno`, as a system call would return.
    fn stream(&mut self, import: &str, transfer: &Transfer, result: ValueId) {
        let index = self.next_iovec;
        self.next_iovec += 1;
        let iovec = IOVECS + IOVEC_LEN * len32(index);
        let known = (self.known(transfer.base), self.known(transfer.length));
        if let (Some(base), Some(length)) = known {
            self.iovecs[index] = Some(Iovec { base, length });
        } else {
            self.store(iovec, transfer.base);
            self.store(iovec + 4, transfer.length);
        }
        self.push(transfer.descriptor);
        self.constant_i32(iovec.cast_signed());
        self.constant_i32(1);
        if let Some(place) = transfer.place {
            self.push_as(place, ValueType::I64);
        }
        self.constant_i32(NWRITTEN);
        let call = self.import(import).expect("a transfer imports its call");
        self.call(call);
        if self.is_read[result.index()] {
            self.set_result_from_errno(result);
        } else {
            self.body.byte(DROP); // Nothing reads the errno.
        }
    }

    /// Writes several pieces. Their addresses and lengths are already stored in
    /// the form that `fd_write` reads, as `ciovec`s.
    fn write_pieces(&mut self, args: &[ValueId], result: ValueId) {
        self.push(args[0]);
        self.push(args[1]);
        self.push(args[2]);
        self.constant_i32(NWRITTEN);
        let call = self.import("fd_write").expect("a write imports fd_write");
        self.call(call);
        self.set_result_from_errno(result);
    }

    /// Sets `result` to the size of a file, or to `-errno`. The size has 64
    /// bits, because a file may be larger than memory.
    fn size(&mut self, fd: ValueId, result: ValueId) {
        let at = self
            .filestat_scratch
            .expect("a size reserves its scratch")
            .cast_signed();
        // The errno replaces the device, which nothing reads.
        self.constant_i32(at);
        self.push(fd);
        self.constant_i32(at);
        let status = self
            .import("fd_filestat_get")
            .expect("a size imports fd_filestat_get");
        self.call(status);
        self.body.byte(I64_EXTEND_I32_U);
        self.access_wide(I64_STORE, Offset::Bytes(0));
        self.constant_i32(at);
        self.access_wide(I64_LOAD, Offset::Bytes(FILESTAT_SIZE));
        self.constant(ValueType::I64, 0);
        self.constant_i32(at);
        self.access_wide(I64_LOAD, Offset::Bytes(0));
        self.body.byte(I64_SUB);
        self.constant_i32(at);
        self.access_wide(I64_LOAD, Offset::Bytes(0));
        self.body.byte(I64_EQZ);
        self.body.byte(SELECT);
        self.set_from(ValueType::I64, result);
    }

    /// Opens a path. The flags are `path_open`'s open flags in the low byte,
    /// and its descriptor flags above them.
    fn open_at(&mut self, args: &[ValueId], result: ValueId) {
        self.constant_i32(PREOPENED);
        self.constant_i32(SYMLINK_FOLLOW);
        self.push(args[0]);
        self.push(args[1]);
        self.push(args[2]);
        self.constant_i32(0xFF);
        self.body.byte(I32_AND);
        for _ in 0..2 {
            self.push(args[3]);
            self.body.byte(I64_EXTEND_I32_U);
        }
        self.push(args[2]);
        self.constant_i32(8);
        self.body.byte(I32_SHR_U);
        self.constant_i32(NWRITTEN);
        let path_open = self.import("path_open").expect("an open imports path_open");
        self.call(path_open);
        self.set_result_from_errno(result);
    }

    /// Calls `import` with some paths. Each is passed as a directory, an
    /// address and a length. WASI returns zero for no error.
    fn change_paths(&mut self, import: &str, paths: &[ValueId], result: ValueId) {
        self.constant_i32(0);
        for &[address, length] in paths.as_chunks().0 {
            self.constant_i32(PREOPENED);
            self.push(address);
            self.push(length);
        }
        let change = self.import(import).expect("a change imports its function");
        self.call(change);
        self.body.byte(I32_SUB);
        self.set(result);
    }

    /// Calls `import`, which takes only a descriptor and returns only an
    /// errno. The result is `-errno`, which is zero for no error.
    fn finish(&mut self, import: &str, fd: ValueId, result: ValueId) {
        self.constant_i32(0);
        self.push(fd);
        let call = self.import(import).expect("a routine imports its call");
        self.call(call);
        self.body.byte(I32_SUB);
        self.set(result);
    }

    /// Fills a buffer with random bytes. WASI either fills all of it or returns
    /// an errno.
    fn random(&mut self, args: &[ValueId], result: ValueId) {
        self.push(args[0]);
        self.push(args[1]);
        let random_get = self
            .import("random_get")
            .expect("a fill imports random_get");
        self.call(random_get);
        self.all_or_errno(args[1], result);
    }

    /// Replaces the errno on the stack with a result. That is `room` if the
    /// errno is zero, because the call then filled the whole buffer, and
    /// `-errno` if not.
    fn all_or_errno(&mut self, room: ValueId, result: ValueId) {
        self.set(result);
        self.push(result);
        self.constant_i32(0);
        self.body.byte(I32_EQ);
        self.body.byte(IF);
        self.body.byte(I32);
        self.open();
        self.push(room);
        self.body.byte(ELSE);
        self.constant_i32(0);
        self.push(result);
        self.body.byte(I32_SUB);
        self.close();
        self.set(result);
    }

    /// Reads a clock. WASI needs eight bytes aligned to eight for the time. The
    /// cells [`NWRITTEN`] and [`COUNT`] together provide them, and neither is
    /// in use here.
    fn clock(&mut self, id: ValueId, results: &[ValueId]) {
        self.constant_i32(NWRITTEN);
        self.constant_i32(0);
        self.body.byte(I64_EXTEND_I32_U);
        self.body.byte(I64_STORE);
        self.body.uleb(3);
        self.body.uleb(0);
        self.push(id);
        self.constant_i32(1);
        self.body.byte(I64_EXTEND_I32_U);
        self.constant_i32(NWRITTEN);
        let clock_time_get = self
            .import("clock_time_get")
            .expect("a clock read imports clock_time_get");
        self.call(clock_time_get);
        self.body.byte(DROP); // The zeros already report the error.
        self.constant_i32(NWRITTEN);
        self.access_wide(I64_LOAD, Offset::Bytes(0));
        self.set_from(ValueType::I64, results[0]);
    }

    /// Sleeps until `args[1]`. The event that `poll_oneoff` returns isn't read.
    fn sleep(&mut self, args: &[ValueId], result: ValueId) {
        let at = self.sleep_scratch.expect("a sleep reserves its scratch");
        // The subscription contains no user data, the tag and id of the clock,
        // the deadline, a precision of zero, and the flag for an absolute
        // deadline.
        for (offset, word) in [(0, 0), (4, 0), (8, 0), (12, 0), (20, 0), (32, 0), (36, 0)] {
            self.constant_i32((at + offset).cast_signed());
            self.constant_i32(word);
            self.body.byte(I32_STORE);
            self.body.uleb(2);
            self.body.uleb(0);
        }
        self.store(at + 16, args[0]);
        self.constant_i32((at + 24).cast_signed());
        self.push_as(args[1], ValueType::I64);
        self.access_wide(I64_STORE, Offset::Bytes(0));
        self.constant_i32((at + 40).cast_signed());
        self.constant_i32(SUBSCRIPTION_CLOCK_ABSTIME);
        self.body.byte(I32_STORE);
        self.body.uleb(2);
        self.body.uleb(0);
        self.constant_i32(at.cast_signed());
        self.constant_i32((at + SUBSCRIPTION_BYTES).cast_signed());
        self.constant_i32(1);
        self.constant_i32((at + SUBSCRIPTION_BYTES + EVENT_BYTES).cast_signed());
        let poll_oneoff = self
            .import("poll_oneoff")
            .expect("a sleep imports poll_oneoff");
        self.call(poll_oneoff);
        self.set(result);
        self.constant_i32(0);
        self.push(result);
        self.body.byte(I32_SUB);
        self.set(result);
    }

    fn set_result_from_errno(&mut self, result: ValueId) {
        self.set(result);
        self.push(result);
        self.constant_i32(0);
        self.body.byte(I32_EQ);
        self.body.byte(IF);
        self.body.byte(I32);
        self.open();
        self.constant_i32(NWRITTEN);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.body.byte(ELSE);
        self.constant_i32(0);
        self.push(result);
        self.body.byte(I32_SUB);
        self.close();
        self.set(result);
    }

    /// Copies the sources to the destinations. All sources are pushed before
    /// any destination is set, so the copies can't overwrite each other's
    /// sources.
    fn transfer(&mut self, sources: &[ValueId], destinations: &[ValueId]) {
        for (&source, &destination) in sources.iter().zip(destinations) {
            let at = self.type_of(destination);
            self.push_as(source, at);
        }
        for &destination in destinations.iter().rev() {
            self.set(destination);
        }
    }

    fn type_of(&self, value: ValueId) -> ValueType {
        self.plan.types[value.index()]
    }

    /// Returns the type for a shift, which is that of the widest class. The
    /// distance may be 32 or more, so this can't depend on how many bits are
    /// read.
    fn widest_class(&self, values: &[ValueId]) -> ValueType {
        let classes = values.iter().map(|&value| self.program.class(value));
        classes.map(ValueType::of).max().unwrap_or(ValueType::I32)
    }

    /// Returns the type for an instruction on `values`. It's `i64` if any of
    /// them is in an `i64` or `f64` local.
    fn widest(&self, values: &[ValueId]) -> ValueType {
        let types = values.iter().map(|&value| match self.type_of(value) {
            ValueType::F64 => ValueType::I64,
            held => held,
        });
        types.max().unwrap_or(ValueType::I32)
    }

    /// Pushes `value` as the type `at`. A 32-bit value is extended with zeros,
    /// and a wider one is cut to its low word.
    fn push_as(&mut self, value: ValueId, at: ValueType) {
        if let Source::Const(number) = self.plan.source[value.index()] {
            return self.constant(at, number);
        }
        self.push(value);
        self.reinterpret(self.type_of(value), at);
    }

    /// Sets `value` from the stack, where it has the type `at`. The result has
    /// to fit in `value`.
    fn set_from(&mut self, at: ValueType, value: ValueId) {
        self.reinterpret(at, self.type_of(value));
        self.set(value);
    }

    /// Converts the value on the stack from one type to another. A 32-bit value
    /// is extended with zeros, and a wider one is cut to its low word. A
    /// conversion between `f64` and `i64` keeps the bits.
    fn reinterpret(&mut self, from: ValueType, to: ValueType) {
        let mut from = from;
        if from == ValueType::F64 && to != ValueType::F64 {
            self.body.byte(I64_REINTERPRET_F64);
            from = ValueType::I64;
        }
        match (from, to) {
            (ValueType::I32, ValueType::I64) => self.body.byte(I64_EXTEND_I32_U),
            (ValueType::I64, ValueType::I32) => self.body.byte(I32_WRAP_I64),
            (ValueType::I32, ValueType::F64) => {
                self.body.byte(I64_EXTEND_I32_U);
                self.body.byte(F64_REINTERPRET_I64);
            }
            (ValueType::I64, ValueType::F64) => self.body.byte(F64_REINTERPRET_I64),
            _ => {}
        }
    }

    fn push(&mut self, value: ValueId) {
        let index = match self.plan.source[value.index()] {
            Source::Const(number) => return self.constant(self.type_of(value), number),
            Source::Addr(data) => {
                let address = self.address(data);
                return self.constant_i32(address.cast_signed());
            }
            Source::Local(index) => index,
            Source::Wide(local) => self.frame.words + local,
            Source::Double(local) => self.frame.words + self.frame.wides + local,
        };
        // The last instruction set this same local. That `local.set` becomes a
        // `local.tee`, which leaves the value on the stack, or is removed.
        if let Some(set) = self.last_set
            && set.end == self.body.len()
            && set.local == index
        {
            self.last_set = None;
            self.kept.push(set);
            return;
        }
        tally(&mut self.reads, index);
        self.body.byte(LOCAL_GET);
        self.body.uleb(index);
    }

    fn set(&mut self, value: ValueId) {
        let index = match self.plan.source[value.index()] {
            Source::Local(index) => index,
            Source::Wide(local) => self.frame.words + local,
            Source::Double(local) => self.frame.words + self.frame.wides + local,
            Source::Const(_) | Source::Addr(_) => panic!("a computed value needs a local"),
        };
        let start = self.body.len();
        tally(&mut self.sets, index);
        self.body.byte(LOCAL_SET);
        self.body.uleb(index);
        self.last_set = Some(LocalSet {
            start,
            end: self.body.len(),
            local: index,
        });
    }

    /// Writes the instructions that come before the body's own.
    fn begin_body(&mut self) {
        if self.role == FunctionRole::Entry {
            if let Some(cell) = self.arguments {
                self.keep_strings(Strings::Arguments, cell);
            }
            if let Some(cell) = self.environment {
                self.keep_strings(Strings::Environment, cell);
            }
        }
        if let Some(slots) = self.frame.slots {
            self.enter_frame(slots);
        }
    }

    /// Moves the stack pointer down to make room for the body's slots, or calls
    /// `deep` if there is too little room.
    fn enter_frame(&mut self, Slots { base, bytes }: Slots) {
        let stack = self.stack.expect("a stack where a body has slots");
        self.body.byte(GLOBAL_GET);
        self.body.uleb(STACK_POINTER);
        self.constant_i32((stack.start + bytes).cast_signed());
        self.body.byte(I32_LT_U);
        self.body.byte(IF);
        self.body.byte(EMPTY);
        self.call(stack.deep);
        self.body.byte(END);
        self.body.byte(GLOBAL_GET);
        self.body.uleb(STACK_POINTER);
        self.constant_i32(bytes.cast_signed());
        self.body.byte(I32_SUB);
        tally(&mut self.sets, base);
        tally(&mut self.reads, base);
        self.body.byte(LOCAL_TEE);
        self.body.uleb(base);
        self.body.byte(GLOBAL_SET);
        self.body.uleb(STACK_POINTER);
    }

    /// Moves the stack pointer back up over the body's slots. Every return and
    /// `return_call` does this first. Code that ends the program doesn't need
    /// to.
    fn leave_frame(&mut self) {
        let Some(Slots { bytes, .. }) = self.frame.slots else {
            return;
        };
        self.frame_base();
        self.constant_i32(bytes.cast_signed());
        self.body.byte(I32_ADD);
        self.body.byte(GLOBAL_SET);
        self.body.uleb(STACK_POINTER);
    }

    /// Pushes the address of the body's first slot.
    fn frame_base(&mut self) {
        let Slots { base, .. } = self.frame.slots.expect("a body with slots");
        tally(&mut self.reads, base);
        self.body.byte(LOCAL_GET);
        self.body.uleb(base);
    }

    fn ret(&mut self) {
        self.body.byte(RETURN);
        self.returned = Some(self.body.len());
    }

    /// Ends the body, after replacing each set that was followed directly by a
    /// read of the same local.
    ///
    /// Bytes can be removed safely, because a Wasm branch names an enclosing
    /// block and doesn't contain an offset.
    fn finish_body(&mut self) -> FinishedBody {
        let mut code = std::mem::take(&mut self.body).finish();
        for LocalSet { start, end, local } in self.kept.drain(..).rev() {
            let at = usize::try_from(local).expect("a local index fits");
            if self.reads.get(at).copied().unwrap_or(0) == 0 {
                code.drain(start..end);
                self.sets[at] -= 1;
            } else {
                code[start] = LOCAL_TEE;
            }
        }
        let named = (0..self.reads.len().max(self.sets.len()))
            .rev()
            .find(|&at| {
                self.reads.get(at).copied().unwrap_or(0) > 0
                    || self.sets.get(at).copied().unwrap_or(0) > 0
            })
            .map_or(0, |at| len32(at + 1));
        // If there are `i64` or `f64` locals, all planned `i32` locals must
        // exist, because the others are numbered after them.
        let named = if self.frame.wides + self.frame.doubles > 0 {
            self.frame.words
        } else {
            named
        };
        self.reads.clear();
        self.sets.clear();
        self.last_set = None;
        self.returned = None;
        FinishedBody { code, named }
    }

    fn store(&mut self, address: u32, value: ValueId) {
        self.constant_i32(address.cast_signed());
        self.push(value);
        self.body.byte(I32_STORE);
        self.body.uleb(2); // Four-byte alignment, as a power of two.
        self.body.uleb(0);
    }

    fn known(&self, value: ValueId) -> Option<u32> {
        match self.plan.source[value.index()] {
            Source::Const(value) => {
                Some(u32::try_from(value).expect("the value must fit in a target word"))
            }
            Source::Addr(data) => Some(self.address(data)),
            Source::Local(_) | Source::Wide(_) | Source::Double(_) => None,
        }
    }

    /// Returns the address of a datum. Constants and globals are both in
    /// writable memory, and only their start differs.
    fn address(&self, data: DataId) -> u32 {
        let span = self.program.datum(data);
        let base = match span.origin {
            Origin::Data => self.data_start,
            Origin::Globals => self.data_start + self.globals_offset(),
        };
        base + span.start
    }

    /// Returns the offset of the globals from the data's start. It's aligned to
    /// a word if the globals may contain a natural's object.
    fn globals_offset(&self) -> u32 {
        let data = len32(self.program.data().len());
        if self.program.globals().is_empty() || !self.program.has_runtime_objects() {
            data
        } else {
            data.next_multiple_of(ALIGN)
        }
    }

    /// Counts the bits of a value that is at most a word wide.
    fn bit_count(&mut self, count: barb::BitCount, value: ValueId, result: ValueId) {
        self.push(value);
        let narrower = count.bits < WORD_BITS;
        match count.count {
            barb::Count::Ones => self.body.byte(I32_POPCNT),
            barb::Count::TrailingZeros => {
                if narrower {
                    self.constant_i32(1 << count.bits);
                    self.body.byte(I32_OR);
                }
                self.body.byte(I32_CTZ);
            }
            barb::Count::LeadingZeros => {
                self.body.byte(I32_CLZ);
                if narrower {
                    self.constant_i32(i32::from(WORD_BITS - count.bits));
                    self.body.byte(I32_SUB);
                }
            }
        }
        self.set(result);
    }

    fn constant_i32(&mut self, value: i32) {
        self.body.byte(I32_CONST);
        self.body.sleb(value);
    }

    /// Pushes a constant of type `at`. An `i32` gets the number's low word.
    fn constant(&mut self, at: ValueType, number: u64) {
        match at {
            ValueType::I32 => {
                let low = u32::try_from(number & 0xFFFF_FFFF).expect("a low word");
                self.constant_i32(low.cast_signed());
            }
            ValueType::I64 => {
                self.body.byte(I64_CONST);
                self.body.sleb64(number.cast_signed());
            }
            ValueType::F64 => {
                self.body.byte(F64_CONST);
                self.body.le64(number);
            }
        }
    }

    fn import(&self, name: &str) -> Option<u32> {
        let index = self.imports.iter().position(|&each| each == name)?;
        Some(len32(index))
    }

    fn push_args(&mut self, function: FunctionId, args: &[ValueId]) {
        let program = self.program;
        let params = program.signature(program.function(function).params);
        for (&arg, &class) in args.iter().zip(params) {
            self.push_as(arg, ValueType::of(class));
        }
    }

    /// Returns the function's index in the module, where the imports come
    /// first.
    fn function_index(&self, function: FunctionId) -> u32 {
        let frame = self.plan.functions[function.index()].expect("an internal callee");
        len32(self.imports.len()) + frame.index
    }

    fn call(&mut self, function: u32) {
        self.body.byte(CALL);
        self.body.uleb(function);
    }

    /// Writes a `br` to `label`, which is the depth at which the block was
    /// opened. Wasm counts from the innermost block outwards.
    fn branch(&mut self, label: usize) {
        self.body.byte(BR);
        self.body.uleb(len32(self.depth - 1 - label));
    }

    const fn open(&mut self) {
        self.depth += 1;
    }

    fn close(&mut self) {
        self.depth -= 1;
        self.body.byte(END);
    }
}

/// One call that moves bytes. If `place` is present, it's an offset in the
/// file. Otherwise the descriptor's position is used.
struct Transfer {
    descriptor: ValueId,
    base: ValueId,
    length: ValueId,
    place: Option<ValueId>,
}

/// A call of a system routine. The routines in [`system`] are written with
/// these methods, which use the operands and results of the call.
pub(crate) struct Site<'s, 'a> {
    lowering: &'s mut Lowering<'a>,
    operands: &'s [ValueId],
    results: &'s [ValueId],
    position: Position,
}

impl Site<'_, '_> {
    const fn result(&self) -> ValueId {
        self.results[0]
    }

    /// Moves bytes with `import`, which is `fd_write` or `fd_read`.
    pub(crate) fn stream(&mut self, import: &str) {
        let &[descriptor, base, length] = self.operands else {
            panic!("a transfer is passed a descriptor, an address and a length");
        };
        self.transfer(import, None, [descriptor, base, length]);
    }

    /// Reads from the offset in the second operand.
    pub(crate) fn read_at(&mut self) {
        let &[descriptor, place, base, length] = self.operands else {
            panic!("a read at a place is passed the place, then the room");
        };
        self.transfer("fd_pread", Some(place), [descriptor, base, length]);
    }

    /// Writes to the offset in the last operand.
    pub(crate) fn write_at(&mut self) {
        let &[descriptor, base, length, place] = self.operands else {
            panic!("a write at a place is passed the bytes, then the place");
        };
        self.transfer("fd_pwrite", Some(place), [descriptor, base, length]);
    }

    fn transfer(
        &mut self,
        import: &str,
        place: Option<ValueId>,
        [descriptor, base, length]: [ValueId; 3],
    ) {
        let transfer = Transfer {
            descriptor,
            base,
            length,
            place,
        };
        let result = self.result();
        self.lowering.stream(import, &transfer, result);
    }

    pub(crate) fn write_pieces(&mut self) {
        let result = self.result();
        self.lowering.write_pieces(self.operands, result);
    }

    pub(crate) fn size(&mut self) {
        let result = self.result();
        self.lowering.size(self.operands[0], result);
    }

    pub(crate) fn open(&mut self) {
        let result = self.result();
        self.lowering.open_at(self.operands, result);
    }

    pub(crate) fn rename(&mut self) {
        let result = self.result();
        self.lowering
            .change_paths("path_rename", self.operands, result);
    }

    pub(crate) fn remove(&mut self) {
        let result = self.result();
        self.lowering
            .change_paths("path_unlink_file", self.operands, result);
    }

    pub(crate) fn close(&mut self) {
        let result = self.result();
        self.lowering.finish("fd_close", self.operands[0], result);
    }

    pub(crate) fn sync(&mut self) {
        let result = self.result();
        self.lowering.finish("fd_sync", self.operands[0], result);
    }

    pub(crate) fn random(&mut self) {
        let result = self.result();
        self.lowering.random(self.operands, result);
    }

    pub(crate) fn clock(&mut self) {
        self.lowering.clock(self.operands[0], self.results);
    }

    pub(crate) fn sleep(&mut self) {
        let result = self.result();
        self.lowering.sleep(self.operands, result);
    }

    pub(crate) fn exit(&mut self) {
        self.lowering.exit(self.operands[0], self.position);
    }

    pub(crate) fn string_count(&mut self, strings: Strings) {
        let result = self.result();
        self.lowering.string_count(strings, result);
    }

    /// Returns one byte of a string, given the string's index and the byte's.
    /// The program saved the addresses of the strings as it started.
    pub(crate) fn string_byte(&mut self, strings: Strings) {
        let [string, place] = [self.operands[0], self.operands[1]];
        let result = self.result();
        let lowering = &mut *self.lowering;
        let cell = match strings {
            Strings::Arguments => lowering.arguments,
            Strings::Environment => lowering.environment,
        };
        let cell = cell.expect("the plan has a cell for them");
        lowering.constant_i32(cell);
        lowering.access(Width::Word, Offset::Bytes(0), LOADS);
        lowering.push_as(string, ValueType::I32);
        lowering.constant_i32(2);
        lowering.body.byte(I32_SHL);
        lowering.body.byte(I32_ADD);
        lowering.access(Width::Word, Offset::Bytes(0), LOADS);
        lowering.push_as(place, ValueType::I32);
        lowering.body.byte(I32_ADD);
        lowering.access(Width::Byte, Offset::Bytes(0), LOADS);
        lowering.set_from(ValueType::I32, result);
    }

    /// Returns the address of new memory, with the size in the first operand.
    pub(crate) fn grow(&mut self) {
        let result = self.result();
        let lowering = &mut *self.lowering;
        lowering.push(self.operands[0]);
        lowering.grow_memory();
        lowering.set(result);
    }

    pub(crate) fn float(&mut self, float: WideFloat) {
        self.lowering.wide_float(float, self.operands, self.results);
    }
}

/// Splits `bytes` into the segments that write it at `offset`. Linear memory
/// starts as zeros, so a run of zeros longer than a segment's header is left
/// out.
fn written_runs(bytes: &[u8], offset: u32) -> Vec<Segment> {
    const HEADER: usize = 8;
    let mut runs: Vec<Segment> = Vec::new();
    let mut zeros = 0;
    for (at, &byte) in bytes.iter().enumerate() {
        if byte == 0 {
            zeros += 1;
            continue;
        }
        match runs.last_mut() {
            Some(run) if zeros <= HEADER => {
                run.bytes.resize(run.bytes.len() + zeros, 0);
                run.bytes.push(byte);
            }
            _ => runs.push(Segment {
                offset: offset + len32(at),
                bytes: vec![byte],
            }),
        }
        zeros = 0;
    }
    runs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(build: impl FnOnce(&mut faun_machine::ir::Builder)) -> Program {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| build(b));
        faun_machine::ir::validate(&program).unwrap();
        program
    }

    #[test]
    fn hello_world_needs_no_exit_call() {
        let code = lower(&faun_machine::programs::hello_world());
        assert_eq!(code.imports, ["fd_write"], "no proc_exit");
        assert_eq!(code.bodies[0].locals, 0, "constants need no locals");

        #[rustfmt::skip]
        let expected: &[u8] = &[
            0x41, 0x01, // i32.const 1   (stdout)
            0x41, 0x08, // i32.const 8   (the one ciovec)
            0x41, 0x01, // i32.const 1   (vector count)
            0x41, 0x00, // i32.const 0   (where the byte count goes)
            0x10, 0x00, // call 0        (fd_write)
            0x1A,       // drop
        ];
        assert_eq!(code.bodies[0].code, expected);
    }

    #[test]
    fn iovec_points_at_message() {
        let code = lower(&faun_machine::programs::hello_world());
        assert_eq!(code.data[0].offset, IOVECS);
        // The base, 16, is the first byte past the vector. The length is 14.
        assert_eq!(code.data[0].bytes, [16, 0, 0, 0, 14]);
        assert_eq!(code.data[1].bytes, b"Hello, World!\n");
    }

    #[test]
    fn leaves_zeros_after_the_globals_to_memory() {
        let program = faun_machine::programs::branches_on_a_flag_it_read();
        let code = lower(&program);
        let [globals] = code.data.as_slice() else {
            panic!("one segment, for the flag");
        };
        assert_eq!(globals.bytes, [1]);
        assert_eq!(code.memory_end, globals.offset + 8);
    }

    #[test]
    fn writes_runs_apart_only_across_more_zeros_than_a_header() {
        let close = [1, 0, 0, 0, 0, 0, 0, 0, 0, 2];
        let far = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0];
        let segments = |bytes: &[u8]| -> Vec<(u32, Vec<u8>)> {
            let runs = written_runs(bytes, 100).into_iter();
            runs.map(|run| (run.offset, run.bytes)).collect()
        };
        assert_eq!(segments(&close), [(100, close.to_vec())]);
        assert_eq!(segments(&far), [(100, vec![1]), (110, vec![2])]);
        assert_eq!(segments(&[0, 0]), []);
    }

    #[test]
    fn nonzero_exit_calls_proc_exit() {
        let program = entry(|b| {
            let status = b.constant(Class::Word, 3);
            b.ret(&[status]);
        });
        let code = lower(&program);
        assert_eq!(code.imports, ["proc_exit"]);
        // `proc_exit` is the only import, so it is function zero.
        assert_eq!(code.bodies[0].code, [0x41, 0x03, 0x10, 0x00]);
    }

    #[test]
    fn zero_exit_ends_entry_without_call() {
        let (mut program, main) = Program::new("main");
        let exit = faun_machine::platform::Routines::builtin().declare(&mut program, "exit!");
        program.define(main, |b, _| {
            let status = b.constant(Class::Word, 0);
            b.call(exit, &[status]);
        });

        let code = lower(&program);
        assert!(code.imports.is_empty(), "{:?}", code.imports);
        assert_eq!(code.bodies[0].code, []);
    }

    /// Outside the entry, a return doesn't end the program, so the status has
    /// to go to `proc_exit`.
    #[test]
    fn zero_exit_outside_entry_calls_proc_exit() {
        let (mut program, main) = Program::new("main");
        let exit = faun_machine::platform::Routines::builtin().declare(&mut program, "exit!");
        let leave = program.declare_never("leave", &[]);
        program.define(leave, |b, _| {
            let status = b.constant(Class::Word, 0);
            b.call(exit, &[status]);
        });
        program.define(main, |b, _| {
            b.call(leave, &[]);
        });
        faun_machine::ir::validate(&program).unwrap();

        let code = lower(&program);
        assert_eq!(code.imports, ["proc_exit"]);
    }

    /// If `x << 7` is computed with 64 bits, adding its low and high words
    /// gives `x` rotated by seven. A shift down by 31 doesn't give the high
    /// word.
    #[test]
    fn rotates_word_shifted_at_64_bits() {
        let rotated = |high_shift: u16| {
            let program = entry(|b| {
                let word = b.constant(Class::fixed(32), 0x8000_0001);
                let up = b.shift(Class::fixed(64), Direction::Up, word, 7);
                let low = b.convert(Class::fixed(32), up);
                let down = b.shift(Class::fixed(64), Direction::Down, up, high_shift);
                let high = b.convert(Class::fixed(32), down);
                let sum = b.binary(Binary::Add, low, high);
                let byte = b.convert(Class::fixed(8), sum);
                b.ret(&[byte]);
            });
            let body = lower(&program).bodies[0].code.clone();
            // i32.const 7, i32.rotl
            body.windows(3).any(|w| w == [0x41, 0x07, I32_ROTL])
        };
        assert!(rotated(32));
        assert!(!rotated(31));
    }

    #[test]
    fn loop_lowers_to_loop_inside_block() {
        let program = entry(|b| {
            let start = b.constant(Class::Word, 1);
            b.loop_(&[start], &[], |b, params| {
                let zero = b.constant(Class::Word, 0);
                let done = b.compare(Relation::Equal, params[0], zero);
                b.if_(
                    done,
                    &[],
                    |b| b.break_(&[]),
                    |b| {
                        let one = b.constant(Class::Word, 1);
                        let next = b.binary(Binary::Sub, params[0], one);
                        b.continue_(&[next]);
                    },
                );
            });
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });

        let body = lower(&program).bodies[0].code.clone();
        assert!(body.starts_with(&[
            0x41, 0x01, // i32.const 1
            0x21, 0x00, // local.set 0   (the loop parameter)
            0x02, 0x40, // block
            0x03, 0x40, // loop
        ]));
        // Both branches are inside the `if`, so label 0 is the `if` itself.
        // `br 1` repeats the loop and `br 2` exits the block.
        assert!(body.windows(2).any(|w| w == [0x0C, 0x01]), "continue");
        assert!(body.windows(2).any(|w| w == [0x0C, 0x02]), "break");
    }
}
