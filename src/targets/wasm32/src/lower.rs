//! Lowers machine IR to a WebAssembly module for WASI. Enter through `lower`.
//!
//! Wasm already has `if` and `loop`, so nothing is reconstructed. A word is
//! an `i32`, and a number wider than a word is held whole in an `i64`.
//!
//! - A transfer pushes every source before it sets any destination, so
//!   wasm's operand stack performs the parallel move.
//! - Returning from `_start` already exits with zero. A program that only
//!   ever exits with zero imports nothing, and the imports would be most of
//!   a small module.

use super::system;
use super::{Body, CALL, Code, DROP, END, F64, I32, I32_CONST, I64, Segment};
use crate::WORD_BITS;
use barb::float::{Float, Format, Operation};
use faun_machine::ir::block::{Block, BlockKind};
use faun_machine::ir::word_rotates::{self as rotates, Rotate};
use faun_machine::ir::{
    Binary, Class, DataId, Direction, Exit, FrameLayout, FunctionId, Offset, Op, Origin, Program,
    Range, RegionId, Relation, Returns, Terminator, ValueId, Width,
};
use faun_machine::platform::WideFloat;
use faun_machine::targets::bytes::{Bytes, len32};
use faun_machine::targets::find_routine;

/// The first directory the runner passes, which is where the program runs.
const PREOPENED: i32 = 3;
const SYMLINK_FOLLOW: i32 = 1;

/// Linear memory holds, in order: the cell that `fd_write` or `fd_read`
/// reports its byte count into, argument scratch, four-byte aligned WASI
/// vectors, and program data.
const NWRITTEN: i32 = 0;
/// The second result of `args_sizes_get` or `environ_sizes_get` goes in the cell beside it. Neither
/// cell is live while the call that writes the other runs.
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

/// A sleep's scratch holds WASI's `subscription`, the `event` returned for
/// it, and the count of events, rounded to eight bytes.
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
/// From the tail call proposal, part of WebAssembly 3.0.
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
/// The prefix of `memory.copy` and `memory.fill`, WebAssembly 2.0's bulk
/// memory instructions, followed by each one's number.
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
/// The global that holds where the stack of frame slots ends.
const STACK_POINTER: u32 = 0;

/// The bytes of linear memory frame slots may take, below the stack's top.
/// Only the pages written count, and a frame's slots are far smaller than
/// what the engine's own stack keeps for a call, so recursion runs out of
/// that stack first, and this one only where most of a frame is slots.
const STACK_BYTES: u32 = 1 << 20;

const fn float_opcode(float: Float) -> u8 {
    let binary32 = match float.operation {
        Operation::Sqrt => 0x91,
        Operation::Add => 0x92,
        Operation::Sub => 0x93,
        Operation::Mul => 0x94,
        Operation::Div => 0x95,
        // Core wasm has no fused multiply-add, and relaxed SIMD's may round
        // twice, so the target leaves `fma` and a product's error to their
        // definitions.
        Operation::Fma | Operation::ProductError | Operation::MulSub => {
            panic!("wasm32 computes a fused operation by its definition")
        }
        Operation::Integral(_) => {
            panic!("this target says it rounds no float to an integer itself")
        }
    };
    match float.format {
        Format::Binary32 => binary32,
        // Each binary64 opcode is fourteen past its binary32 one.
        Format::Binary64 => binary32 + 14,
    }
}

fn bits(class: Class) -> u16 {
    class.bits(WORD_BITS)
}

/// Every bit of a value, whichever type holds it.
const ALL_BITS: u16 = 64;

/// The type of local holding a value of a class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ValueType {
    I32,
    I64,
    /// A binary64 pattern only float routines read.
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

    /// The instruction of this type for an `i32` one: the specification
    /// numbers each `i64` comparison eleven after its `i32` one, and each
    /// `i64` count or arithmetic instruction eighteen after.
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
    /// The body's `i64` local `local`, numbered after every `i32` local.
    Wide(u32),
    /// The body's `f64` local `local`, numbered after every `i64` local.
    Double(u32),
}

#[expect(
    clippy::too_many_lines,
    reason = "memory scratch and import indices must be planned before bodies"
)]
pub(crate) fn lower(program: &Program) -> Code {
    let is_bounded = faun_machine::ir::conversions_taking_nothing(program);
    let bits_read = low_bits_read(program, &is_bounded);
    let plan = Plan::new(program, &bits_read);

    let mut data_start = IOVECS + IOVEC_LEN * len32(plan.iovec_count);
    // WASI reads and writes a sleep's subscription, event and count of
    // events eight-byte aligned.
    let sleep_scratch = plan.required_imports.contains(&"poll_oneoff").then(|| {
        let at = data_start.next_multiple_of(8);
        data_start = at + SLEEP_SCRATCH;
        at
    });

    // WASI writes a `filestat` only eight-byte aligned.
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
        is_bounded,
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

    // The set of imports decides their indices, so it must be settled before
    // anything calls an import.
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
        // WASI will not run a module that imports anything and exports no
        // memory, even when no import reads memory.
        has_memory: !state.imports.is_empty() || state.stack.is_some(),
        entry: state.entry.index(),
        imports: state.imports,
        bodies,
    }
}

/// A number wider than a word is held in an `i64` where more than its low
/// word is read, in an `f64` where only float routines read it, and
/// otherwise in an `i32`.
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

/// Which values only float routines read, each a binary64 pattern a float
/// instruction can take from an `f64` local as it stands.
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

/// The bits a value of `class` can have set where it is first written.
fn stored(class: Class) -> u16 {
    if class == Class::Natural {
        WORD_BITS
    } else {
        bits(class)
    }
}

/// Every transfer reads every bit, because a comparison sees bits that a
/// conversion would have removed. Every reader comes after what it reads,
/// except a loop's transfer, so one backward pass sees all the others.
fn low_bits_read(program: &Program, is_bounded: &[bool]) -> Vec<u16> {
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
            low_bits_of_operands(program, is_bounded, op, results, result_bits_read)
        {
            let read = &mut low[value.index()];
            *read = (*read).max(bits);
        }
    }
    low
}

fn low_bits_of_operands(
    program: &Program,
    is_bounded: &[bool],
    op: &Op,
    results: &[ValueId],
    result_bits_read: u16,
) -> Vec<OperandRead> {
    let read = |value, bits| OperandRead { value, bits };
    match *op {
        // A conversion that keeps its value as it is passes on what is read
        // of it: it reads the bits above what it keeps too.
        Op::Convert { value } => {
            let kept = bits(program.class(results[0]));
            let narrows = !is_bounded[results[0].index()] && kept < stored(program.class(value));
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
    /// An index among emitted bodies, which external functions do not occupy.
    index: u32,
    /// Present where the body has frame slots.
    slots: Option<Slots>,
    /// How many `i32` locals the body was planned, its parameters among them.
    words: u32,
    /// How many `i64` locals follow them, and how many `f64` locals follow
    /// those.
    wides: u32,
    doubles: u32,
}

/// A body's frame slots: the `i32` local that holds where they begin, and
/// how many bytes the stack moves down to make room for them.
#[derive(Clone, Copy)]
struct Slots {
    base: u32,
    bytes: u32,
}

/// The region of memory below `start` holds no frame slots. Running out of
/// it calls `deep`, which calls itself until the engine's stack runs out:
/// a deep stack ends the program as it does where it holds no slot.
#[derive(Clone, Copy)]
struct Stack {
    start: u32,
    deep: u32,
}

struct Plan {
    source: Vec<Source>,
    /// By function.
    layouts: Vec<FrameLayout>,
    /// See [`local_types`].
    types: Vec<ValueType>,
    locals: u32,
    wides: u32,
    doubles: u32,
    iovec_count: usize,
    required_imports: Vec<&'static str>,
    functions: Vec<Option<Frame>>,
}

impl Plan {
    /// Local numbering restarts in each body, with parameters first.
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
        // Parameters are the first locals, whatever their types.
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

    /// What `routine` needs before any body is lowered: the imports it
    /// calls, and a vector of its own where it writes one.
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
    /// Of the body being written.
    function: FunctionId,
    frame: Frame,
    /// Present where a body has frame slots.
    stack: Option<Stack>,
    plan: Plan,
    body: Bytes,
    /// Absent where a call's contents were not known.
    iovecs: Vec<Option<Iovec>>,
    /// Present only where the program sleeps.
    sleep_scratch: Option<u32>,
    filestat_scratch: Option<u32>,
    /// The cell holding where the arguments' addresses are.
    arguments: Option<i32>,
    /// The same for the environment's entries.
    environment: Option<i32>,
    next_iovec: usize,
    depth: usize,
    open_ifs: Vec<OpenIf>,
    loops: Vec<LoopFrame>,
    imports: Vec<&'static str>,
    is_bounded: Vec<bool>,
    /// A read straight after this set can keep the value it set.
    last_set: Option<LocalSet>,
    kept: Vec<LocalSet>,
    reads: Vec<u32>,
    sets: Vec<u32>,
    /// Nothing after this position is reached.
    returned: Option<usize>,
    /// What the body being written returns.
    result_types: Vec<ValueType>,
    is_read: Vec<bool>,
    rotates: rotates::Plan,
    bits_read: Vec<u16>,
    /// The bits above this count are zero.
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

    /// Exiting `_start` with zero is a `return`, which costs one byte.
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

    /// `_start` returns nothing, whatever the signature of the entry says.
    /// WASI takes the exit status through `proc_exit`.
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
            // Wasm does not infer that both branches return, or that a
            // void host import never returns.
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
            // A call whose arguments were not constant fills its own vector.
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
                    // Preparation passes only distances below the width.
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
            // A result held as an `f64` for the float routines that read it
            // is narrowed as the `i64` it is the bits of.
            Op::Convert { value } => {
                let at = self.widest(&results[..1]);
                self.push_as(*value, at);
                let kept = bits(self.program.class(results[0]));
                if kept < self.stored_bits[value.index()]
                    && !self.is_bounded[results[0].index()]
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

    /// WebAssembly traps on a zero divisor. The machine IR's operations are
    /// total.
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
            // The `end` that closes the if is the branch.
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
            // A WASI command has no result of its own.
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

    /// A callee that never returns, from a caller that returns something,
    /// is called: `return_call` requires the callee to return what the
    /// caller does, and such a call happens once, so it holds one frame.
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

    /// Exiting `_start` with zero is the same as returning from it. A return
    /// at the end of a body would repeat the `end` that the body ends with.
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

    /// Leaves how many of the strings there are in [`COUNT`], and how many
    /// bytes they take in the cell beside it.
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

    /// Has the strings written to new memory, their addresses first, and
    /// keeps where that is in `cell`.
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

    /// `memory.copy` copies as if through a buffer, so a run moved within
    /// itself is copied whichever way it overlaps.
    fn block(&mut self, block: Block, operands: &[ValueId]) {
        let &[first, second, third] = operands else {
            unreachable!("a block operation takes three operands");
        };
        let (operands, instruction) = match block.kind {
            BlockKind::Copy(_) => ([second, first, third], MEMORY_COPY),
            BlockKind::Fill => ([first, third, second], MEMORY_FILL),
            BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) => {
                unreachable!("preparation writes out comparisons and searches")
            }
        };
        for operand in operands {
            self.push_as(operand, ValueType::I32);
        }
        self.body.byte(BULK);
        self.body.uleb(instruction);
        // A copy names the memory it writes and the one it reads.
        if matches!(block.kind, BlockKind::Copy(_)) {
            self.body.uleb(0);
        }
        self.body.uleb(0);
    }

    /// Turns a number of bytes on the stack into the address of that many more.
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

    /// WebAssembly encodes the alignment as a power of two.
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

    /// A 64-bit number at four-byte alignment, as a field is laid out.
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
            // Not above is true of an unordered pair, as greater is not.
            WideFloat::NotAbove => {
                self.body.byte(F64_GT);
                self.body.byte(I32_EQZ);
                self.set(results[0]);
            }
        }
    }

    /// The result is how many bytes moved, or `-errno`, as a kernel would
    /// return.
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

    /// The pieces' address and length pairs are already the `ciovec`s
    /// `fd_write` reads.
    fn write_pieces(&mut self, args: &[ValueId], result: ValueId) {
        self.push(args[0]);
        self.push(args[1]);
        self.push(args[2]);
        self.constant_i32(NWRITTEN);
        let call = self.import("fd_write").expect("a write imports fd_write");
        self.call(call);
        self.set_result_from_errno(result);
    }

    /// The size `fd_filestat_get` says, or `-errno`, in 64 bits, as a file
    /// may be larger than memory.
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

    /// The flags contain `path_open`'s open flags in their low byte and its
    /// descriptor flags above that.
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

    /// Calls `import` with each path, as its address and length after the
    /// directory it is beneath. WASI returns zero for no error.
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

    /// WASI fills every byte requested or returns an errno.
    fn random(&mut self, args: &[ValueId], result: ValueId) {
        self.push(args[0]);
        self.push(args[1]);
        let random_get = self
            .import("random_get")
            .expect("a fill imports random_get");
        self.call(random_get);
        self.all_or_errno(args[1], result);
    }

    /// The errno a call left is zero where it filled all `room`, which is
    /// then what `result` is, and otherwise `result` is `-errno`.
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

    /// WASI writes the time only to eight aligned bytes. The cells at
    /// [`NWRITTEN`] and [`COUNT`] together are eight aligned bytes, and neither
    /// is in use while the clock is read.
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

    /// The deadline is `args[1]`. Of the one event `poll_oneoff` returns,
    /// only its arrival matters.
    fn sleep(&mut self, args: &[ValueId], result: ValueId) {
        let at = self.sleep_scratch.expect("a sleep reserves its scratch");
        // The subscription contains no user data, the clock's tag and id,
        // the deadline, a precision of zero, and the absolute flag.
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

    /// Every source is pushed before any destination is set, so the wasm
    /// operand stack does the swapping.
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

    /// The type a shift computes at, whose distance may pass 32 bits: that
    /// of the widest class, whatever bits of the result are read.
    fn widest_class(&self, values: &[ValueId]) -> ValueType {
        let classes = values.iter().map(|&value| self.program.class(value));
        classes.map(ValueType::of).max().unwrap_or(ValueType::I32)
    }

    /// The type an instruction on `values` computes at: `i64` where any is
    /// held in one, or in an `f64`.
    fn widest(&self, values: &[ValueId]) -> ValueType {
        let types = values.iter().map(|&value| match self.type_of(value) {
            ValueType::F64 => ValueType::I64,
            held => held,
        });
        types.max().unwrap_or(ValueType::I32)
    }

    /// `value` as `at`: a word read at 64 bits is zero-extended, and a wider
    /// number read at 32 bits is its low word.
    fn push_as(&mut self, value: ValueId, at: ValueType) {
        if let Source::Const(number) = self.plan.source[value.index()] {
            return self.constant(at, number);
        }
        self.push(value);
        self.reinterpret(self.type_of(value), at);
    }

    /// Set `value` from what an instruction computed at `at`, which fits it.
    fn set_from(&mut self, at: ValueType, value: ValueId) {
        self.reinterpret(at, self.type_of(value));
        self.set(value);
    }

    /// The value on the stack, of type `from`, as `to`: a word read at 64
    /// bits is zero-extended, a wider number read at 32 bits is its low
    /// word, and a pattern is the same bits.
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
        // The value set by the instruction just written would still be on
        // the stack if the set had left it there.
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

    /// What a body does before its own instructions.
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

    /// Moves the stack down past the body's slots, where the stack has room.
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

    /// Moves the stack back up past the body's slots. Every way out of a
    /// body that has them but the program's end takes this path: a return,
    /// and a call that takes the place of one.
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

    /// Pushes where the body's slots begin.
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

    /// Wasm branches name enclosing blocks rather than offsets, so removing
    /// bytes moves nothing that any instruction points at.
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
        // The `i64` locals are numbered after every planned `i32` one.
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

    /// Both regions are writable here, so they differ only in where they
    /// begin.
    fn address(&self, data: DataId) -> u32 {
        let span = self.program.datum(data);
        let base = match span.origin {
            Origin::Data => self.data_start,
            Origin::Globals => self.data_start + self.globals_offset(),
        };
        base + span.start
    }

    /// The globals begin on a word boundary where they may contain a
    /// natural's object.
    fn globals_offset(&self) -> u32 {
        let data = len32(self.program.data().len());
        if self.program.globals().is_empty() || !self.program.has_runtime_objects() {
            data
        } else {
            data.next_multiple_of(ALIGN)
        }
    }

    /// The value's width is the whole word or less.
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

    /// `number` at `at`: at 32 bits, its low word.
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

    /// Imports come first among the functions a call can name.
    fn function_index(&self, function: FunctionId) -> u32 {
        let frame = self.plan.functions[function.index()].expect("an internal callee");
        len32(self.imports.len()) + frame.index
    }

    fn call(&mut self, function: u32) {
        self.body.byte(CALL);
        self.body.uleb(function);
    }

    /// `br` counts labels outwards from the innermost, which is why the
    /// depth a label was opened at is what gets remembered.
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

/// The bytes a routine moves through one vector, where the descriptor's
/// position is or at a place in the file.
struct Transfer {
    descriptor: ValueId,
    base: ValueId,
    length: ValueId,
    place: Option<ValueId>,
}

/// A call of a system routine, which its body in [`system`] performs with
/// the operations here, each on the call's operands and results.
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

    /// Moves bytes through one vector of the routine's own, by `import`:
    /// `fd_write` or `fd_read`.
    pub(crate) fn stream(&mut self, import: &str) {
        let &[descriptor, base, length] = self.operands else {
            panic!("a transfer is passed a descriptor, an address and a length");
        };
        self.transfer(import, None, [descriptor, base, length]);
    }

    /// Reads at the place of the second operand.
    pub(crate) fn read_at(&mut self) {
        let &[descriptor, place, base, length] = self.operands else {
            panic!("a read at a place is passed the place, then the room");
        };
        self.transfer("fd_pread", Some(place), [descriptor, base, length]);
    }

    /// Writes at the place of the last operand.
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

    /// Writes pieces that are already the vectors `fd_write` reads.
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

    /// Ends the program with the first operand as its status.
    pub(crate) fn exit(&mut self) {
        self.lowering.exit(self.operands[0], self.position);
    }

    pub(crate) fn string_count(&mut self, strings: Strings) {
        let result = self.result();
        self.lowering.string_count(strings, result);
    }

    /// The result is the byte at the second operand's place in the
    /// string at the first's, whose addresses the program keeps where it
    /// asked for them as it started.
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

    /// The result is the address of as many more bytes as the first operand.
    pub(crate) fn grow(&mut self) {
        let result = self.result();
        let lowering = &mut *self.lowering;
        lowering.push(self.operands[0]);
        lowering.grow_memory();
        lowering.set(result);
    }

    /// Computes `float` with wasm's own `f64` instruction.
    pub(crate) fn float(&mut self, float: WideFloat) {
        self.lowering.wide_float(float, self.operands, self.results);
    }
}

/// Linear memory starts as zeros, so the segments that write `bytes` at
/// `offset` leave out every run of zeros longer than a segment's header.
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

    /// Outside the entry, returning does not end the program, so the exit has
    /// to be the routine.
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

    /// `x << 7` made at 64 bits, its low word added to its high word, is
    /// `x` rotated by seven; added to a word further down it is not.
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
