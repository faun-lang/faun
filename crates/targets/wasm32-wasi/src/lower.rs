//! `if` and `loop` are what wasm already has, so nothing is reconstructed.
//! A word is an `i32`; region parameters and results live in locals.
//!
//! - A transfer pushes every source before setting any destination, leaving
//!   the parallel move to wasm's operand stack.
//! - Returning from `_start` already exits zero, so inside the entry an
//!   `exit 0` is a `return`, and at the end of the body it is the `end`
//!   that is there anyway. A program that only ever leaves with nought
//!   imports nothing, which is most of a small module.

use super::{Body, CALL, Code, DROP, END, I32, I32_CONST, Segment};
use crate::WORD_BITS;
use faun_core::ir::{
    Binary, Class, DataId, Direction, Exit, FunctionId, Offset, Op, Origin, Program, Range,
    RegionId, Relation, Terminator, ValueId, Width,
};
use faun_core::targets::bytes::{Bytes, len32};

const STDIN: i32 = 0;
const STDOUT: i32 = 1;
/// The directory the runner hands over first, which is where the program
/// runs: every name a program opens is found beneath it.
const PREOPENED: i32 = 3;
/// A link a name reaches is followed, though never above the directory.
const SYMLINK_FOLLOW: i32 = 1;

/// Linear memory: the cell `fd_write`/`fd_read` reports its byte count into,
/// then argument scratch, four-byte aligned WASI vectors, then program data.
const NWRITTEN: i32 = 0;
/// Where `args_sizes_get` reports the count. The cell beside it is the one
/// `fd_write` reports into, and neither is live while the other is called,
/// so the second thing `args_sizes_get` answers goes there and is dropped.
const ARGC: i32 = 4;
const IOVECS: u32 = 8;
/// A sleep's scratch: WASI's `subscription`, the `event` it answers, and
/// the count of events, rounded to eight bytes.
const SUBSCRIPTION_BYTES: u32 = 48;
const EVENT_BYTES: u32 = 32;
const SLEEP_SCRATCH: u32 = SUBSCRIPTION_BYTES + EVENT_BYTES + 8;
/// A clock subscription's flag saying its time is absolute.
const SUBSCRIPTION_CLOCK_ABSTIME: i32 = 1;
const IOVEC_LEN: u32 = 8;

const UNREACHABLE: u8 = 0x00;
const BLOCK: u8 = 0x02;
const LOOP: u8 = 0x03;
const IF: u8 = 0x04;
const ELSE: u8 = 0x05;
const BR: u8 = 0x0C;
const RETURN: u8 = 0x0F;
const LOCAL_GET: u8 = 0x20;
const LOCAL_SET: u8 = 0x21;
const LOCAL_TEE: u8 = 0x22;
const I32_LOAD: u8 = 0x28;
const I32_LOAD8_U: u8 = 0x2D;
const I32_STORE: u8 = 0x36;
const I32_STORE8: u8 = 0x3A;
const I32_LOAD16_U: u8 = 0x2F;
const I32_STORE16: u8 = 0x3B;
/// The loads and the stores, a byte, two, and a word wide.
/// Eight bytes, the second operand to where the first says.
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
const I64_EXTEND_I32_U: u8 = 0xAD;
const MEMORY_GROW: u8 = 0x40;

/// What the globals start on, where naturals are held.
const ALIGN: u32 = 4;

/// A word on this target, in bytes, and a page as a power of two.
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

/// How wide a class is held, which for anything unfixed is a word.
fn bits(class: Class) -> u16 {
    class.bits(WORD_BITS)
}

/// One memory instruction's opcode at each width it comes in.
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
}

#[expect(
    clippy::too_many_lines,
    reason = "memory scratch and import indices must be planned before bodies"
)]
pub(crate) fn lower(program: &Program) -> Code {
    let plan = Plan::new(program);

    let after_writes = IOVECS + IOVEC_LEN * len32(plan.iovec_count);
    let read_scratch = plan.has_byte_read.then_some(ReadScratch {
        iovec: after_writes,
        byte: after_writes + IOVEC_LEN,
    });
    // Keep following words aligned, so an object in the data has an even
    // address, as a natural's must; the read buffer itself is one byte.
    let mut data_start = after_writes + read_scratch.map_or(0, |_| IOVEC_LEN + 4);
    // A sleep's subscription, event and count of events, eight-byte
    // aligned, as WASI reads and writes them.
    let sleep_scratch = plan.required_imports.contains(&"poll_oneoff").then(|| {
        let at = data_start.next_multiple_of(8);
        data_start = at + SLEEP_SCRATCH;
        at
    });

    let required_imports = plan.required_imports.clone();
    let mut state = Lowering {
        program,
        entry: program.entry(),
        role: FunctionRole::Entry,
        iovecs: vec![None; plan.iovec_count],
        read_scratch,
        sleep_scratch,
        plan,
        data_start,
        body: Bytes::default(),
        next_iovec: 0,
        depth: 0,
        open_ifs: Vec::new(),
        loops: Vec::new(),
        imports: Vec::new(),
        is_bounded: faun_core::ir::conversions_taking_nothing(program),
        last_set: None,
        kept: Vec::new(),
        reads: Vec::new(),
        sets: Vec::new(),
        returned: None,
        is_read: read_anywhere(program),
        bits_read: low_bits_read(program),
        stored_bits: stored_bits(program),
    };

    // Which imports exist decides their indices, so it has to be settled
    // before anything calls one.
    let has_byte_read = state.read_scratch.is_some();
    for import in [
        "fd_write",
        "fd_read",
        "path_open",
        "fd_close",
        "random_get",
        "clock_time_get",
        "poll_oneoff",
    ] {
        if required_imports.contains(&import) || (has_byte_read && import == "fd_read") {
            state.imports.push(import);
        }
    }
    if state.needs_proc_exit() {
        state.imports.push("proc_exit");
    }
    if program.entry_parameter(0, "argc").is_some() {
        state.imports.push("args_sizes_get");
    }
    if program.entry_parameter(1, "argv").is_some() {
        state.imports.push("args_get");
    }

    let bodies = state.bodies();

    Code {
        data: state.segments(data_start),
        // WASI refuses to run a module that imports anything and exports no
        // memory, even when nothing it imports reads one.
        has_memory: !state.imports.is_empty(),
        entry: state.entry.index(),
        imports: state.imports,
        bodies,
    }
}

/// One more for `local`, counted from nought.
fn tally(counts: &mut Vec<u32>, local: u32) {
    let at = usize::try_from(local).expect("a local index fits");
    if counts.len() <= at {
        counts.resize(at + 1, 0);
    }
    counts[at] += 1;
}

/// How many low bits each value's class stores it in.
fn stored_bits(program: &Program) -> Vec<u16> {
    let mut stored = Vec::with_capacity(program.values_count());
    for at in 0..program.values_count() {
        let class = program.class(ValueId::at(at));
        let bits = if class == Class::Natural {
            WORD_BITS
        } else {
            bits(class)
        };
        stored.push(bits);
    }
    stored
}

/// How many of each value's low bits anything reads.
///
/// A sum, difference or product, and the bitwise operations, work out
/// their low bits from their operands' low bits alone, and a conversion
/// reads no more than it keeps. Anything else reads the whole word, as
/// does every transfer: a comparison sees bits a conversion would have
/// taken off. Every reader comes after what it reads, so one pass back
/// over the instructions sees all of them, save what a loop carries
/// round, which is a transfer.
fn low_bits_read(program: &Program) -> Vec<u16> {
    let mut low = vec![0u16; program.values_count()];
    let mut ops = Vec::new();
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for region in regions_within(program, body) {
            if let Some(terminator) = program.region(region).terminator {
                for &value in program.values(terminator.values) {
                    low[value.index()] = WORD_BITS;
                }
            }
        }
        ops.extend(program.walk_within(body));
    }
    for (op, results) in ops.into_iter().rev() {
        let result_bits_read = results
            .first()
            .map_or(WORD_BITS, |result| low[result.index()]);
        for OperandRead { value, bits } in
            low_bits_of_operands(program, op, results, result_bits_read)
        {
            let read = &mut low[value.index()];
            *read = (*read).max(bits);
        }
    }
    low
}

/// How many low bits of each operand an instruction reads, where `result_bits_read`
/// of what it writes are read.
fn low_bits_of_operands(
    program: &Program,
    op: &Op,
    results: &[ValueId],
    result_bits_read: u16,
) -> Vec<OperandRead> {
    let read = |value, bits| OperandRead { value, bits };
    match *op {
        Op::Convert { value } => {
            vec![read(
                value,
                result_bits_read.min(bits(program.class(results[0]))),
            )]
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
            .map(|value| read(value, WORD_BITS))
            .collect(),
    }
}

/// How many of an operand's low bits an instruction reads.
#[derive(Clone, Copy, Debug)]
struct OperandRead {
    value: ValueId,
    bits: u16,
}

/// Whether any instruction or transfer reads each value.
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

/// A region and every region within it.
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

#[derive(Clone, Copy)]
struct Frame {
    /// Dense emitted index; external function IDs do not occupy wasm bodies.
    index: u32,
}

struct Plan {
    source: Vec<Source>,
    locals: u32,
    /// How many vectors writes and takes read through, one each.
    iovec_count: usize,
    has_byte_read: bool,
    /// The imports writing a run, taking one, opening a name and closing a
    /// descriptor are asked through, each once something asks.
    required_imports: Vec<&'static str>,
    functions: Vec<Option<Frame>>,
}

impl Plan {
    /// Locals restart per body: parameters first, then the rest. External
    /// declarations have no frame and do not consume an emitted body index.
    fn new(program: &Program) -> Self {
        let mut plan = Self {
            source: vec![Source::Local(0); program.values_count()],
            locals: 0,
            iovec_count: 0,
            has_byte_read: false,
            required_imports: Vec::new(),
            functions: Vec::new(),
        };
        let mut index = 0;
        for function in program.functions() {
            let frame = function.body().map(|body| {
                plan.locals = 0;
                plan.plan_region(program, body);
                let frame = Frame { index };
                index += 1;
                frame
            });
            plan.functions.push(frame);
        }
        plan
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive walk assigns value storage and counts platform calls"
    )]
    fn plan_region(&mut self, program: &Program, region: RegionId) {
        for &param in program.values(program.region(region).params) {
            self.give_local(param);
        }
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
            let called = match *op {
                Op::Call { function, .. } => program
                    .function(function)
                    .external()
                    .map(|symbol| program.name(symbol)),
                _ => None,
            };
            let required_import = match called {
                // A take reads through a vector of its own, so it counts as
                // one, as a write does.
                Some("write!" | "write_fd!") => {
                    self.iovec_count += 1;
                    Some("fd_write")
                }
                Some("read_fd!") => {
                    self.iovec_count += 1;
                    Some("fd_read")
                }
                Some("read_byte!") => {
                    self.has_byte_read = true;
                    None
                }
                Some("open_at!") => Some("path_open"),
                Some("fd_close!") => Some("fd_close"),
                Some("random!") => Some("random_get"),
                Some("clock_now!") => Some("clock_time_get"),
                Some("clock_sleep!") => Some("poll_oneoff"),
                _ => None,
            };
            if let Some(import) = required_import
                && !self.required_imports.contains(&import)
            {
                self.required_imports.push(import);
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
        self.source[value.index()] = Source::Local(self.locals);
        self.locals += 1;
    }
}

/// The two labels a terminator can branch to: the `loop` to continue,
/// the `block` around it to break out of.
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
    /// The final instruction of the entry's outermost region.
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

/// The span of a `local.set` in the body, and the local it sets.
#[derive(Clone, Copy, Debug)]
struct LocalSet {
    start: usize,
    end: usize,
    local: u32,
}

/// A body's code, and how many locals it names, counting from the first.
#[derive(Debug)]
struct FinishedBody {
    code: Vec<u8>,
    named: u32,
}

#[derive(Clone, Copy)]
struct ReadScratch {
    iovec: u32,
    byte: u32,
}

struct Lowering<'a> {
    program: &'a Program,
    data_start: u32,
    entry: FunctionId,
    role: FunctionRole,
    plan: Plan,
    body: Bytes,
    /// Each call's vector, where its contents were known.
    iovecs: Vec<Option<Iovec>>,
    read_scratch: Option<ReadScratch>,
    /// Where a sleep's subscription, event and count of events lie, where
    /// the program sleeps.
    sleep_scratch: Option<u32>,
    next_iovec: usize,
    /// How many labels enclose the instruction being emitted.
    depth: usize,
    open_ifs: Vec<OpenIf>,
    loops: Vec<LoopFrame>,
    imports: Vec<&'static str>,
    /// Conversions an enclosing comparison has already bounded.
    is_bounded: Vec<bool>,
    /// Where the body's last instruction set a local, and which: the span
    /// of the instruction, so a read straight after it can keep what it set.
    last_set: Option<LocalSet>,
    /// Each set read straight after it, which keeps its value on the stack.
    kept: Vec<LocalSet>,
    /// How many times the body reads, and sets, each local.
    reads: Vec<u32>,
    sets: Vec<u32>,
    /// Where the body was when it last returned, after which nothing is
    /// reached.
    returned: Option<usize>,
    /// Whether anything reads each value.
    is_read: Vec<bool>,
    /// How many of each value's low bits anything reads.
    bits_read: Vec<u16>,
    /// How many low bits each value is stored in, past which it is nought:
    /// its class's, unless it was loaded narrower.
    stored_bits: Vec<u16>,
}

impl Lowering<'_> {
    /// Falling off the end of `_start` already means success, so a program
    /// that only ever leaves with nought needs no import, and that is most
    /// of an import section.
    ///
    /// Anything else has to be said: a status the entry did not work out to
    /// nought, and every exit from somewhere a `return` would not end the
    /// program.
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

    /// Whether a region holds an exit this target has to make a call for.
    /// Leaving `_start` with nought is a `return`, which is the same thing
    /// and costs a byte; leaving anywhere else, or with anything else, is
    /// the routine.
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
                .is_some_and(|&value| self.constant(value) != Some(0));
        returns_nonzero_status
            || self.program.ops(region).iter().any(|op| match *op {
                Op::Call { function, args } => {
                    self.program
                        .function(function)
                        .external()
                        .is_some_and(|symbol| self.program.name(symbol) == "exit!")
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
            .is_some_and(|&value| self.constant(value) == Some(0))
    }

    /// `_start` returns nothing of its own, whatever the entry's signature
    /// says: WASI takes the status through `proc_exit`.
    fn bodies(&mut self) -> Vec<Body> {
        let mut bodies = Vec::new();
        for (id, function) in self.program.functions().iter().enumerate() {
            let Some(body) = function.body() else {
                continue;
            };
            self.role = FunctionRole::at(id, self.entry);
            self.body = Bytes::default();
            if self.role == FunctionRole::Entry
                && let Some(argc) = self.program.entry_parameter(0, "argc")
            {
                self.load_argc(argc);
                if let Some(argv) = self.program.entry_parameter(1, "argv") {
                    self.load_argv(argc, argv);
                }
            }
            self.region(body);
            // Wasm does not infer that both branches return, or that a
            // void host import never returns. Supply its stack-polymorphic
            // marker when a result-bearing function has no final transfer.
            if self.role != FunctionRole::Entry
                && !function.returns.classes().is_empty()
                && self.program.region(body).terminator.is_none()
            {
                self.body.byte(UNREACHABLE);
            }

            let (params, returns) = if self.role == FunctionRole::Entry {
                (0, 0)
            } else {
                let params = len32(function.params.len());
                (params, len32(function.returns.classes().len()))
            };
            let FinishedBody { code, named } = self.finish_body();
            bodies.push(Body {
                params,
                locals: named.max(params) - params,
                returns,
                code,
            });
        }
        bodies
    }

    fn segments(&self, data_start: u32) -> Vec<Segment> {
        let mut vectors = Vec::new();
        for iovec in &self.iovecs {
            // A call whose arguments were not constant fills its own vector.
            let Iovec { base, length } = iovec.unwrap_or_default();
            vectors.extend_from_slice(&base.to_le_bytes());
            vectors.extend_from_slice(&length.to_le_bytes());
        }

        let mut data = Vec::new();
        if vectors.iter().any(|&byte| byte != 0) {
            data.push(Segment {
                offset: IOVECS,
                bytes: vectors,
            });
        }
        if let Some(read) = self.read_scratch {
            let mut iovec = Vec::with_capacity(8);
            iovec.extend_from_slice(&read.byte.to_le_bytes());
            iovec.extend_from_slice(&1u32.to_le_bytes());
            data.push(Segment {
                offset: read.iovec,
                bytes: iovec,
            });
        }
        let mut blob = self.program.data().to_vec();
        blob.resize(
            usize::try_from(self.globals_offset()).expect("an offset"),
            0,
        );
        blob.extend_from_slice(self.program.globals());
        if !blob.is_empty() {
            data.push(Segment {
                offset: data_start,
                bytes: blob,
            });
        }
        data
    }

    fn region(&mut self, region: RegionId) {
        // The program outlives this, so the walk borrows it rather than
        // `self`, and the loop stays one pass over a contiguous run.
        let program = self.program;
        let terminator = program.region(region).terminator;
        // Where the last of these instructions is the last of `_start`:
        // what happens after it is running off the end, which is already
        // an exit with nought.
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
        match op {
            Op::NaturalConstant(_) => unreachable!("target acceptance rejects arbitrary precision"),
            Op::Float { .. } => unreachable!("this target says it computes no floats"),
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
            | Op::BufferRoom { .. }
            | Op::BufferAt { .. }
            | Op::Keep { .. }
            | Op::Claim { .. }
            | Op::Release { .. }
            | Op::BufferField { .. } => {
                unreachable!("target preparation legalizes abstract cells")
            }
            Op::Constant { .. } | Op::AddressOf(_) => {}
            Op::Binary { op, left, right } => {
                let opcode = match op {
                    Binary::Add => I32_ADD,
                    Binary::Sub => I32_SUB,
                    Binary::And => I32_AND,
                    Binary::Or => I32_OR,
                    Binary::Xor => I32_XOR,
                    // Preparation hands over only distances below the word.
                    Binary::ShiftUp => I32_SHL,
                    Binary::ShiftDown => I32_SHR_U,
                    Binary::Monus => {
                        self.monus(*left, *right, results[0]);
                        return;
                    }
                    Binary::MulHigh => {
                        unreachable!("a high product is asked only of a target saying it has one")
                    }
                    Binary::Mul => {
                        self.push(*left);
                        self.push(*right);
                        self.body.byte(I32_MUL);
                        self.set(results[0]);
                        return;
                    }
                    Binary::Div | Binary::Mod => {
                        self.divide(*op, *left, *right, results[0]);
                        return;
                    }
                };
                self.binary(opcode, *left, *right, results[0]);
            }
            Op::Shift {
                direction,
                value,
                by,
            } => {
                self.push(*value);
                self.constant_i32(i32::from(*by));
                self.body.byte(match direction {
                    Direction::Up => I32_SHL,
                    Direction::Down => I32_SHR_U,
                });
                self.set(results[0]);
            }
            Op::Count { count, value } => self.bit_count(*count, *value, results[0]),
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let opcode = match relation {
                    Relation::Equal => I32_EQ,
                    Relation::Less => I32_LT_U,
                    Relation::FloatNotAbove(_) => {
                        unreachable!("accepted only where the target compares floats")
                    }
                };
                self.binary(opcode, *left, *right, results[0]);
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
            Op::Convert { value } => {
                self.push(*value);
                let kept = bits(self.program.class(results[0]));
                // Nothing above what it keeps is taken off where nothing
                // reads above it either.
                if kept < self.stored_bits[value.index()]
                    && !self.is_bounded[results[0].index()]
                    && self.bits_read[results[0].index()] > kept
                {
                    self.narrow(kept);
                }
                self.set(results[0]);
            }
            Op::Call { function, args } => {
                if let Some(symbol) = program.function(*function).external() {
                    self.platform_named(
                        program.name(symbol),
                        program.values(*args),
                        results,
                        position,
                    );
                    return;
                }
                for &arg in program.values(*args) {
                    self.push(arg);
                }
                let imports = len32(self.imports.len());
                self.call(
                    imports
                        + self.plan.functions[function.index()]
                            .expect("an internal callee")
                            .index,
                );
                for &result in results.iter().rev() {
                    self.set(result);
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

    fn load_at(&mut self, width: Width, address: ValueId, offset: Offset, result: ValueId) {
        self.push(address);
        self.access(width, offset, LOADS);
        self.set(result);
    }

    fn store_at(&mut self, width: Width, address: ValueId, offset: Offset, value: ValueId) {
        self.push(address);
        self.push(value);
        self.access(width, offset, STORES);
    }

    /// A word here is 32 bits, so anything narrower is masked back down.
    fn narrow(&mut self, kept: u16) {
        assert!(kept <= WORD_BITS, "no {kept}-bit form on this target");
        if kept < WORD_BITS {
            let mask = (1u32 << kept) - 1;
            self.constant_i32(mask.cast_signed());
            self.body.byte(I32_AND);
        }
    }

    /// Fixed widths are fit requirements, so arithmetic never masks an
    /// answer. Only an explicit narrowing conversion may discard bits.
    fn binary(&mut self, opcode: u8, left: ValueId, right: ValueId, result: ValueId) {
        self.push(left);
        self.push(right);
        self.body.byte(opcode);
        self.set(result);
    }

    /// The wrapped difference where nothing borrowed, and zero where
    /// something did, chosen without a branch.
    fn monus(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        self.push(left);
        self.push(right);
        self.body.byte(I32_SUB);
        self.constant_i32(0);
        self.push(left);
        self.push(right);
        self.body.byte(I32_GE_U);
        self.body.byte(SELECT);
        self.set(result);
    }

    /// WASM traps on a zero divisor; the machine IR's operations are total.
    fn divide(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) {
        self.push(right);
        self.body.byte(IF);
        self.body.byte(0x7F); // one i32 result
        self.open();
        self.push(left);
        self.push(right);
        self.body.byte(if op == Binary::Div {
            I32_DIV_U
        } else {
            I32_REM_U
        });
        self.body.byte(ELSE);
        if op == Binary::Div {
            self.constant_i32(0);
        } else {
            self.push(left);
        }
        self.close();
        self.set(result);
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
            Exit::Return => {
                if self.role == FunctionRole::Entry {
                    // The status the entry returns is the program's, and a
                    // WASI command has no result of its own.
                    if let Some(index) = self.import("proc_exit") {
                        for &value in values {
                            self.push(value);
                        }
                        self.call(index);
                    } else if self.depth > 0 {
                        self.ret();
                    }
                } else {
                    for &value in values {
                        self.push(value);
                    }
                    self.ret();
                }
            }
        }
    }

    /// Leaving `_start` with nought is returning from it, and a return at
    /// the end of a body is the `end` that body ends with anyway. Every
    /// other way out is the routine, which is why it is imported.
    fn exit(&mut self, status: ValueId, position: Position) {
        if self.role == FunctionRole::Entry && self.constant(status) == Some(0) {
            if position != Position::EntryEnd {
                self.ret();
            }
        } else if let Some(index) = self.import("proc_exit") {
            self.push(status);
            self.call(index);
        }
    }

    /// The opcode for the width, then its alignment as a power of two and
    /// the constant part of its address.
    /// How many arguments the program was handed.
    ///
    /// Two cells are written and one is wanted: the count comes back
    /// through memory, and what the call answers is an errno there is
    /// nobody to tell.
    fn load_argc(&mut self, result: ValueId) {
        self.constant_i32(ARGC);
        self.constant_i32(NWRITTEN);
        let sizes = self
            .import("args_sizes_get")
            .expect("a count imports args_sizes_get");
        self.call(sizes);
        self.body.byte(DROP);
        self.constant_i32(ARGC);
        // Only as much of the count as anything reads, where nothing but
        // the program does: the vector reads all of it.
        let read = if self.program.entry_parameter(1, "argv").is_some() {
            WORD_BITS
        } else {
            self.bits_read[result.index()]
        };
        let width = match read {
            0..=8 => Width::Byte,
            9..=16 => Width::Bits16,
            _ => Width::Word,
        };
        self.access(width, Offset::Bytes(0), LOADS);
        self.stored_bits[result.index()] = match width {
            Width::Byte => 8,
            Width::Bits16 => 16,
            Width::Bits32 | Width::Word => WORD_BITS,
        };
        self.set(result);
    }

    /// The arguments, in fresh pages: their addresses, then their text.
    /// `args_sizes_get` left how long the text is in the cell beside the
    /// count, and the addresses take a word each.
    fn load_argv(&mut self, count: ValueId, addresses: ValueId) {
        self.push(count);
        self.constant_i32(WORD);
        self.body.byte(I32_MUL);
        self.constant_i32(NWRITTEN);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.body.byte(I32_ADD);
        self.constant_i32((1 << PAGE_BITS) - 1);
        self.body.byte(I32_ADD);
        self.constant_i32(PAGE_BITS);
        self.body.byte(I32_SHR_U);
        self.body.byte(MEMORY_GROW);
        self.body.uleb(0);
        self.constant_i32(PAGE_BITS);
        self.body.byte(I32_SHL);
        self.set(addresses);
        self.push(addresses);
        self.push(addresses);
        self.push(count);
        self.constant_i32(WORD);
        self.body.byte(I32_MUL);
        self.body.byte(I32_ADD);
        let get = self
            .import("args_get")
            .expect("the arguments import args_get");
        self.call(get);
        self.body.byte(DROP); // The errno, which there is nobody to tell.
    }

    /// A load or store, as `[byte, half, word]` names each width's opcode.
    fn access(&mut self, width: Width, offset: Offset, opcodes: WidthOpcodes) {
        let bytes = match offset {
            Offset::Bytes(bytes) => bytes,
            Offset::Words(words) => words * WORD,
        };
        let (opcode, align) = match width {
            Width::Byte => (opcodes.byte, 0),
            Width::Bits16 => (opcodes.half, 1),
            Width::Bits32 | Width::Word => (opcodes.word, 2),
        };
        self.body.byte(opcode);
        self.body.uleb(align);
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
        match name {
            "write_fd!" | "read_fd!" => self.stream(name, args, results[0]),
            "open_at!" => self.open_at(args, results[0]),
            "fd_close!" => self.close_fd(args[0], results[0]),
            "random!" => self.random(args, results[0]),
            "clock_now!" => self.clock(args[0], results),
            "clock_sleep!" => self.sleep(args, results[0]),
            "write!" => self.write_stdout(args),
            "exit!" => self.exit(args[0], position),
            "read_byte!" => self.read_byte(results[0]),
            // Handed straight back: nothing is asked of the outside, and
            // all this says is that nothing worked the value out.
            "grow" => {
                self.push(args[0]);
                self.constant_i32((1 << PAGE_BITS) - 1);
                self.body.byte(I32_ADD);
                self.constant_i32(PAGE_BITS);
                self.body.byte(I32_SHR_U);
                self.body.byte(MEMORY_GROW);
                self.body.uleb(0);
                self.constant_i32(PAGE_BITS);
                self.body.byte(I32_SHL);
                self.set(results[0]);
            }
            other => panic!("`{other}` is not one this answers for, which `accepts` says first"),
        }
    }

    /// A run of bytes to standard output, through a vector of this call's
    /// own, dropping the errno it answers.
    fn write_stdout(&mut self, args: &[ValueId]) {
        let index = self.next_iovec;
        self.next_iovec += 1;
        let iovec = IOVECS + IOVEC_LEN * len32(index);

        // Both known, so the vector ships as initialised data; if
        // not, the call fills it in for itself.
        if let (Some(base), Some(length)) = (self.constant(args[0]), self.constant(args[1])) {
            self.iovecs[index] = Some(Iovec { base, length });
        } else {
            self.store(iovec, args[0]);
            self.store(iovec + 4, args[1]);
        }

        self.constant_i32(STDOUT);
        self.constant_i32(iovec.cast_signed());
        self.constant_i32(1);
        self.constant_i32(NWRITTEN);
        let fd_write = self.import("fd_write").expect("a write imports fd_write");
        self.call(fd_write);
        self.body.byte(DROP); // The errno, which there is nobody to tell.
    }

    /// Move a run of bytes to or from what a descriptor names, through a
    /// vector of this call's own: how many moved, or `-errno`, as a kernel
    /// would answer.
    fn stream(&mut self, name: &str, args: &[ValueId], result: ValueId) {
        let index = self.next_iovec;
        self.next_iovec += 1;
        let iovec = IOVECS + IOVEC_LEN * len32(index);
        if let (Some(base), Some(length)) = (self.constant(args[1]), self.constant(args[2])) {
            self.iovecs[index] = Some(Iovec { base, length });
        } else {
            self.store(iovec, args[1]);
            self.store(iovec + 4, args[2]);
        }
        let import = if name == "write_fd!" {
            "fd_write"
        } else {
            "fd_read"
        };
        self.push(args[0]);
        self.constant_i32(iovec.cast_signed());
        self.constant_i32(1);
        self.constant_i32(NWRITTEN);
        let call = self.import(import).expect("a transfer imports its call");
        self.call(call);
        if self.is_read[result.index()] {
            self.set_result_from_errno(result);
        } else {
            self.body.byte(DROP); // The errno, which nobody asks after.
        }
    }

    /// Open a name, ended by a nought byte, beneath the directory the
    /// program runs in: the descriptor, or `-errno`. The flags hold
    /// `path_open`'s open flags in their low byte and its descriptor flags
    /// above; the rights, what may be done with what is opened.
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

    /// Give up a descriptor: nought, or `-errno`. WASI answers nought for
    /// none, so the answer is nought less what it answers.
    fn close_fd(&mut self, fd: ValueId, result: ValueId) {
        self.constant_i32(0);
        self.push(fd);
        let fd_close = self.import("fd_close").expect("a close imports fd_close");
        self.call(fd_close);
        self.body.byte(I32_SUB);
        self.set(result);
    }

    /// Fill a run of bytes from the runner's cryptographically secure
    /// generator: how many, which is all of them, or `-errno`. WASI fills
    /// all it is asked for or answers an errno.
    fn random(&mut self, args: &[ValueId], result: ValueId) {
        self.push(args[0]);
        self.push(args[1]);
        let random_get = self
            .import("random_get")
            .expect("a fill imports random_get");
        self.call(random_get);
        // The errno, held while it decides which answer this is.
        self.set(result);
        self.push(result);
        self.constant_i32(0);
        self.body.byte(I32_EQ);
        self.body.byte(IF);
        self.body.byte(I32);
        self.open();
        self.push(args[1]);
        self.body.byte(ELSE);
        self.constant_i32(0);
        self.push(result);
        self.body.byte(I32_SUB);
        self.close();
        self.set(result);
    }

    /// Read a clock, by WASI's number for it, as nanoseconds: 64 bits,
    /// answered as two words, the less significant first. The precision
    /// asked is a nanosecond, the finest there is.
    ///
    /// WASI writes the time only where eight bytes are aligned, so it is
    /// written to the cells at [`NWRITTEN`] and [`ARGC`], which together are
    /// eight aligned bytes neither is using while the clock is read, and read
    /// from there a word at a time. They are noughts first, so a clock WASI
    /// could not read is nought.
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
        self.body.byte(DROP); // The errno: the noughts say it.
        for (at, &result) in results.iter().enumerate() {
            self.constant_i32(NWRITTEN);
            self.access(
                Width::Word,
                Offset::Bytes(4 * len32(at).cast_signed()),
                LOADS,
            );
            self.set(result);
        }
    }

    /// Sleep until the clock WASI numbers `args[0]` reads the time
    /// `args[1]` and `args[2]` hold, the less significant word first:
    /// nought, or `-errno`. One subscription to that clock, with its flag
    /// saying the time is absolute, and nothing to read of the one event
    /// it answers but that it came.
    fn sleep(&mut self, args: &[ValueId], result: ValueId) {
        let at = self.sleep_scratch.expect("a sleep reserves its scratch");
        // The subscription: no user data, the clock's tag and its id, the
        // deadline, a precision of nought, and the absolute flag.
        for (offset, word) in [(0, 0), (4, 0), (8, 0), (12, 0), (20, 0), (32, 0), (36, 0)] {
            self.constant_i32((at + offset).cast_signed());
            self.constant_i32(word);
            self.body.byte(I32_STORE);
            self.body.uleb(2);
            self.body.uleb(0);
        }
        self.store(at + 16, args[0]);
        self.store(at + 24, args[1]);
        self.store(at + 28, args[2]);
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

    /// What a call reporting through [`NWRITTEN`] answered, from the errno
    /// it left: what it reported where it left nought, and `-errno`
    /// otherwise.
    fn set_result_from_errno(&mut self, result: ValueId) {
        // The errno, held while it decides which answer this is.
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

    /// Return zero at EOF or on a host error, and otherwise the byte plus
    /// one. The offset preserves all 256 byte values in one scalar result.
    fn read_byte(&mut self, result: ValueId) {
        let read = self.read_scratch.expect("a byte read reserves its scratch");
        self.constant_i32(STDIN);
        self.constant_i32(read.iovec.cast_signed());
        self.constant_i32(1);
        self.constant_i32(NWRITTEN);
        let fd_read = self.import("fd_read").expect("a byte read imports fd_read");
        self.call(fd_read);

        self.constant_i32(0);
        self.body.byte(I32_EQ); // errno == 0
        self.body.byte(IF);
        self.body.byte(I32); // one i32 result
        self.open();

        self.constant_i32(NWRITTEN);
        self.access(Width::Word, Offset::Bytes(0), LOADS);
        self.constant_i32(1);
        self.body.byte(I32_EQ);
        self.body.byte(IF);
        self.body.byte(I32); // one i32 result
        self.open();
        self.constant_i32(read.byte.cast_signed());
        self.access(Width::Byte, Offset::Bytes(0), LOADS);
        self.constant_i32(1);
        self.body.byte(I32_ADD);
        self.body.byte(ELSE);
        self.constant_i32(0);
        self.close();

        self.body.byte(ELSE);
        self.constant_i32(0);
        self.close();
        self.set(result);
    }

    /// Hand `sources` over as `destinations`. Every source is pushed before
    /// any destination is set, so wasm's operand stack does the swapping.
    fn transfer(&mut self, sources: &[ValueId], destinations: &[ValueId]) {
        for &source in sources {
            self.push(source);
        }
        for &destination in destinations.iter().rev() {
            self.set(destination);
        }
    }

    fn push(&mut self, value: ValueId) {
        match self.plan.source[value.index()] {
            Source::Const(value) => {
                let narrow = u32::try_from(value).expect("a word this target can hold");
                self.constant_i32(narrow.cast_signed());
            }
            Source::Addr(data) => {
                let address = self.address(data);
                self.constant_i32(address.cast_signed());
            }
            Source::Local(index) => {
                // What was set by the instruction just written is still on
                // the stack, had the set left it there.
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
        }
    }

    fn set(&mut self, value: ValueId) {
        let Source::Local(index) = self.plan.source[value.index()] else {
            panic!("a computed value needs a local");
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

    fn ret(&mut self) {
        self.body.byte(RETURN);
        self.returned = Some(self.body.len());
    }

    /// The body's code, each set read straight after it made a tee, or
    /// left out where nothing else reads what it set.
    ///
    /// Wasm branches name enclosing blocks rather than offsets, so taking
    /// bytes out moves nothing any instruction points at.
    ///
    /// Also how many locals the code still names, counting from the first:
    /// one set and never read is still named, and one only ever kept on
    /// the stack is not.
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

    fn constant(&self, value: ValueId) -> Option<u32> {
        match self.plan.source[value.index()] {
            Source::Const(value) => {
                Some(u32::try_from(value).expect("a word this target can hold"))
            }
            Source::Addr(data) => Some(self.address(data)),
            Source::Local(_) => None,
        }
    }

    /// Where a datum sits in linear memory. Both regions are writable here,
    /// so they differ only in where they begin.
    fn address(&self, data: DataId) -> u32 {
        let span = self.program.datum(data);
        let base = match span.origin {
            Origin::Data => self.data_start,
            Origin::Globals => self.data_start + self.globals_offset(),
        };
        base + span.start
    }

    /// How far past the data's start the globals start: past the data, on
    /// a word where they may hold a natural's object.
    fn globals_offset(&self) -> u32 {
        let data = len32(self.program.data().len());
        if self.program.globals().is_empty() || !self.program.has_runtime_naturals() {
            data
        } else {
            data.next_multiple_of(ALIGN)
        }
    }

    /// `count` of `value`'s bits, a number of its width, which is the
    /// whole word's or less: for a narrower one, a set bit just above it
    /// stops the count of trailing zeros at its width, and the count of
    /// leading zeros is the word's less the bits above it.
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

    fn import(&self, name: &str) -> Option<u32> {
        let index = self.imports.iter().position(|&each| each == name)?;
        Some(len32(index))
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

#[cfg(test)]
mod tests {
    use super::*;
    use faun_core::ir::Class;

    fn entry(build: impl FnOnce(&mut faun_core::ir::Builder)) -> Program {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| build(b));
        faun_core::ir::validate(&program).unwrap();
        program
    }

    #[test]
    fn hello_world_needs_no_exit_call() {
        let code = lower(&faun_core::programs::hello_world());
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
    fn the_vector_points_at_the_message() {
        let code = lower(&faun_core::programs::hello_world());
        assert_eq!(code.data[0].offset, IOVECS);
        // Base 16 is the first byte past the vector itself, length 14.
        assert_eq!(code.data[0].bytes, [16, 0, 0, 0, 14, 0, 0, 0]);
        assert_eq!(code.data[1].bytes, b"Hello, World!\n");
    }

    #[test]
    fn a_nonzero_status_has_to_be_called_in() {
        let program = entry(|b| {
            let status = b.constant(Class::Word, 3);
            b.ret(&[status]);
        });
        let code = lower(&program);
        assert_eq!(code.imports, ["proc_exit"]);
        // The only import, so `proc_exit` is function zero.
        assert_eq!(code.bodies[0].code, [0x41, 0x03, 0x10, 0x00]);
    }

    /// The whole of a program that leaves with nought: no call, nothing to
    /// import, and nothing in the body but the `end` a body ends with.
    #[test]
    fn leaving_with_nought_is_the_end_of_the_entry() {
        let (mut program, main) = Program::new("main");
        let exit = faun_core::platform::Routines::builtin().declare(&mut program, "exit!");
        program.define(main, |b, _| {
            let status = b.constant(Class::Word, 0);
            b.call(exit, &[status]);
        });

        let code = lower(&program);
        assert!(code.imports.is_empty(), "{:?}", code.imports);
        assert_eq!(code.bodies[0].code, []);
    }

    /// The same exit where returning is not the end of the program: from a
    /// name the entry calls, it has to be the routine.
    #[test]
    fn leaving_with_nought_from_elsewhere_is_a_call() {
        let (mut program, main) = Program::new("main");
        let exit = faun_core::platform::Routines::builtin().declare(&mut program, "exit!");
        let leave = program.declare_never("leave", &[]);
        program.define(leave, |b, _| {
            let status = b.constant(Class::Word, 0);
            b.call(exit, &[status]);
        });
        program.define(main, |b, _| {
            b.call(leave, &[]);
        });
        faun_core::ir::validate(&program).unwrap();

        let code = lower(&program);
        assert_eq!(code.imports, ["proc_exit"]);
    }

    /// Structured control flow goes out as it came in: a `loop` inside a
    /// `block`, with `br 0` going round and `br 1` leaving.
    #[test]
    fn a_loop_is_a_loop() {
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
        // Both branches sit inside the `if`, so label 0 is the if itself:
        // `br 1` goes round the loop and `br 2` leaves the block.
        assert!(body.windows(2).any(|w| w == [0x0C, 0x01]), "continue");
        assert!(body.windows(2).any(|w| w == [0x0C, 0x02]), "break");
    }
}
