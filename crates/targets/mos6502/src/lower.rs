//! Lowers the IR to 6502 code.
//!
//! Every value that is not a constant or an address lives in a zero-page
//! pair or a two-byte frame slot. A slot is reached as `(FP),Y`, or, past
//! the first 256 bytes, through a pointer to its page of the frame. The
//! first of those pointers is `FQ`, and a frame holds up to sixteen pages.
//! A function that never calls itself again has its frame at a fixed
//! address in the zero page instead, where it fits, and its slots are pairs.
//! Two-operand forms load their operands into the scratch pairs and compute
//! there, which is slow but obviously correct.

use super::asm::{Assembler, ByteOperand, Cc, Half, Mnemonic, Settled};
use super::machine::Mos6502;
use super::split::MemorySplit;
use super::system;
use super::{
    ARG_COUNT, ARGC, ARGS, ARGV, CSP, CSTACK_TOP, Code, FIXED_FRAMES, FP, FQ, HOME_COUNT, HOMES,
    HOOK_ARGS, HOOK_BYTES, HOOK_CLOSE, HOOK_OPEN, HOOK_WRITE, PTR, R0, RESULT_COUNT, T0, T1,
};
use crate::WORD_BITS;
use faun_machine::ir::{
    Binary, Class, DataId, Direction, Exit, FunctionId, Offset, Op, Origin, Program, RegionId,
    Relation, Terminator, ValueId, Width,
};
use faun_machine::targets::Target as _;

const WORD: i32 = 2;

const FRAME_PAGES: usize = 16;

const MOST_SLOTS: usize = 128 * FRAME_PAGES;

/// The stack overflow status is one more than the heap's, which is two.
const STACK_OVERFLOW_MESSAGE: &[u8] = b"stack overflow\n";
const STACK_OVERFLOW_STATUS: u8 = 3;
const STDERR: u16 = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameAction {
    Enter,
    Exit,
}

fn collect_loop_contents<'p>(
    program: &'p Program,
    region: RegionId,
    ops: &mut Vec<(&'p Op, &'p [ValueId])>,
    outgoing: &mut Vec<ValueId>,
    loop_params: &mut Vec<ValueId>,
) {
    outgoing.extend_from_slice(program.outgoing(region));
    for (op, results) in program.walk(region) {
        ops.push((op, results));
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                collect_loop_contents(program, then_region, ops, outgoing, loop_params);
                collect_loop_contents(program, else_region, ops, outgoing, loop_params);
            }
            Op::Loop { body, .. } => {
                loop_params.extend_from_slice(program.values(program.region(body).params));
                collect_loop_contents(program, body, ops, outgoing, loop_params);
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy)]
struct Reached {
    pair: u8,
    index: ValueId,
    scale: u16,
    least: u8,
}

/// A loop parameter `Y` may hold as an index: the value, its place, and
/// where it stands among the loop's parameters.
#[derive(Clone, Copy)]
struct Index {
    param: ValueId,
    home: u8,
    at: usize,
}

/// The name `Y` holds `index` under, shifted up `scale` places.
fn y_name(index: ValueId, scale: u16) -> u32 {
    u32::try_from(index.index()).expect("fewer values") << 3 | u32::from(scale)
}

fn pair_at(at: usize) -> u8 {
    HOMES + 2 * u8::try_from(at).expect("fewer pairs than a byte counts")
}

#[derive(Clone)]
struct Base {
    body: RegionId,
    pair: u8,
    fixed: Vec<Term>,
    least: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionEntry {
    Call,
    /// Called, and written just after the stack overflow routine, which
    /// moves with it.
    AfterOverflow,
    FallThrough,
}

const fn place_width(wide: bool) -> Width {
    if wide { Width::Word } else { Width::Byte }
}

#[derive(Clone, Copy)]
struct Term {
    value: ValueId,
    width: Width,
    up: u16,
}

fn nested(op: &Op) -> Vec<RegionId> {
    match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => vec![then_region, else_region],
        Op::Loop { body, .. } => vec![body],
        _ => Vec::new(),
    }
}

fn byte_reads(program: &Program, ops: &[(&Op, &[ValueId])], address: ValueId) -> Option<Vec<u8>> {
    let mut offsets = Vec::new();
    let mut reached = |width: Width, offset: Offset| {
        let first = u8::try_from(displacement(offset)).ok()?;
        offsets.push(first);
        match width {
            Width::Byte => {}
            Width::Bits16 | Width::Word => offsets.push(first.checked_add(1)?),
            Width::Bits32 | Width::Bits64 => return None,
        }
        Some(())
    };
    for &(op, _) in ops {
        match *op {
            Op::Load {
                width,
                address: at,
                offset,
            } if at == address => reached(width, offset)?,
            Op::Store {
                width,
                address: at,
                offset,
                value,
            } if at == address && value != address => reached(width, offset)?,
            _ if program.operands(op).any(|read| read == address) => return None,
            _ => {}
        }
    }
    Some(offsets)
}

struct Within<'f, 'p> {
    definition: &'f dyn Fn(ValueId) -> Option<&'p (&'p Op, &'p [ValueId])>,
    is_inside: &'f dyn Fn(ValueId) -> bool,
    readers: &'f dyn Fn(ValueId) -> usize,
}

/// See `Lowering::reach`.
struct Reach {
    address: ValueId,
    index: ValueId,
    scale: u16,
    fixed: Vec<Term>,
    through: Vec<ValueId>,
    least: u8,
}

#[derive(Clone, Copy, Debug)]
enum Moved {
    Value(ValueId),
    /// The value saved in `T1` to break a cycle of moves.
    Saved,
}

#[derive(Clone, Copy, Debug)]
struct Move {
    from: Moved,
    destination: ValueId,
}

fn note_read(read: &mut Vec<SlotReads>, slot: u16, value: ValueId) {
    match read.iter_mut().find(|known| known.slot == slot) {
        Some(known) => known.values.push(value),
        None => read.push(SlotReads {
            slot,
            values: vec![value],
        }),
    }
}

#[derive(Clone, Default)]
struct Plan {
    frame: u16,
    homes: Vec<u8>,
    /// The values given a frame slot, to move if the frame gets an address
    /// of its own.
    slotted: Vec<ValueId>,
}

/// A value may share with one that shares with another, and each lives
/// where the last of the chain does, which is the one given a place.
fn rooted(shared: &[Sharing]) -> Rooted {
    let with: rustc_hash::FxHashMap<ValueId, ValueId> = shared
        .iter()
        .map(|sharing| (sharing.value, sharing.with))
        .collect();
    let rooted = shared
        .iter()
        .map(|&Sharing { value, with: first }| {
            let mut param = first;
            while let Some(&next) = with.get(&param) {
                param = next;
            }
            Sharing { value, with: param }
        })
        .collect();
    Rooted {
        shared: rooted,
        with,
    }
}

#[derive(Clone, Copy, Debug)]
struct Sharing {
    value: ValueId,
    with: ValueId,
}

#[derive(Debug)]
struct Rooted {
    shared: Vec<Sharing>,
    with: rustc_hash::FxHashMap<ValueId, ValueId>,
}

/// Positions are in emission order.
#[derive(Clone, Copy, Debug)]
struct Span {
    first: usize,
    last: usize,
}

fn free(places: &mut Vec<Vec<Span>>, span: Span, most: usize) -> Option<usize> {
    let disjoint = |held: &Span| held.last < span.first || span.last < held.first;
    // A value never touched is live nowhere and shares with nothing.
    let at = places
        .iter()
        .position(|spans| span.first <= span.last && spans.iter().all(disjoint))
        .or_else(|| {
            (places.len() < most).then(|| {
                places.push(Vec::new());
                places.len() - 1
            })
        })?;
    places[at].push(span);
    Some(at)
}

#[derive(Default)]
struct Spans {
    first: Vec<usize>,
    last: Vec<usize>,
    calls: Vec<usize>,
    loops: Vec<LoopSpan>,
}

#[derive(Clone, Copy, Debug)]
struct LoopSpan {
    body: RegionId,
    span: Span,
}

impl Spans {
    fn touch(&mut self, value: ValueId, at: usize) {
        self.first[value.index()] = self.first[value.index()].min(at);
        self.last[value.index()] = self.last[value.index()].max(at);
    }

    /// A call's own argument dies at it and its result is born there, so
    /// neither counts.
    fn crosses_call(&self, value: ValueId) -> bool {
        let (first, last) = (self.first[value.index()], self.last[value.index()]);
        first <= last && self.calls.iter().any(|at| first < *at && *at < last)
    }

    /// A value computed before a loop and read in it stays live for the whole
    /// loop, since the body runs again. A value the body computes is computed
    /// again before each iteration reads it, so it ends at its last reader.
    fn widen(&mut self, from: usize, to: usize) {
        for value in 0..self.first.len() {
            let (first, last) = (self.first[value], self.last[value]);
            if first <= last && first < from && last >= from {
                self.last[value] = last.max(to);
            }
        }
    }

    fn add_loop(&mut self, body: RegionId, from: usize, to: usize) {
        self.widen(from, to);
        self.loops.push(LoopSpan {
            body,
            span: Span {
                first: from,
                last: to,
            },
        });
    }

    fn span(&self, value: ValueId) -> Span {
        Span {
            first: self.first[value.index()],
            last: self.last[value.index()],
        }
    }

    fn calls_within(&self, span: Span) -> bool {
        self.calls
            .iter()
            .any(|&call| span.first < call && call <= span.last)
    }
}

#[derive(Clone, Copy)]
enum Source {
    Const(u64),
    Addr(DataId),
    /// Only a value that no call outlives gets a pair, so a callee that uses
    /// the same pair is never noticed.
    Home(u8),
    /// The offset in bytes from `FP`.
    Slot(u16),
}

/// The most instructions a loop body may have after its test for the loop
/// to be entered at the test; see `Lowering::asked_once`.
const SHORT_BODY: usize = 10;

#[derive(Clone, Copy, PartialEq, Eq)]
enum BranchArm {
    Then,
    Else,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopPosition {
    Last,
    BeforeTail,
}

#[derive(Clone, Copy)]
struct LoopTest {
    at: usize,
    condition: ValueId,
    continue_arm: RegionId,
    exit_arm: RegionId,
    continue_branch: BranchArm,
}

/// Branches written to jump where what reads their result would.
#[derive(Clone, Default)]
struct Jumps {
    planned: Option<PlannedJumps>,
    threaded: Option<Jumped>,
    jumped_result: Option<ValueId>,
    /// The open choices of zero or one, innermost last, whose arms jump to
    /// the one place each number is written, and the value written there.
    shared_leaves: Vec<(ValueId, BranchTargets)>,
}

#[derive(Clone, Copy, Debug)]
struct BranchTargets {
    zero: super::asm::Label,
    nonzero: super::asm::Label,
}

impl BranchTargets {
    const fn flipped(self) -> Self {
        Self {
            zero: self.nonzero,
            nonzero: self.zero,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Jumped {
    value: ValueId,
    targets: BranchTargets,
}

#[derive(Clone, Copy, Debug)]
struct PlannedJumps {
    into: BranchTargets,
    next: Option<Jumped>,
}

#[derive(Clone, Debug)]
struct OpenIf {
    results: Vec<ValueId>,
    end: Option<super::asm::Label>,
    into: Option<BranchTargets>,
}

#[derive(Clone, Debug)]
struct OpenLoop {
    params: Vec<ValueId>,
    head: super::asm::Label,
    /// The number `Y` holds at the head, loaded before the loop, where
    /// every byte the body reaches through a pointer is that far past it.
    y: Option<u8>,
    /// The place of the count `X` holds through the loop, where it holds
    /// one.
    x: Option<u8>,
    /// The place of the index `Y` holds through the loop, and the name it
    /// holds it under, where it holds one.
    index: Option<(u8, u32)>,
    results: Vec<ValueId>,
    end: super::asm::Label,
}

#[derive(Clone, Copy, Debug)]
struct Arm {
    start: super::asm::Label,
    region: RegionId,
}

#[derive(Clone, Copy, Debug)]
struct Comparison {
    relation: Relation,
    left: ValueId,
    right: ValueId,
}

#[derive(Clone, Copy, Debug)]
struct PendingComparison {
    condition: ValueId,
    comparison: Comparison,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum When {
    Holds,
    Fails,
}

/// `value` is never more than `most`.
#[derive(Clone, Copy, Debug)]
struct Bound {
    value: ValueId,
    most: u64,
}

#[derive(Clone, Debug)]
struct KeptSlot {
    body: RegionId,
    slot: u16,
    pair: u8,
    values: Vec<ValueId>,
}

#[derive(Debug)]
struct SlotReads {
    slot: u16,
    values: Vec<ValueId>,
}

#[derive(Clone, Copy, Debug)]
struct SlotAddress {
    base: u8,
    index: u8,
}

#[derive(Clone, Copy, Debug)]
struct ArgumentBlock {
    label: super::asm::Label,
    words: [u16; 2],
}

#[derive(Clone, Debug)]
struct Sunk {
    before: usize,
    unit: Vec<usize>,
    param: ValueId,
}

#[derive(Debug)]
struct RegionOrder {
    region: RegionId,
    order: Vec<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StackPointer {
    Set,
    Unset,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operand {
    Imm(u16),
    /// A class of eight bits or fewer has a high byte of zero, so that byte
    /// is never stored or read back.
    Zp {
        at: u8,
        width: Width,
    },
}

impl Operand {
    const fn low(self) -> Self {
        match self {
            Self::Imm(value) => Self::Imm(value & 0xFF),
            Self::Zp { at, .. } => Self::Zp {
                at,
                width: Width::Byte,
            },
        }
    }

    /// A scratch pair holds two bytes whatever is put in it.
    const fn pair(at: u8) -> Self {
        Self::Zp {
            at,
            width: Width::Word,
        }
    }

    /// Byte 0 is the low byte.
    const fn byte(self, index: u8) -> ByteOperand {
        match self {
            Self::Imm(value) => {
                let [low, high] = value.to_le_bytes();
                ByteOperand::Imm(if index == 0 { low } else { high })
            }
            Self::Zp { at, width } => {
                if index == 0 {
                    ByteOperand::Zero(at)
                } else if matches!(width, Width::Word) {
                    ByteOperand::Zero(at + 1)
                } else {
                    ByteOperand::Imm(0)
                }
            }
        }
    }
}

/// No unsigned value is below zero, so a branch taken when a value is below
/// this byte never runs and is not emitted.
const fn is_zero(byte: ByteOperand) -> bool {
    matches!(byte, ByteOperand::Imm(0))
}

fn region_reads(program: &Program, region: RegionId, value: ValueId) -> bool {
    program.outgoing(region).contains(&value)
        || program
            .ops(region)
            .iter()
            .any(|op| op_reads(program, op, value))
}

fn is_written_in(program: &Program, region: RegionId, value: ValueId) -> bool {
    program
        .walk(region)
        .any(|(_, results)| results.contains(&value))
}

fn op_reads(program: &Program, op: &Op, value: ValueId) -> bool {
    program.operands(op).any(|read| read == value)
        || match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                region_reads(program, then_region, value)
                    || region_reads(program, else_region, value)
            }
            Op::Loop { body, .. } => region_reads(program, body, value),
            _ => false,
        }
}

/// A nested loop's `continue`s belong to it, so the walk stops at one.
fn continues(program: &Program, region: RegionId) -> usize {
    let own = usize::from(
        program
            .region(region)
            .terminator
            .is_some_and(|t| t.exit == Exit::Continue),
    );
    own + program
        .ops(region)
        .iter()
        .map(|op| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => continues(program, then_region) + continues(program, else_region),
            _ => 0,
        })
        .sum::<usize>()
}

/// The innermost step's index is past the last instruction, since the
/// `continue` is that region's terminator.
fn path_to_continue(program: &Program, region: RegionId, path: &mut Vec<Step>) -> bool {
    let ops = program.ops(region);
    if program
        .region(region)
        .terminator
        .is_some_and(|t| t.exit == Exit::Continue)
    {
        path.push(Step {
            region,
            descended: ops.len(),
        });
        return true;
    }
    for (index, op) in ops.iter().enumerate() {
        let Op::If {
            then_region,
            else_region,
            ..
        } = *op
        else {
            continue;
        };
        for child in [then_region, else_region] {
            path.push(Step {
                region,
                descended: index,
            });
            if path_to_continue(program, child, path) {
                return true;
            }
            path.pop();
        }
    }
    false
}

/// Every path from `region` to a `continue` of its own, each as
/// [`path_to_continue`] gives one.
fn paths_to_continues(
    program: &Program,
    region: RegionId,
    path: &mut Vec<Step>,
    out: &mut Vec<Vec<Step>>,
) {
    let ops = program.ops(region);
    for (index, op) in ops.iter().enumerate() {
        if let Op::If {
            then_region,
            else_region,
            ..
        } = *op
        {
            for child in [then_region, else_region] {
                path.push(Step {
                    region,
                    descended: index,
                });
                paths_to_continues(program, child, path, out);
                path.pop();
            }
        }
    }
    if program
        .region(region)
        .terminator
        .is_some_and(|t| t.exit == Exit::Continue)
    {
        path.push(Step {
            region,
            descended: ops.len(),
        });
        out.push(path.clone());
        path.pop();
    }
}

#[derive(Clone, Copy, Debug)]
struct Step {
    region: RegionId,
    descended: usize,
}

fn tested_below(
    program: &Program,
    path: &[Step],
    value: ValueId,
    small: impl Fn(ValueId) -> bool,
) -> bool {
    path.windows(2).any(|step| {
        let (Step { region, descended }, taken) = (step[0], step[1].region);
        let Op::If {
            condition,
            then_region,
            ..
        } = program.ops(region)[descended]
        else {
            return false;
        };
        then_region == taken
            && program.walk(region).any(|(op, results)| {
                results == [condition]
                    && matches!(*op, Op::Compare { relation: Relation::Less, left, right }
                        if left == value && small(right))
            })
    })
}

/// Legalization adds routines that later passes may leave uncalled. Only a
/// call names a function, so one that no call reaches from the entry never
/// runs, and it is given no places and is not emitted.
fn called(program: &Program) -> Vec<bool> {
    let mut called = vec![false; program.functions().len()];
    let mut pending = vec![program.entry()];
    called[program.entry().index()] = true;
    while let Some(id) = pending.pop() {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let calls = program.every(body).filter_map(|op| match *op {
            Op::Call { function, .. } => Some(function),
            _ => None,
        });
        for function in calls.chain(program.tail_calls_within(body)) {
            if !called[function.index()] {
                called[function.index()] = true;
                pending.push(function);
            }
        }
    }
    called
}

fn may_borrow(program: &Program, left: ValueId, right: ValueId) -> bool {
    program
        .class(left)
        .facts()
        .zip(program.class(right).facts())
        .is_none_or(|(first, second)| second.high.is_none_or(|most| first.low < most))
}

/// Numbers within 255 of each other are equal exactly when their low bytes
/// are, so a count up to 256 is tested by whether its low byte has wrapped
/// to zero, and its high byte is never read.
fn low_settles(
    program: &Program,
    relation: Relation,
    left: ValueId,
    right: ValueId,
) -> Option<bool> {
    let (first, second) = (program.class(left), program.class(right));
    if bits(first) <= 8 && bits(second) <= 8 {
        return None;
    }
    let (first, second) = (first.facts()?, second.facts()?);
    let (most_first, most_second) = (first.high?, second.high?);
    if most_first.max(most_second) - first.low.min(second.low) > 255 {
        return None;
    }
    match relation {
        Relation::Equal => Some(true),
        Relation::Less if most_first <= second.low => Some(false),
        Relation::Less | Relation::FloatNotAbove(_) => None,
    }
}

/// Tracking the bits that are read, not the bits a value can hold, keeps a
/// machine from computing bits nobody reads, such as those above a sum that
/// is narrowed at once.
fn reads(program: &Program, machine: Mos6502) -> Vec<u16> {
    let mut needs = vec![0u16; program.values_count()];
    for function in program.functions() {
        if let Some(body) = function.body() {
            Reads {
                program,
                machine,
                needs: &mut needs,
            }
            .region(body, Edges::default());
        }
    }
    needs
}

#[derive(Clone, Copy, Default)]
struct Edges<'p> {
    yields: &'p [ValueId],
    params: &'p [ValueId],
    breaks: &'p [ValueId],
}

/// The low bits of a sum, difference, product or bitwise result depend only
/// on the same low bits of its operands. Readers come after what they read,
/// so a region is walked backwards once, and a loop body until it settles.
struct Reads<'p, 'n> {
    program: &'p Program,
    machine: Mos6502,
    needs: &'n mut [u16],
}

impl<'p> Reads<'p, '_> {
    fn require(&mut self, value: ValueId, needed: u16) {
        let needed = needed.min(bits(self.program.class(value)));
        if self.needs[value.index()] < needed {
            self.needs[value.index()] = needed;
        }
    }

    fn region(&mut self, region: RegionId, edges: Edges<'p>) {
        let program = self.program;
        if let Some(terminator) = program.region(region).terminator {
            let lands = match terminator.exit {
                Exit::Yield => Some(edges.yields),
                Exit::Continue => Some(edges.params),
                Exit::Break => Some(edges.breaks),
                Exit::Return | Exit::TailCall(_) => None,
            };
            for (at, &value) in program.values(terminator.values).iter().enumerate() {
                // A returned value is read in full, since its callers read it.
                let needed = lands
                    .and_then(|lands| lands.get(at))
                    .map_or(u16::MAX, |landing| self.needs[landing.index()]);
                self.require(value, needed);
            }
        }
        for (op, results) in program.walk(region).rev() {
            self.instruction(op, results, edges);
        }
    }

    fn nested(&mut self, op: &'p Op, results: &'p [ValueId], edges: Edges<'p>) {
        let program = self.program;
        match *op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                let inner = Edges {
                    yields: results,
                    ..edges
                };
                self.region(then_region, inner);
                self.region(else_region, inner);
                self.require(condition, u16::MAX);
            }
            Op::Loop { initial, body } => {
                let params = program.values(program.region(body).params);
                let inner = Edges {
                    yields: &[],
                    params,
                    breaks: results,
                };
                let read = |needs: &[u16]| -> u32 {
                    params.iter().map(|p| u32::from(needs[p.index()])).sum()
                };
                let mut before = u32::MAX;
                while before != read(self.needs) {
                    before = read(self.needs);
                    self.region(body, inner);
                }
                for (&start, &param) in program.values(initial).iter().zip(params) {
                    self.require(start, self.needs[param.index()]);
                }
            }
            _ => unreachable!("only a branch or a loop can contain regions"),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each kind of reader; the length is the kinds"
    )]
    fn instruction(&mut self, op: &'p Op, results: &'p [ValueId], edges: Edges<'p>) {
        let program = self.program;
        let read = results
            .first()
            .map_or(0, |result| self.needs[result.index()]);
        // A routine may read fewer bits of its operands than they hold.
        if let Op::Call { function, args, .. } = *op
            && let Some(symbol) = program.function(function).external()
        {
            let routine =
                faun_machine::targets::find_routine(self.machine.table(), program.name(symbol))
                    .expect("acceptance rejects any other routine");
            for &value in program.values(args) {
                self.require(value, routine.reads);
            }
            return;
        }
        match *op {
            // A conversion reads only the bits it keeps.
            Op::Convert { value } => {
                self.require(value, read.min(bits(program.class(results[0]))));
            }
            // A saturating difference that cannot borrow is a difference.
            Op::Binary { op, left, right }
                if matches!(
                    op,
                    Binary::Add
                        | Binary::Sub
                        | Binary::Mul
                        | Binary::And
                        | Binary::Or
                        | Binary::Xor
                ) || (op == Binary::Monus && !may_borrow(program, left, right)) =>
            {
                self.require(left, read);
                self.require(right, read);
            }
            Op::Compare {
                relation,
                left,
                right,
            } if low_settles(program, relation, left, right).is_some() => {
                self.require(left, 8);
                self.require(right, 8);
            }
            Op::If { .. } | Op::Loop { .. } => self.nested(op, results, edges),
            Op::Store {
                width: Width::Byte,
                address,
                value,
                ..
            } => {
                self.require(address, u16::MAX);
                self.require(value, 8);
            }
            _ => self.require_all(op),
        }
    }

    fn require_all(&mut self, op: &Op) {
        for value in self.program.operands(op) {
            self.require(value, u16::MAX);
        }
    }
}

/// The heap start only moves up and an address is two bytes however high,
/// so every program here settles in two rounds; reaching this many means a
/// round undid what an earlier one settled.
const ROUNDS: usize = 32;

/// # Panics
///
/// If the layout does not settle, which is a fault in this target.
pub(crate) fn lower(program: &Program, machine: Mos6502) -> Result<Lowered, String> {
    // The plan depends on the program alone, so every round shares it.
    let mut planned = plan_frames(program, machine)?;
    let start = machine.heap_start(program, usize::from(machine.data_start()));
    let mut heap = u16::try_from(start).map_err(|_| too_large(machine, start))?;
    if heap > machine.frames_top() {
        return Err(format!(
            "{} globals end at ${heap:X}, past the memory the machine has to write in",
            machine.name()
        ));
    }
    // A program that calls nothing needs no stack pointer. Dropping the two
    // steps that set it can only remove a call, never add one, so the first
    // round decides this once.
    let mut stack = StackPointer::Set;
    planned.place_code()?;
    for _ in 0..ROUNDS {
        let (routines, code) = assemble(&planned, heap, stack);
        // Which routines are called is known once a round has counted the
        // places that need them.
        if planned.routines.counted(&routines) {
            continue;
        }
        let code = code?;
        if stack == StackPointer::Set && !code.pushes {
            stack = StackPointer::Unset;
            continue;
        }
        let end = machine.heap_start(program, usize::from(code.origin) + code.settled.len());
        let end = u16::try_from(end).map_err(|_| too_large(machine, end))?;
        if end <= heap {
            check_stack_depth(&planned, heap)?;
            planned.memory().starting_at(heap).check(machine)?;
            return Ok(code);
        }
        heap = end;
    }
    panic!("the layout did not settle in {ROUNDS} rounds")
}

/// Each called function's frame, planned before any address is known. This
/// does not prove recursion stack depth or image/stack separation.
fn plan_frames(program: &Program, machine: Mos6502) -> Result<Lowering<'_>, String> {
    let mut state = Lowering::new(program, machine, Assembler::new(0));
    state.needs = reads(program, machine);
    for (at, function) in program.functions().iter().enumerate() {
        let body = function.body().filter(|_| state.called[at]);
        let plan = body.map(|body| state.plan(body)).transpose();
        let plan = plan.map_err(|error| {
            format!(
                "{} function `{}`: {error}",
                machine.name(),
                program.name(function.name)
            )
        })?;
        state.plans.push(plan);
    }
    state.fix_frames();
    Ok(state)
}

/// Where calls cannot recurse, nothing checks the stack at run time, and
/// checking here costs the program nothing.
fn check_stack_depth(planned: &Lowering, heap: u16) -> Result<(), String> {
    let (program, machine) = (planned.program, planned.machine);
    let target = machine.name();
    let frames = planned.frame_sizes();
    let Some(depth) = super::calls::depth(program, &frames, &planned.routines.callers) else {
        return Ok(());
    };
    let entry = program.entry();
    let name = |id: FunctionId| program.name(program.function(id).name);
    // The reset routine calls an entry that returns and falls into one that
    // does not.
    let called = if program.can_return(entry) {
        super::calls::RETURN_ADDRESS
    } else {
        0
    };
    let pushed = depth.pushed.bytes.saturating_add(called);
    if pushed > machine.usable_stack() {
        let deep = pushed / super::calls::RETURN_ADDRESS;
        let most = machine.usable_stack() / super::calls::RETURN_ADDRESS;
        return Err(format!(
            "{target} supports {most} hardware return addresses, but calls from `{}` to `{}` require {deep}",
            name(entry),
            name(depth.pushed.last_function)
        ));
    }
    let room = u32::from(machine.frames_top()).saturating_sub(u32::from(heap));
    if depth.framed.bytes > room {
        return Err(format!(
            "{target} frames from `{}` down to `{}` take {} bytes at once, and {room} lie between {} and the top of the frames",
            name(entry),
            name(depth.framed.last_function),
            depth.framed.bytes,
            machine.below_the_frames()
        ));
    }
    Ok(())
}

fn too_large(machine: Mos6502, end: usize) -> String {
    format!(
        "{} image ends at ${end:X}, past {}",
        machine.name(),
        machine.image_limit()
    )
}

/// The image, and the routines it counted even where it does not fit:
/// counted, they may make it fit.
fn assemble(
    planned: &Lowering,
    heap: u16,
    stack: StackPointer,
) -> (Routines, Result<Lowered, String>) {
    let mut state = planned.clone();
    let (program, machine) = (state.program, state.machine);
    state.watch_the_stack(heap);
    state.reset(stack);
    let entry_mode = if stack == StackPointer::Set && !program.can_return(program.entry()) {
        FunctionEntry::FallThrough
    } else {
        FunctionEntry::Call
    };
    state.functions(entry_mode);
    state.write_routines();
    state.emit_pool();
    state.emit_overflow_message();

    let pushes = state.asm.pushes();
    let origin = state.asm.origin();
    let settled = state.asm.settle().map_err(|end| too_large(machine, end));
    let lowered = settled.and_then(|settled| {
        let end = usize::from(origin) + settled.len();
        if end > machine.code_end() {
            return Err(too_large(machine, end));
        }
        Ok(Lowered {
            settled,
            origin,
            pushes,
        })
    });
    (state.routines, lowered)
}

/// A program lowered with every width known, which fixes how large its image
/// is. Only the image a caller keeps has its runs placed, which leaves its
/// size as it is.
pub(crate) struct Lowered {
    settled: Settled,
    origin: u16,
    pushes: bool,
}

impl Lowered {
    pub(crate) fn code(self) -> Code {
        let (bytes, entry) = self.settled.bytes();
        let entry =
            u16::try_from(usize::from(self.origin) + entry).expect("an image within 64 KiB");
        Code {
            bytes,
            origin: self.origin,
            entry,
        }
    }
}

#[derive(Clone)]
struct Lowering<'a> {
    program: &'a Program,
    machine: Mos6502,
    asm: Assembler,
    source: Vec<Source>,
    frame: u16,
    homes: Vec<u8>,
    plans: Vec<Option<Plan>>,
    needs: Vec<u16>,
    /// Each distinct pair of constant arguments gets one block, emitted after
    /// the code.
    pool: Vec<ArgumentBlock>,
    fused: rustc_hash::FxHashSet<usize>,
    /// Each value written by the instruction reading it, and how.
    deferred: Vec<Option<Deferred>>,
    pending: Option<PendingComparison>,
    starts: Vec<super::asm::Label>,
    loops: Vec<OpenLoop>,
    /// An absent label means the arm falls into its continuation.
    ifs: Vec<OpenIf>,
    jumps: Jumps,
    /// These upper bounds are path-local, set by enclosing comparisons.
    bounds: Vec<Bound>,
    reserves: Vec<Option<u16>>,
    overflow: Option<Overflow>,
    split: Option<MemorySplit>,
    alias: Vec<Option<ValueId>>,
    reached: Vec<Option<Reached>>,
    unbuilt: Vec<bool>,
    bases: Vec<Base>,
    /// A region's order is kept only once every conversion is known.
    orders: std::cell::RefCell<rustc_hash::FxHashMap<RegionId, Vec<usize>>>,
    /// Whether conversions are noted, so that a region's order is final.
    settled: bool,
    /// A place passed an unread value across an edge is passed nothing.
    unread: Vec<bool>,
    read_once: Vec<bool>,
    called: Vec<bool>,
    numbers: Vec<Option<u64>>,
    dead_at_branch: Vec<u8>,
    defined_in: Vec<Option<RegionId>>,
    narrowed_counts: Vec<bool>,
    /// A value given no place at all still names the first slot.
    framed: Vec<bool>,
    home_spans: Vec<Vec<Span>>,
    kept_slots: Vec<KeptSlot>,
    routines: Routines,
}

/// A loop that multiplies or divides, which every place that needs it
/// writes in line, or, where two or more places need the same one, calls.
#[derive(Clone, Copy)]
enum Routine {
    /// Two bytes into a byte.
    ByteProduct,
    /// Two bytes into a word.
    BytesProduct,
    /// Two words into a word.
    Product,
    /// A word's quotient and remainder by another.
    Quotient,
    /// Two numbers of 64 bits into one.
    WideProduct,
}

impl Routine {
    const ALL: [Self; ROUTINE_KINDS] = [
        Self::ByteProduct,
        Self::BytesProduct,
        Self::Product,
        Self::Quotient,
        Self::WideProduct,
    ];

    const fn index(self) -> usize {
        match self {
            Self::ByteProduct => 0,
            Self::BytesProduct => 1,
            Self::Product => 2,
            Self::Quotient => 3,
            Self::WideProduct => 4,
        }
    }
}

const ROUTINE_KINDS: usize = 5;

/// Where each [`Routine`] is written. A round counts the places that need
/// each, and the next writes as called each that two or more places need.
#[derive(Clone, Default)]
struct Routines {
    /// The places that need each, as the round before counted them.
    sites: [u16; ROUTINE_KINDS],
    /// The places this round has found needing each.
    seen: [u16; ROUTINE_KINDS],
    /// The entry of each that is called.
    labels: [Option<super::asm::Label>; ROUTINE_KINDS],
    /// The function being written.
    function: usize,
    /// Each function's routines this round, one bit for each.
    needed: Vec<u8>,
    /// Whether each function calls a routine, as the round before found.
    callers: Vec<bool>,
}

impl Routines {
    /// Takes the counts of a round, if they differ from those it was
    /// written with: then the round is written again.
    fn counted(&mut self, round: &Self) -> bool {
        if self.sites == round.seen {
            return false;
        }
        self.sites = round.seen;
        let shared = (0..ROUTINE_KINDS)
            .filter(|&at| self.sites[at] >= 2)
            .fold(0u8, |bits, at| bits | 1 << at);
        self.callers = round
            .needed
            .iter()
            .map(|&bits| bits & shared != 0)
            .collect();
        true
    }
}

/// A value the instruction reading it writes, so its own writes nothing.
#[derive(Clone, Copy)]
enum Deferred {
    /// A byte sum read only by a one-place downward shift keeps its ninth
    /// bit in carry until the shift reads it.
    Halved(ValueId, ValueId),
    /// A byte shifted up by eight, read only by the next instruction, which
    /// joins it with a byte below it: that instruction writes the two
    /// bytes as a pair's halves.
    Joined(ValueId),
    /// A bitwise byte operation on two values, read only by the next
    /// instruction, the same operation with a third: that instruction starts
    /// from the third, often still in the accumulator, and applies both.
    Chained(ValueId, ValueId),
    /// A byte or word read through a pointer, read only by one add,
    /// subtract or bitwise operation later in its region with nothing
    /// between that writes memory: that operation reads each byte where it
    /// lies, `op (pointer),y`.
    Fetched(ValueId, Offset, Width),
}

#[derive(Clone, Copy)]
struct Overflow {
    routine: super::asm::Label,
    arguments: super::asm::Label,
    message: super::asm::Label,
}

impl<'a> Lowering<'a> {
    fn new(program: &'a Program, machine: Mos6502, asm: Assembler) -> Self {
        Self {
            program,
            machine,
            asm,
            source: vec![Source::Slot(0); program.values_count()],
            frame: 0,
            homes: Vec::new(),
            plans: Vec::new(),
            needs: Vec::new(),
            pool: Vec::new(),
            fused: std::collections::HashSet::default(),
            deferred: vec![None; program.values_count()],
            pending: None,
            starts: Vec::new(),
            loops: Vec::new(),
            ifs: Vec::new(),
            jumps: Jumps::default(),
            bounds: Vec::new(),
            reserves: Vec::new(),
            overflow: None,
            split: None,
            alias: vec![None; program.values_count()],
            reached: vec![None; program.values_count()],
            unbuilt: vec![false; program.values_count()],
            bases: Vec::new(),
            orders: std::cell::RefCell::default(),
            settled: false,
            unread: vec![false; program.values_count()],
            read_once: vec![false; program.values_count()],
            called: called(program),
            numbers: vec![None; program.values_count()],
            dead_at_branch: Vec::new(),
            defined_in: vec![None; program.values_count()],
            narrowed_counts: vec![false; program.values_count()],
            framed: vec![false; program.values_count()],
            home_spans: Vec::new(),
            kept_slots: Vec::new(),
            routines: Routines::default(),
        }
    }
}

impl Lowering<'_> {
    fn frame_sizes(&self) -> Vec<u32> {
        self.plans
            .iter()
            .map(|plan| plan.as_ref().map_or(0, |plan| u32::from(plan.frame)))
            .collect()
    }

    fn place_code(&mut self) -> Result<(), String> {
        let (program, machine) = (self.program, self.machine);
        // The data sits at the front of the image and the code after it, so
        // the code's addresses depend on how much data there is.
        let blob = machine.origin(program);
        let origin = u16::try_from(blob).map_err(|_| too_large(machine, blob))?;
        self.asm = Assembler::new(origin);
        self.starts = (0..program.functions().len())
            .map(|_| self.asm.label())
            .collect();
        if machine.has_streams() {
            // The simulator's hooks read where their argument stack is, though
            // no instruction here does.
            self.asm.read_outside(CSP);
            self.asm.read_outside(CSP + 1);
        }
        self.split = Some(MemorySplit::new(
            program,
            machine,
            &self.frame_sizes(),
            origin,
        ));
        Ok(())
    }

    const fn memory(&self) -> MemorySplit {
        self.split.expect("the memory is split with the plan")
    }

    fn reset(&mut self, stack: StackPointer) {
        // A program may not rely on where the simulator leaves the stack
        // pointer, and only `X` can set it.
        if stack == StackPointer::Set {
            self.asm.ldx_imm(0xFF);
            self.asm.txs();
        }
        if self.plans.iter().flatten().any(|plan| plan.frame > 0) {
            self.set_pair(FP, self.machine.frames_top());
        }
        if system::called(self.machine.table(), self.program).any(|routine| routine.arguments) {
            self.fetch_arguments();
        }

        // An entry that leaves through the exit hook never returns here. It
        // is written next, so running off the end of this enters it.
        if !self.program.can_return(self.program.entry()) {
            return;
        }
        let entry = self.starts[self.program.entry().index()];
        self.asm.jsr(entry);
        self.asm.lda_zp(R0);
        self.asm.jmp_abs(self.machine.exit_address());
    }

    /// The hook puts the arguments on the stack it finds through `CSP`, writes
    /// where their addresses are to the pair `A` and `X` name, and returns how
    /// many there are. It does this once, so it is asked as the program starts.
    /// They start below what the other hooks take, and so outlast them.
    fn fetch_arguments(&mut self) {
        self.set_pair(CSP, CSTACK_TOP - HOOK_BYTES);
        self.asm.lda_imm(ARGV);
        self.asm.ldx_imm(0);
        self.jsr_hook(HOOK_ARGS);
        self.asm.sta_zp(ARGC);
        self.asm.stx_zp(ARGC + 1);
    }

    fn set_pair(&mut self, pair: u8, value: u16) {
        self.set_place(pair, value, Width::Word);
    }

    fn set_place(&mut self, at: u8, value: u16, width: Width) {
        let [low, high] = value.to_le_bytes();
        self.asm.copy_byte(ByteOperand::Imm(low), at);
        if width == Width::Word {
            self.asm.copy_byte(ByteOperand::Imm(high), at + 1);
        }
    }

    /// The entry goes first so the reset routine can fall into it, and the
    /// overflow routine goes before the first other function that checks the
    /// stack, so that one reaches it with a short branch back.
    fn functions(&mut self, entry_mode: FunctionEntry) {
        let entry = self.program.entry();
        let rest = (0..self.program.functions().len())
            .map(FunctionId::at)
            .filter(|id| id.index() != entry.index());
        let mut said = self.overflow.is_none();
        for id in std::iter::once(entry).chain(rest) {
            // The overflow routine goes before the first function that checks
            // the stack, and moves with it, so that function's check reaches
            // it with a short branch.
            let overflow_first = !said && id != entry && self.reserves[id.index()].is_some();
            if overflow_first {
                self.say_stack_overflow();
                said = true;
            }
            let mode = if id.index() == entry.index() {
                entry_mode
            } else if overflow_first {
                FunctionEntry::AfterOverflow
            } else {
                FunctionEntry::Call
            };
            self.function(id, mode);
        }
        if !said {
            self.say_stack_overflow();
        }
    }

    fn watch_the_stack(&mut self, heap: u16) {
        self.reserves = super::calls::reserves(self.program, &self.routines.callers);
        if self.reserves.iter().any(Option::is_some) {
            self.overflow = Some(Overflow {
                routine: self.asm.label(),
                arguments: self.asm.label(),
                message: self.asm.label(),
            });
        }
        self.split = Some(self.memory().starting_at(heap));
    }

    fn function(&mut self, id: FunctionId, entry: FunctionEntry) {
        let function = self.program.function(id);
        let Some(body) = function.body().filter(|_| self.called[id.index()]) else {
            return;
        };
        let start = self.starts[id.index()];
        self.routines.function = id.index();
        // A call may come from anywhere, even code written later; only
        // falling in from the reset routine, then the one way in, keeps what
        // that routine left in the accumulator.
        if entry == FunctionEntry::FallThrough {
            self.asm.bind(start);
        } else {
            self.asm.bind_reentered(start);
            if entry == FunctionEntry::Call {
                self.asm.movable(start);
            }
        }

        let plan = self.plans[id.index()]
            .as_ref()
            .expect("a body has a frame plan")
            .clone();
        self.frame = plan.frame;
        self.homes = plan.homes;
        if let Some(reserve) = self.reserves[id.index()] {
            self.check_stack(reserve);
        }
        let frame = self.frame;
        if frame > 0 {
            self.adjust_frame(frame, FrameAction::Enter);
            self.reach_frame();
            if self.memory().checks_frames {
                self.check_frames_end();
            }
        }

        // Arguments arrive in fixed pairs, so a callee copies them before
        // anything it calls can overwrite them.
        let params = self.program.values(self.program.region(body).params);
        for (index, &param) in params.to_vec().iter().enumerate() {
            let pair = ARGS + 2 * u8::try_from(index).expect("a few arguments");
            self.commit(param, pair);
        }
        self.region(body);
    }

    fn adjust_frame(&mut self, frame: u16, action: FrameAction) {
        let [low, high] = frame.to_le_bytes();
        self.asm.lda_zp(FP);
        if action == FrameAction::Enter {
            self.asm.sec();
            self.asm.sbc_imm(low);
        } else {
            self.asm.clc();
            self.asm.adc_imm(low);
        }
        self.asm.sta_zp(FP);
        self.asm.lda_zp(FP + 1);
        if action == FrameAction::Enter {
            self.asm.sbc_imm(high);
        } else {
            self.asm.adc_imm(high);
        }
        self.asm.sta_zp(FP + 1);
    }

    fn check_frames_end(&mut self) {
        let overflow = self
            .overflow
            .expect("only recursion needs its frames checked");
        let memory = self.memory();
        self.asm.sec();
        self.asm.lda_zp(FP);
        let [low, high] = memory.frames_end.to_le_bytes();
        self.asm.sbc_imm(low);
        self.asm.lda_zp(FP + 1);
        self.asm.sbc_imm(high);
        self.asm.branch(Cc::NoCarry, overflow.routine);
    }

    /// `S` is the next byte a push writes, so `S + 1` bytes are left.
    ///
    /// The check costs six cycles where the branch reaches, and five bytes.
    fn check_stack(&mut self, reserve: u16) {
        let overflow = self
            .overflow
            .expect("a function that checks has somewhere to say so");
        let kept = super::calls::STACK - self.machine.usable_stack();
        let least = u32::from(reserve).saturating_sub(1) + kept;
        let least = u8::try_from(least).unwrap_or(u8::MAX);
        self.asm.tsx();
        self.asm.cpx_imm(least);
        self.asm.branch(Cc::NoCarry, overflow.routine);
    }

    /// The `jsr` to `write` may push past the stack's end, which only
    /// overwrites return addresses nothing goes back to.
    fn say_stack_overflow(&mut self) {
        let overflow = self.overflow.expect("a routine to write");
        self.asm.bind_reentered(overflow.routine);
        self.asm.movable(overflow.routine);
        if !self.machine.has_streams() {
            self.asm.lda_imm(STACK_OVERFLOW_STATUS);
            self.asm.jmp_abs(self.machine.exit_address());
            return;
        }
        self.asm.lda_imm_half(overflow.arguments, Half::Low);
        self.asm.sta_zp(CSP);
        self.asm.lda_imm_half(overflow.arguments, Half::High);
        self.asm.sta_zp(CSP + 1);
        let length = u8::try_from(STACK_OVERFLOW_MESSAGE.len()).expect("a short message");
        self.asm.lda_imm(length);
        self.asm.ldx_imm(0);
        self.jsr_hook(HOOK_WRITE);
        self.asm.lda_imm(STACK_OVERFLOW_STATUS);
        self.asm.jmp_abs(self.machine.exit_address());
    }

    fn emit_overflow_message(&mut self) {
        let Some(overflow) = self.overflow else {
            return;
        };
        self.asm.bind(overflow.arguments);
        if !self.machine.has_streams() {
            self.asm.bind(overflow.message);
            return;
        }
        self.asm.movable(overflow.arguments);
        self.asm.address_word(overflow.message);
        self.asm.word(STDERR);
        self.asm.bind(overflow.message);
        self.asm.bytes(STACK_OVERFLOW_MESSAGE);
    }

    /// A frame over a page has slots `FP` cannot reach with `Y`, so each page
    /// past the first gets its own pair.
    fn reach_frame(&mut self) {
        for page in 1..self.frame.div_ceil(256) {
            let page = u8::try_from(page).expect("a frame of a few pages");
            let pair = Self::page(page);
            self.asm.lda_zp(FP);
            self.asm.sta_zp(pair);
            self.asm.lda_zp(FP + 1);
            self.asm.clc();
            self.asm.adc_imm(page);
            self.asm.sta_zp(pair + 1);
        }
    }

    const fn page(page: u8) -> u8 {
        if page == 0 { FP } else { FQ + 2 * (page - 1) }
    }

    const fn slot(offset: u16) -> SlotAddress {
        let [low, high] = offset.to_le_bytes();
        SlotAddress {
            base: Self::page(high),
            index: low,
        }
    }

    fn count_readers(&mut self, values: &[ValueId], uses: &[u32]) {
        for &value in values {
            self.unread[value.index()] = uses[value.index()] == 0;
            self.read_once[value.index()] = uses[value.index()] == 1;
        }
    }

    /// The most used values get zero-page pairs, at three cycles to a frame
    /// slot's twenty, and use is counted per loop depth so that an inner loop
    /// outbids straight-line code for the pairs.
    fn plan(&mut self, body: RegionId) -> Result<Plan, String> {
        let mut weight = vec![0u64; self.program.values_count()];
        let mut uses = vec![0u32; self.program.values_count()];
        let mut values = Vec::new();
        self.survey(body, 0, &mut weight, &mut uses, &mut values);

        // Value numbers are unique across the program, so what one function
        // marks cannot be mistaken for another's.
        self.mark(body, &uses);
        self.mark_fetched(body, &uses);
        self.count_readers(&values, &uses);
        self.settled = false;
        self.narrow_counts(body, &mut Vec::new(), &uses);
        self.alias_region(body);
        self.settled = true;
        let mut shared = self.share(body);
        let mut spans = self.spans(body);
        self.join_in_place(body, &spans, &mut shared);

        // A fused comparison's result is in the flags and a shared value
        // lives in its parameter's place, so neither needs a place of its
        // own, and a shared value's weight belongs to its parameter.
        let Rooted { shared, with } = rooted(&shared);
        for &Sharing { value, with: param } in &shared {
            weight[param.index()] += weight[value.index()];
        }
        values.retain(|value| !self.fused.contains(&value.index()) && !with.contains_key(value));
        values.sort_by_key(|value| (core::cmp::Reverse(weight[value.index()]), value.index()));

        // A shared value lives where its partner does, so the place must
        // outlast both; if a call outlives either, it outlives the pair.
        for &Sharing { value, with: param } in &shared {
            let (first, last) = (spans.first[value.index()], spans.last[value.index()]);
            if first <= last {
                spans.touch(param, first);
                spans.touch(param, last);
            }
        }
        let reserved = self.reserve_bases(&spans);
        values.retain(|value| !self.unbuilt[value.index()]);
        let mut plan = self.assign_places(&values, &spans, reserved)?;
        for Sharing { value, with: param } in shared {
            self.source[value.index()] = self.source[param.index()];
            self.framed[value.index()] = self.framed[param.index()];
            if self.framed[param.index()] {
                plan.slotted.push(value);
            }
        }
        self.lend(&spans, &mut plan);
        Ok(plan)
    }

    /// A function that never calls itself has one call live at most, so its
    /// frame can lie at a fixed address in the zero page rather than on the
    /// stack, past every frame a chain of calls to it holds at once. Its
    /// slots become pairs, read in three cycles rather than some twenty, and
    /// it neither moves `FP` nor checks the stack for them. A frame that does
    /// not fit what is left of the zero page stays on the stack.
    fn fix_frames(&mut self) {
        let offsets = super::calls::fixed_offsets(self.program, &self.frame_sizes());
        let room = 0x100 - u32::from(FIXED_FRAMES);
        for (plan, offset) in self.plans.iter_mut().zip(offsets) {
            let (Some(plan), Some(offset)) = (plan.as_mut(), offset) else {
                continue;
            };
            if plan.frame == 0 || offset + u32::from(plan.frame) > room {
                continue;
            }
            let base = FIXED_FRAMES + u8::try_from(offset).expect("within the zero page");
            for &value in &plan.slotted {
                if let Source::Slot(slot) = self.source[value.index()] {
                    let slot = u8::try_from(slot).expect("within the zero page");
                    self.source[value.index()] = Source::Home(base + slot);
                    self.framed[value.index()] = false;
                }
            }
            plan.frame = 0;
        }
        // A slot copied to a pair around a loop is already a pair.
        let framed = &self.framed;
        self.kept_slots
            .retain(|kept| kept.values.iter().all(|value| framed[value.index()]));
    }

    /// A frame read costs some twenty cycles to a pair's three, and a value
    /// computed before a loop that calls nothing and never written in it can
    /// be copied on the way in, with nothing written back.
    fn lend(&mut self, spans: &Spans, plan: &mut Plan) {
        let mut loops = spans.loops.clone();
        // Outer loops go first, so an inner one finds what is already kept.
        loops.sort_by_key(|&LoopSpan { span, .. }| core::cmp::Reverse(span.last - span.first));
        let mut homes = std::mem::take(&mut self.home_spans);
        let mut outer: Vec<(Span, u16)> = Vec::new();
        for LoopSpan { body, span } in loops {
            if spans.calls_within(span) {
                continue;
            }
            let mut read: Vec<SlotReads> = Vec::new();
            let mut written: Vec<u16> = Vec::new();
            self.frame_reads(body, &mut read, &mut written);
            read.retain(|reads| {
                !written.contains(&reads.slot)
                    && !outer.iter().any(|&(kept_over, kept)| {
                        kept == reads.slot
                            && kept_over.first <= span.first
                            && span.last <= kept_over.last
                    })
            });
            // The most read slots go first, since the pairs may run out.
            read.sort_by_key(|reads| (core::cmp::Reverse(reads.values.len()), reads.slot));
            for SlotReads { slot, mut values } in read {
                let Some(at) = free(&mut homes, span, usize::from(HOME_COUNT)) else {
                    break;
                };
                let pair = HOMES + 2 * u8::try_from(at).expect("fewer pairs than a byte counts");
                if at == plan.homes.len() {
                    plan.homes.push(pair);
                }
                values.sort_unstable_by_key(|value| value.index());
                values.dedup();
                outer.push((span, slot));
                self.kept_slots.push(KeptSlot {
                    body,
                    slot,
                    pair,
                    values,
                });
            }
        }
    }

    /// A value stays unbuilt only if nothing reads it but a load or store
    /// reaching through it or another unbuilt value, so a part two addresses
    /// share is built for neither, while one read by anything else still is.
    fn mark_unbuilt(&mut self, body: RegionId, mut through: Vec<ValueId>) {
        if through.is_empty() {
            return;
        }
        let program = self.program;
        let (mut ops, mut outgoing, mut loop_params) = (Vec::new(), Vec::new(), Vec::new());
        collect_loop_contents(program, body, &mut ops, &mut outgoing, &mut loop_params);
        through.retain(|value| !outgoing.contains(value));
        loop {
            let before = through.len();
            for &(op, results) in &ops {
                let reaches = |value: ValueId| {
                    matches!(*op, Op::Load { address, .. } if address == value)
                        || matches!(*op, Op::Store { address, value: stored, .. }
                            if address == value && stored != value)
                };
                let unbuilt = matches!(results, [result] if through.contains(result));
                if unbuilt {
                    continue;
                }
                for read in program.operands(op) {
                    if !(reaches(read) && self.reached[read.index()].is_some()) {
                        through.retain(|&value| value != read);
                    }
                }
            }
            if through.len() == before {
                break;
            }
        }
        for value in through {
            self.unbuilt[value.index()] = true;
        }
    }

    /// Base pairs are reserved before any value gets a pair, for at most half
    /// the pairs, because a base pair saves two sums per iteration, which is
    /// more than any value saves by living in one.
    fn reserve_bases(&mut self, spans: &Spans) -> Vec<Vec<Span>> {
        let mut homes: Vec<Vec<Span>> = Vec::new();
        for &LoopSpan { body, span } in &spans.loops {
            if spans.calls_within(span) {
                continue;
            }
            let mut through = Vec::new();
            for reach in self.reach(body) {
                let Some(at) = free(&mut homes, span, usize::from(HOME_COUNT) / 2) else {
                    break;
                };
                let pair = pair_at(at);
                self.reached[reach.address.index()] = Some(Reached {
                    pair,
                    index: reach.index,
                    scale: reach.scale,
                    least: reach.least,
                });
                through.extend(reach.through);
                self.bases.push(Base {
                    body,
                    pair,
                    fixed: reach.fixed,
                    least: reach.least,
                });
            }
            self.mark_unbuilt(body, through);
        }
        homes
    }

    /// An element's address costs two 16-bit sums per iteration, forty
    /// cycles, where `(pair),y` costs none with the list's address and start
    /// in the pair and the element's index in `Y`.
    #[expect(
        clippy::too_many_lines,
        reason = "one walk of a loop's instructions, with what it asks of them"
    )]
    fn reach(&self, body: RegionId) -> Vec<Reach> {
        let program = self.program;
        let (mut ops, mut outgoing) = (Vec::new(), Vec::new());
        let mut loop_params = program.values(program.region(body).params).to_vec();
        collect_loop_contents(program, body, &mut ops, &mut outgoing, &mut loop_params);
        // Most loops load and store nothing, so check that before counting.
        if !ops
            .iter()
            .any(|(op, _)| matches!(op, Op::Load { .. } | Op::Store { .. }))
        {
            return Vec::new();
        }
        // These are computed once because every term of every address needs
        // them.
        let mut makers: rustc_hash::FxHashMap<ValueId, usize> = rustc_hash::FxHashMap::default();
        let mut read: rustc_hash::FxHashMap<ValueId, usize> = rustc_hash::FxHashMap::default();
        for (at, &(op, results)) in ops.iter().enumerate() {
            for &result in results {
                makers.insert(result, at);
            }
            for value in program.operands(op) {
                *read.entry(value).or_default() += 1;
            }
        }
        for &value in &outgoing {
            *read.entry(value).or_default() += 1;
        }
        let definition = |value: ValueId| makers.get(&value).map(|&at| &ops[at]);
        let is_inside =
            |value: ValueId| makers.contains_key(&value) || loop_params.contains(&value);
        let readers = |value: ValueId| read.get(&value).copied().unwrap_or(0);
        let mut found: Vec<Reach> = Vec::new();
        for &(op, _) in &ops {
            let (Op::Load { address, .. } | Op::Store { address, .. }) = *op else {
                continue;
            };
            if self.reached[address.index()].is_some()
                || found.iter().any(|reach| reach.address == address)
            {
                continue;
            }
            let Some(offsets) =
                byte_reads(program, &ops, address).filter(|_| !outgoing.contains(&address))
            else {
                continue;
            };
            let mut reach = Reach {
                address,
                index: address,
                scale: 0,
                fixed: Vec::new(),
                through: Vec::new(),
                least: 0,
            };
            let loop_ = Within {
                definition: &definition,
                is_inside: &is_inside,
                readers: &readers,
            };
            let ok = self.decompose_sum(address, 0, &loop_, &mut reach);
            if !ok || reach.index == address {
                continue;
            }
            let least = *offsets.iter().min().expect("a reader");
            let most = *offsets.iter().max().expect("a reader");
            // `Y` is the byte plus each offset past the least, and must not
            // wrap.
            let far = self
                .at_most(reach.index)
                .map_or(255, |high| high.min(255) << reach.scale);
            if most - least > 3 || far + u64::from(most - least) > 255 {
                continue;
            }
            reach.least = least;
            found.push(reach);
        }
        found
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each thing an address may be made of, one after another"
    )]
    fn decompose_sum(
        &self,
        value: ValueId,
        up: u16,
        loop_: &Within<'_, '_>,
        reach: &mut Reach,
    ) -> bool {
        if matches!(
            self.source[value.index()],
            Source::Const(_) | Source::Addr(_)
        ) {
            reach.fixed.push(Term {
                value,
                width: Width::Word,
                up,
            });
            return true;
        }
        let mut from = value;
        let mut seen = Vec::new();
        while (loop_.is_inside)(from) {
            // A conversion that only the sum reads is not emitted either.
            if (loop_.readers)(from) == 1 {
                seen.push(from);
            }
            let Some(next) = self.alias[from.index()] else {
                break;
            };
            from = next;
        }
        if !(loop_.is_inside)(from) {
            reach.through.extend(seen);
            reach.fixed.push(Term {
                value: from,
                width: place_width(self.is_wide(value)),
                up,
            });
            return true;
        }
        if !self.is_wide(value)
            && bits(self.program.class(value)) > 0
            && reach.index == reach.address
        {
            reach.index = value;
            reach.scale = up;
            return true;
        }
        // Whether this value is emitted is decided once every address is
        // known: it is not if only values that are not emitted read it.
        reach.through.push(value);
        if let Some(from) = self.alias[value.index()] {
            return self.decompose_sum(from, up, loop_, reach);
        }
        match (loop_.definition)(value).map(|&(op, _)| op) {
            Some(&Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) => {
                self.decompose_sum(left, up, loop_, reach)
                    && self.decompose_sum(right, up, loop_, reach)
            }
            Some(&Op::Shift {
                direction: Direction::Up,
                value,
                by,
            }) if up + by < 8 => self.decompose_sum(value, up + by, loop_, reach),
            _ => false,
        }
    }

    fn framed_at(&self, value: ValueId) -> Option<u16> {
        match self.source[value.index()] {
            Source::Slot(slot)
                if self.framed[value.index()] && bits(self.program.class(value)) > 0 =>
            {
                Some(slot)
            }
            _ => None,
        }
    }

    fn frame_reads(&self, region: RegionId, read: &mut Vec<SlotReads>, written: &mut Vec<u16>) {
        let program = self.program;
        let mut reading = |value: ValueId| {
            if let Some(slot) = self.framed_at(value) {
                note_read(read, slot, value);
            }
        };
        // A conversion that shares its operand's place writes nothing, and
        // reading it reads that place.
        let lives_there = |value: ValueId| {
            self.alias[value.index()].is_some_and(|from| self.same_place(from, value))
        };
        for &param in program.values(program.region(region).params) {
            written.extend(self.framed_at(param));
        }
        for &value in program.outgoing(region) {
            reading(value);
        }
        let mut inner = Vec::new();
        for (op, results) in program.walk(region) {
            inner.extend(nested(op));
            if results
                .first()
                .is_some_and(|result| self.unbuilt[result.index()])
            {
                continue;
            }
            program.operands(op).for_each(&mut reading);
            for &result in results {
                if lives_there(result) {
                    reading(result);
                } else {
                    written.extend(self.framed_at(result));
                }
            }
        }
        for region in inner {
            self.frame_reads(region, read, written);
        }
    }

    fn assign_places(
        &mut self,
        values: &[ValueId],
        spans: &Spans,
        reserved: Vec<Vec<Span>>,
    ) -> Result<Plan, String> {
        let mut plan = Plan::default();
        let mut homes = reserved;
        plan.homes = (0..homes.len()).map(pair_at).collect();
        let mut slots: Vec<Vec<Span>> = Vec::new();
        for &value in values {
            let span = spans.span(value);
            // A callee uses the same pairs, so a value that lives across a
            // call goes in the frame, which a callee cannot reach.
            let home = if spans.crosses_call(value) {
                None
            } else if homes.len() < usize::from(HOME_COUNT) {
                homes.push(vec![span]);
                Some(homes.len() - 1)
            } else {
                free(&mut homes, span, 0)
            };
            if let Some(at) = home {
                let pair = HOMES + 2 * u8::try_from(at).expect("fewer pairs than a byte counts");
                if at == plan.homes.len() {
                    plan.homes.push(pair);
                }
                self.source[value.index()] = Source::Home(pair);
                continue;
            }
            let at = free(&mut slots, span, usize::MAX).expect("a slot with no limit");
            let Ok(slot) = u16::try_from(2 * at) else {
                continue;
            };
            plan.frame = plan.frame.max(slot + 2);
            self.source[value.index()] = Source::Slot(slot);
            self.framed[value.index()] = true;
            plan.slotted.push(value);
        }
        self.home_spans = homes;
        if slots.len() > MOST_SLOTS {
            return Err(format!(
                "frame exceeds {} bytes: {} values need slots beyond the zero page at once, but only {MOST_SLOTS} fit",
                2 * MOST_SLOTS,
                slots.len()
            ));
        }
        Ok(plan)
    }

    fn survey(
        &mut self,
        region: RegionId,
        depth: u32,
        weight: &mut [u64],
        uses: &mut [u32],
        values: &mut Vec<ValueId>,
    ) {
        let program = self.program;
        let each = 1u64 << (2 * depth.min(8));
        for &param in program.values(program.region(region).params) {
            values.push(param);
            weight[param.index()] += each;
        }

        for (op, results) in program.walk(region) {
            let settled = match *op {
                Op::Constant { value, .. } => {
                    self.source[results[0].index()] = Source::Const(value);
                    true
                }
                Op::AddressOf(data) => {
                    self.source[results[0].index()] = Source::Addr(data);
                    true
                }
                Op::Convert { value } => {
                    self.number_read(value, results[0]);
                    false
                }
                _ => false,
            };
            if !settled {
                for &result in results {
                    values.push(result);
                    weight[result.index()] += each;
                }
            }
            program.operands(op).for_each(|value| {
                weight[value.index()] += each;
                uses[value.index()] += 1;
            });
        }
        for &value in program.outgoing(region) {
            weight[value.index()] += each;
            uses[value.index()] += 1;
        }

        self.survey_within(region, depth, weight, uses, values);
    }

    /// Nested regions are surveyed after the enclosing scan, not during it.
    ///
    /// A loop body weighs more because everything in it runs more than once.
    fn survey_within(
        &mut self,
        region: RegionId,
        depth: u32,
        weight: &mut [u64],
        uses: &mut [u32],
        values: &mut Vec<ValueId>,
    ) {
        for op in self.program.ops(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.survey(then_region, depth, weight, uses, values);
                    self.survey(else_region, depth, weight, uses, values);
                }
                Op::Loop { body, .. } => self.survey(body, depth + 1, weight, uses, values),
                _ => {}
            }
        }
    }

    /// Spans follow the order in which the function is emitted.
    fn spans(&self, body: RegionId) -> Spans {
        let count = self.program.values_count();
        let mut spans = Spans {
            first: vec![usize::MAX; count],
            last: vec![0; count],
            calls: Vec::new(),
            loops: Vec::new(),
        };
        let mut at = 0;
        self.span_region(body, &[], &mut at, &mut spans);
        spans
    }

    /// What `op` reads is live at `at`, and so is the address of a read
    /// it takes where the read lies.
    fn touch_operands(&self, op: &Op, at: usize, spans: &mut Spans) {
        for value in self.program.operands(op) {
            spans.touch(value, at);
            if let Some(Deferred::Fetched(address, ..)) = self.deferred[value.index()] {
                spans.touch(address, at);
            }
        }
    }

    fn span_region(&self, region: RegionId, params: &[ValueId], at: &mut usize, spans: &mut Spans) {
        let program = self.program;
        for &param in program.values(program.region(region).params) {
            spans.touch(param, *at);
        }
        let steps: Vec<(&Op, &[ValueId])> = program.walk(region).collect();
        for index in self.order(region, params) {
            let (op, results) = steps[index];
            *at += 1;
            for &result in results {
                spans.touch(result, *at);
            }
            self.touch_operands(op, *at, spans);
            match *op {
                Op::Call { function, .. } if program.function(function).body().is_some() => {
                    spans.calls.push(*at);
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.span_region(then_region, params, at, spans);
                    self.span_region(else_region, params, at, spans);
                }
                Op::Loop { body, .. } => {
                    let from = *at;
                    let inner = program.values(program.region(body).params).to_vec();
                    self.span_region(body, &inner, at, spans);
                    spans.add_loop(body, from, *at);
                }
                _ => {}
            }
        }
        *at += 1;
        for &value in program.outgoing(region) {
            spans.touch(value, *at);
        }
    }

    /// A loop parameter that starts within a byte and is carried only under a
    /// test that it is below 256 fits a byte, whatever its class says; its
    /// place still holds two, since its next value can reach 256 there.
    fn narrow_counts(&mut self, region: RegionId, small: &mut Vec<ValueId>, uses: &[u32]) {
        let program = self.program;
        let mut tests: Vec<(ValueId, ValueId)> = Vec::new();
        for (op, results) in program.walk(region) {
            match *op {
                Op::Compare {
                    relation: Relation::Less,
                    left,
                    right,
                } if self.is_within(right, 256) => tests.push((results[0], left)),
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    // A value tested below 256 fits a byte only within the
                    // branch taken when the test holds.
                    let found = tests
                        .iter()
                        .find_map(|&(test, left)| (test == condition).then_some(left));
                    small.extend(found);
                    self.narrow_counts(then_region, small, uses);
                    if found.is_some() {
                        small.pop();
                    }
                    self.narrow_counts(else_region, small, uses);
                }
                Op::Loop { initial, body } => {
                    self.narrow_loop(program.values(initial), body, small, uses);
                    self.narrow_counts(body, small, uses);
                }
                _ => {}
            }
        }
    }

    fn narrow_loop(
        &mut self,
        initial: &[ValueId],
        body: RegionId,
        small: &[ValueId],
        uses: &[u32],
    ) {
        let program = self.program;
        let mut path = Vec::new();
        if continues(program, body) != 1 || !path_to_continue(program, body, &mut path) {
            return;
        }
        let Step {
            region: innermost, ..
        } = *path.last().expect("a path to the continue");
        let carried = program.outgoing(innermost).to_vec();
        let params = program.values(program.region(body).params).to_vec();
        for (slot, (&param, &next)) in params.iter().zip(&carried).enumerate() {
            let starts_within = initial
                .get(slot)
                .is_some_and(|&start| self.is_within(start, 255) || small.contains(&start));
            if bits(program.class(param)) > 8
                && starts_within
                && tested_below(program, &path, next, |limit| self.is_within(limit, 256))
            {
                self.needs[param.index()] = self.needs[param.index()].min(8);
                self.narrowed_counts[param.index()] = true;
                // A next value that only the test and the `continue` read,
                // where the low byte settles the test, fits a byte as well.
                let settled = |limit| low_settles(program, Relation::Less, next, limit).is_some();
                if uses[next.index()] == 2 && tested_below(program, &path, next, settled) {
                    self.needs[next.index()] = self.needs[next.index()].min(8);
                }
            }
        }
    }

    /// A constant count passed to its loop starts at that constant, whatever
    /// range its class allows.
    fn number_read(&mut self, value: ValueId, result: ValueId) {
        let facts = self.program.class(result).facts();
        if let (Source::Const(known), Some(facts)) = (self.source[value.index()], facts)
            && facts.low <= known
            && facts.high.is_none_or(|high| known <= high)
        {
            self.numbers[result.index()] = Some(known);
        }
    }

    fn is_within(&self, value: ValueId, most: u64) -> bool {
        self.at_most(value).is_some_and(|high| high <= most)
    }

    fn at_most(&self, value: ValueId) -> Option<u64> {
        if let Source::Const(known) = self.source[value.index()] {
            return Some(known);
        }
        if let Some(known) = self.numbers[value.index()] {
            return Some(known);
        }
        self.program
            .class(value)
            .facts()
            .and_then(|facts| facts.high)
    }

    /// A conversion that drops nothing stored and needs nothing missing may
    /// share its operand's place.
    fn carried_over(&self, op: &Op, result: ValueId) -> Option<ValueId> {
        if let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = *op
        {
            return self.added_whole_bytes(left, right, result);
        }
        let Op::Convert { value } = *op else {
            return None;
        };
        let kept = bits(self.program.class(result));
        if kept == 0 || bits(self.program.class(value)) == 0 {
            return None;
        }
        let whole = if kept >= self.stored(value) {
            // Nothing is truncated, and only a one-byte place read as two
            // bytes would still need its high byte cleared.
            !self.is_wide(result) || self.is_wide(value)
        } else {
            // Truncating at a byte boundary only skips the bytes above it.
            kept.is_multiple_of(8)
        };
        whole.then_some(value)
    }

    /// Adding a constant multiple of 256 leaves the low byte unchanged; a
    /// wrapping byte decrement is written as adding 256 before subtracting 1.
    fn added_whole_bytes(&self, left: ValueId, right: ValueId, result: ValueId) -> Option<ValueId> {
        let whole_bytes = |value: ValueId| matches!(self.source[value.index()], Source::Const(known) if known % 256 == 0);
        let kept = if whole_bytes(right) {
            left
        } else if whole_bytes(left) {
            right
        } else {
            return None;
        };
        (!self.is_wide(result) && bits(self.program.class(kept)) > 0).then_some(kept)
    }

    fn origin(&self, value: ValueId) -> ValueId {
        let mut value = value;
        while let Some(from) = self.alias[value.index()] {
            value = from;
        }
        value
    }

    fn alias_region(&mut self, region: RegionId) {
        let program = self.program;
        for (op, results) in program.walk(region) {
            match *op {
                Op::Convert { .. }
                | Op::Binary {
                    op: Binary::Add, ..
                } => {
                    self.alias[results[0].index()] = self.carried_over(op, results[0]);
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.alias_region(then_region);
                    self.alias_region(else_region);
                    for (slot, &result) in results.iter().enumerate() {
                        self.alias[result.index()] =
                            self.common_result(slot, result, [then_region, else_region]);
                    }
                }
                Op::Loop { body, .. } => self.alias_region(body),
                _ => {}
            }
        }
    }

    /// A record with one field changed down one arm and none down the other
    /// yields its other fields unchanged, so they need no moves or places.
    fn common_result(&self, slot: usize, result: ValueId, arms: [RegionId; 2]) -> Option<ValueId> {
        let program = self.program;
        let kept = bits(program.class(result));
        let is_alias_of = |value: ValueId, named: ValueId| {
            let mut value = Some(value);
            while let Some(at) = value {
                if at == named {
                    return true;
                }
                value = self.alias[at.index()];
            }
            false
        };
        let arm_results: Vec<(RegionId, ValueId)> = arms
            .into_iter()
            .filter(|&arm| self.yields(arm))
            .filter_map(|arm| Some((arm, *program.outgoing(arm).get(slot)?)))
            .collect();
        let mut named = arm_results.first().map(|&(_, value)| value);
        while let Some(value) = named {
            let fits = bits(program.class(value)) == kept
                && !matches!(
                    self.source[self.origin(value).index()],
                    Source::Const(_) | Source::Addr(_)
                )
                && arm_results.iter().all(|&(arm, arm_result)| {
                    is_alias_of(arm_result, value) && !is_written_in(program, arm, value)
                });
            if fits {
                return Some(value);
            }
            named = self.alias[value.index()];
        }
        None
    }

    fn reads_place(&self, op: &Op, param: ValueId) -> bool {
        let program = self.program;
        program.operands(op).any(|read| self.origin(read) == param)
            || match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region_reads_place(then_region, param)
                        || self.region_reads_place(else_region, param)
                }
                Op::Loop { body, .. } => self.region_reads_place(body, param),
                _ => false,
            }
    }

    fn region_reads_place(&self, region: RegionId, param: ValueId) -> bool {
        let program = self.program;
        program
            .outgoing(region)
            .iter()
            .any(|&value| self.origin(value) == param)
            || program
                .ops(region)
                .iter()
                .any(|op| self.reads_place(op, param))
    }

    /// A value that only the `continue` reads can be computed last.
    fn deferred(&self, region: RegionId) -> Vec<Vec<usize>> {
        let program = self.program;
        let Some(terminator) = program.region(region).terminator else {
            return Vec::new();
        };
        if terminator.exit != Exit::Continue {
            return Vec::new();
        }
        let carried = program.values(terminator.values);
        let ops = program.ops(region);
        let results: Vec<&[ValueId]> = program.walk(region).map(|(_, results)| results).collect();
        let reader = |value: ValueId| -> Option<usize> {
            let mut readers = (0..ops.len()).filter(|&at| op_reads(program, &ops[at], value));
            let only = readers.next()?;
            (readers.next().is_none() && program.operands(&ops[only]).any(|read| read == value))
                .then_some(only)
        };
        (0..ops.len())
            .filter_map(|index| {
                let (Op::Binary { .. }, [value]) = (&ops[index], results[index]) else {
                    return None;
                };
                let mut unit = vec![index];
                let mut value = *value;
                while !carried.contains(&value) {
                    let next = reader(value)?;
                    let [converted] = results[next] else {
                        return None;
                    };
                    if self.alias[converted.index()] != Some(value) {
                        return None;
                    }
                    unit.push(next);
                    value = *converted;
                }
                let read_elsewhere = ops.iter().any(|op| op_reads(program, op, value));
                (!read_elsewhere).then_some(unit)
            })
            .collect()
    }

    /// A deferred definition that overwrites a loop parameter goes after every
    /// other that still reads it, so the parameter and its next value can
    /// share a place.
    fn order(&self, region: RegionId, params: &[ValueId]) -> Vec<usize> {
        // This is cached because every walk in emission order needs it, and
        // it does not change once conversions are known.
        if let Some(known) = self.orders.borrow().get(&region) {
            return known.clone();
        }
        let order = self.ordered(region, params);
        if self.settled {
            self.orders.borrow_mut().insert(region, order.clone());
        }
        order
    }

    fn ordered(&self, region: RegionId, params: &[ValueId]) -> Vec<usize> {
        let program = self.program;
        let mut deferred = self.deferred(region);
        let ops = program.ops(region);
        let results: Vec<&[ValueId]> = program.walk(region).map(|(_, results)| results).collect();
        let carried = program.outgoing(region);

        let overwrites = |unit: &[usize]| -> Option<ValueId> {
            let [value] = results[*unit.last()?] else {
                return None;
            };
            let slot = carried.iter().position(|carried| carried == value)?;
            params.get(slot).copied()
        };
        for _ in 0..deferred.len() {
            let clash = (0..deferred.len()).find_map(|a| {
                let param = overwrites(&deferred[a])?;
                let b = (a + 1..deferred.len()).find(|&b| {
                    deferred[b]
                        .iter()
                        .any(|&at| self.reads_place(&ops[at], param))
                })?;
                Some((a, b))
            });
            let Some((a, b)) = clash else { break };
            let moved = deferred.remove(a);
            deferred.insert(b, moved);
        }

        let late: Vec<usize> = deferred.into_iter().flatten().collect();
        let mut order: Vec<usize> = (0..ops.len()).filter(|i| !late.contains(i)).collect();
        order.extend(late);
        self.sunk(region, params, order)
    }

    fn find_computation(&self, region: RegionId, value: ValueId) -> Option<Vec<usize>> {
        let program = self.program;
        let ops = program.ops(region);
        let results: Vec<&[ValueId]> = program.walk(region).map(|(_, results)| results).collect();
        let mut index = results.iter().position(|results| *results == [value])?;
        let mut unit = vec![index];
        while let Some(from) = self.alias[results[index][0].index()] {
            let before = results.iter().position(|results| *results == [from])?;
            let read_once = ops
                .iter()
                .enumerate()
                .all(|(at, op)| at == index || !op_reads(program, op, from))
                && !program.outgoing(region).contains(&from);
            if !read_once {
                return None;
            }
            unit.push(before);
            index = before;
        }
        unit.reverse();
        matches!(ops[index], Op::Binary { .. }).then_some(unit)
    }

    /// Arithmetic that reads no other loop parameter also moves up to a test
    /// that reads it: stepping a byte in place leaves the flags showing
    /// whether the result is zero, and code between would lose them.
    fn sink(
        &self,
        region: RegionId,
        descended: usize,
        value: ValueId,
        param: ValueId,
        params: &[ValueId],
    ) -> Option<Sunk> {
        let program = self.program;
        let ops = program.ops(region);
        let unit = self.find_computation(region, value)?;
        let last = *unit.last().expect("a unit has its arithmetic");
        let mut before = (last + 1..=descended.min(ops.len() - 1))
            .find(|&at| op_reads(program, &ops[at], value))?;
        // A comparison whose flags feed the next branch stays beside it.
        if before > 0
            && matches!(ops[before - 1], Op::Compare { .. })
            && matches!(ops[before], Op::If { condition, .. }
                if program.walk(region).nth(before - 1).is_some_and(|(_, results)| results == [condition]))
        {
            before -= 1;
        }
        let still_read = (unit[0] + 1..before)
            .filter(|at| !unit.contains(at))
            .any(|at| self.reads_place(&ops[at], param));
        let tested = matches!(ops[before], Op::Compare { .. })
            && op_reads(program, &ops[before], value)
            && !params.iter().any(|&other| {
                other != param && unit.iter().any(|&at| self.reads_place(&ops[at], other))
            });
        (before > last && (still_read || tested)).then_some(Sunk {
            before,
            unit,
            param,
        })
    }

    fn sinking(&self, region: RegionId, params: &[ValueId]) -> Vec<Sunk> {
        let program = self.program;
        // Only the loop's own body moves. Code inside a branch of it is
        // either on the path to the `continue` or not, and is deferred there.
        let mut path = Vec::new();
        if params.is_empty()
            || program.values(program.region(region).params) != params
            || !path_to_continue(program, region, &mut path)
            || path.len() < 2
        {
            return Vec::new();
        }
        let Step {
            region: innermost, ..
        } = *path.last().expect("a path to the continue");
        let descended = path[0].descended;
        let ops = program.ops(region);
        let mut tested = None;
        let mut moved: Vec<Sunk> = program
            .outgoing(innermost)
            .iter()
            .zip(params)
            .filter_map(|(&value, &param)| {
                let sunk = self.sink(region, descended, value, param, params)?;
                if matches!(ops[sunk.before], Op::Compare { .. })
                    && op_reads(program, &ops[sunk.before], value)
                {
                    tested = Some(param);
                }
                Some(sunk)
            })
            .collect();
        self.tested_last(ops, &mut moved, tested);
        self.overwriters_after(ops, &mut moved);
        moved
    }

    fn overwriters_after(&self, ops: &[Op], moved: &mut Vec<Sunk>) {
        for _ in 0..moved.len() {
            let clash = (0..moved.len()).find_map(|a| {
                let Sunk { before, param, .. } = moved[a];
                let b = (a + 1..moved.len()).find(|&b| {
                    moved[b].before == before
                        && moved[b]
                            .unit
                            .iter()
                            .any(|&at| self.reads_place(&ops[at], param))
                })?;
                Some((a, b))
            });
            let Some((a, b)) = clash else { break };
            let unit = moved.remove(a);
            moved.insert(b, unit);
        }
    }

    /// A byte stepped in place leaves the flags showing whether it reached
    /// zero, and those flags then serve as the test.
    fn tested_last(&self, ops: &[Op], moved: &mut Vec<Sunk>, tested: Option<ValueId>) {
        let Some(at) = moved.iter().position(|sunk| Some(sunk.param) == tested) else {
            return;
        };
        let Sunk {
            before, ref unit, ..
        } = moved[at];
        let free = moved.iter().all(|other| {
            Some(other.param) == tested
                || other.before != before
                || !unit
                    .iter()
                    .any(|&at| self.reads_place(&ops[at], other.param))
        });
        if free {
            let last = moved.remove(at);
            moved.push(last);
        }
    }

    /// A next value computed late follows every reader of the parameter and
    /// so can share its place; a comparison that sets the flags for the
    /// branch after it stays beside that branch.
    fn sunk(&self, region: RegionId, params: &[ValueId], order: Vec<usize>) -> Vec<usize> {
        let moved = self.sinking(region, params);
        if moved.is_empty() {
            return order;
        }
        let lifted: Vec<usize> = moved.iter().flat_map(|sunk| sunk.unit.clone()).collect();
        let mut sunk = Vec::with_capacity(order.len());
        for index in order {
            if lifted.contains(&index) {
                continue;
            }
            for moving in &moved {
                if moving.before == index {
                    sunk.extend(&moving.unit);
                }
            }
            sunk.push(index);
        }
        sunk
    }

    /// Arithmetic reads both low bytes before it writes the low result, so
    /// it may share a place with its own operands.
    fn share(&self, region: RegionId) -> Vec<Sharing> {
        let program = self.program;
        let mut out: Vec<Sharing> = Vec::new();
        let mut loops = vec![region];
        while let Some(region) = loops.pop() {
            for (op, results) in program.walk(region) {
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => {
                        loops.push(then_region);
                        loops.push(else_region);
                        for &result in results {
                            if let Some(value) = self.alias[result.index()] {
                                self.share_convert(value, result, &mut out);
                            }
                        }
                        self.share_if(results, [then_region, else_region], &mut out);
                    }
                    Op::Loop { body, .. } => {
                        loops.push(body);
                        self.share_any_loop(body, &mut out);
                    }
                    Op::Convert { value } => {
                        self.share_convert(value, results[0], &mut out);
                    }
                    Op::Binary {
                        op: Binary::Add, ..
                    } => {
                        if let Some(value) = self.alias[results[0].index()] {
                            self.share_convert(value, results[0], &mut out);
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// A pair joined from a byte and a byte shifted up by eight lives where
    /// the low byte did, where the join is the only reader of that byte, so
    /// the join writes only the high byte. The low byte shares with nothing
    /// else, since only the pair's high byte is written past it. A pair a
    /// call outlives goes in the frame, and would take the byte there, so
    /// only a pair no call outlives joins its byte.
    fn join_in_place(&self, body: RegionId, spans: &Spans, shared: &mut Vec<Sharing>) {
        let mut joins = Vec::new();
        self.share_joins(body, shared, &mut joins);
        shared.extend(
            joins
                .into_iter()
                .filter(|sharing| !spans.crosses_call(sharing.value)),
        );
    }

    /// Note in `out` each join in `region` that may live where its low byte
    /// does. A low byte computed just before the join is still in `A`
    /// there, and the pair may never be written at all where the next
    /// instruction reads it, so it is left as it is.
    fn share_joins(&self, region: RegionId, shared: &[Sharing], out: &mut Vec<Sharing>) {
        let mut just_written: Option<ValueId> = None;
        for (op, results) in self.program.walk(region) {
            let before = just_written;
            if results.first().is_none_or(|&first| !self.is_joined(first)) {
                just_written = results.first().copied();
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.share_joins(then_region, shared, out);
                    self.share_joins(else_region, shared, out);
                }
                Op::Loop { body, .. } => self.share_joins(body, shared, out),
                _ => {
                    if let Some(low) = self.joined_low(op)
                        && before != Some(low)
                        && self.may_join_where(low, results[0], region, &[shared, out].concat())
                    {
                        out.push(Sharing {
                            value: results[0],
                            with: low,
                        });
                    }
                }
            }
        }
    }

    /// The low byte `op` joins with a byte shifted up by eight, if it is
    /// such a join.
    fn joined_low(&self, op: &Op) -> Option<ValueId> {
        let Op::Binary {
            op: Binary::Or | Binary::Add,
            left,
            right,
        } = *op
        else {
            return None;
        };
        if self.is_joined(left) {
            Some(right)
        } else if self.is_joined(right) {
            Some(left)
        } else {
            None
        }
    }

    /// Whether `value` is a byte shifted up by eight that the instruction
    /// after it joins with a byte below it.
    fn is_joined(&self, value: ValueId) -> bool {
        matches!(self.deferred[value.index()], Some(Deferred::Joined(_)))
    }

    /// Whether the pair `result` may live where `low`, a byte of
    /// `region` it joins, does: the join is the byte's only reader, and the
    /// byte has a place of its own that shares with nothing.
    fn may_join_where(
        &self,
        low: ValueId,
        result: ValueId,
        region: RegionId,
        out: &[Sharing],
    ) -> bool {
        let program = self.program;
        let shares = |value: ValueId| {
            out.iter()
                .any(|sharing| sharing.value == value || sharing.with == value)
        };
        self.read_once[low.index()]
            && self.alias[low.index()].is_none()
            && !program.values(program.region(region).params).contains(&low)
            && !matches!(self.source[low.index()], Source::Const(_) | Source::Addr(_))
            && !shares(low)
            && !shares(result)
    }

    /// A branch's result is read only after the branch and an arm's value is
    /// not read after the arm exits, so they can share a place; both arms
    /// may share, being alternatives rather than a sequence.
    fn share_if(&self, results: &[ValueId], arms: [RegionId; 2], out: &mut Vec<Sharing>) {
        let program = self.program;
        for arm in arms {
            let carried = program.outgoing(arm);
            for (slot, &value) in carried.iter().enumerate() {
                let Some(&result) = results.get(slot) else {
                    continue;
                };
                if value == result
                    || matches!(
                        self.source[value.index()],
                        Source::Const(_) | Source::Addr(_)
                    )
                    || out.iter().any(|sharing| {
                        sharing.value == value || sharing.value == result || sharing.with == value
                    })
                {
                    continue;
                }
                // Share only a value the arm computes and does nothing with
                // but exit; any other value has a reader this check does not
                // know about.
                if !is_written_in(program, arm, value)
                    || carried
                        .iter()
                        .filter(|&&carried_value| carried_value == value)
                        .count()
                        != 1
                    || program
                        .ops(arm)
                        .iter()
                        .any(|op| op_reads(program, op, value))
                {
                    continue;
                }
                out.push(Sharing {
                    value,
                    with: result,
                });
            }
        }
    }

    /// A value is written once, so its place keeps it as long as a conversion
    /// of it is needed; only a loop parameter is written again, and its next
    /// value replaces it early only once nothing reads a conversion of it.
    fn share_convert(&self, value: ValueId, result: ValueId, out: &mut Vec<Sharing>) {
        if self.alias[result.index()] != Some(value)
            || out.iter().any(|sharing| sharing.value == result)
        {
            return;
        }
        // A value known before the program runs has no place to share.
        if matches!(
            self.source[self.origin(value).index()],
            Source::Const(_) | Source::Addr(_)
        ) {
            return;
        }
        out.push(Sharing {
            value: result,
            with: value,
        });
    }

    fn share_any_loop(&self, body: RegionId, out: &mut Vec<Sharing>) {
        if continues(self.program, body) > 1 {
            self.share_loop_paths(body, out);
        } else {
            self.share_loop(body, out);
        }
    }

    fn share_loop(&self, body: RegionId, out: &mut Vec<Sharing>) {
        let program = self.program;
        let params = program.values(program.region(body).params).to_vec();
        if continues(program, body) != 1 {
            return;
        }
        let mut path = Vec::new();
        if !path_to_continue(program, body, &mut path) {
            return;
        }
        let Step {
            region: innermost, ..
        } = *path.last().expect("a path to the continue");
        let carried = program.outgoing(innermost).to_vec();
        // Each region's order is computed once and kept, because it is the
        // same for every parameter and a loop may carry many.
        let mut orders: Vec<RegionOrder> = Vec::new();

        for (slot, &value) in carried.iter().enumerate() {
            let Some(&param) = params.get(slot) else {
                continue;
            };
            if value == param
                || params.contains(&self.origin(value))
                || matches!(
                    self.source[value.index()],
                    Source::Const(_) | Source::Addr(_)
                )
                || out.iter().any(|sharing| sharing.value == value)
            {
                continue;
            }
            // A parameter carried into another's place is still needed,
            // unchanged, when the loop repeats.
            if carried
                .iter()
                .enumerate()
                .any(|(other, &v)| other != slot && self.origin(v) == param)
            {
                continue;
            }
            if let Some(unit) = self.overwrites_safely(&path, &params, value, param, &mut orders) {
                out.extend(unit.into_iter().map(|value| Sharing { value, with: param }));
            }
        }
    }

    /// A loop with several `continue`s shares a parameter's place with
    /// what they carry into it where each carries the parameter itself or
    /// one value, read through conversions that keep its place. That value
    /// is written safely on every path carrying it, and never on a path
    /// carrying the parameter, which would find its place overwritten.
    fn share_loop_paths(&self, body: RegionId, out: &mut Vec<Sharing>) {
        let program = self.program;
        let params = program.values(program.region(body).params);
        let mut paths = Vec::new();
        paths_to_continues(program, body, &mut Vec::new(), &mut paths);
        let carried: Vec<Vec<ValueId>> = paths
            .iter()
            .map(|path| {
                let innermost = path.last().expect("a path to a continue").region;
                program.outgoing(innermost).to_vec()
            })
            .collect();
        let mut orders: Vec<RegionOrder> = Vec::new();
        for (slot, &param) in params.iter().enumerate() {
            let Some((value, origins)) = self.carried_one(&carried, slot, params, out) else {
                continue;
            };
            let mut unit = None;
            let safe = paths.iter().zip(&origins).all(|(path, &origin)| {
                if origin == param {
                    return !self.runs_on(path, value);
                }
                let found = self.overwrites_safely(path, params, value, param, &mut orders);
                let same = found.is_some() && (unit.is_none() || unit == found);
                if same {
                    unit = found;
                }
                same
            });
            if safe && let Some(unit) = unit {
                out.extend(unit.into_iter().map(|value| Sharing { value, with: param }));
            }
        }
    }

    /// The one value other than the parameter at `slot` that the
    /// `continue`s carrying `carried` pass on in its place, with what each
    /// passes there, each read through the conversions that keep its place,
    /// where that value may take the parameter's place.
    fn carried_one(
        &self,
        carried: &[Vec<ValueId>],
        slot: usize,
        params: &[ValueId],
        out: &[Sharing],
    ) -> Option<(ValueId, Vec<ValueId>)> {
        let param = params[slot];
        let origins: Vec<ValueId> = carried
            .iter()
            .map(|values| self.origin(values[slot]))
            .collect();
        let mut values = origins.iter().copied().filter(|&value| value != param);
        let value = values.next()?;
        if values.any(|other| other != value)
            || params.contains(&value)
            || matches!(
                self.source[value.index()],
                Source::Const(_) | Source::Addr(_)
            )
            || out.iter().any(|sharing| sharing.value == value)
        {
            return None;
        }
        // A parameter carried into another's place is still needed,
        // unchanged, when the loop repeats.
        let moved = carried.iter().any(|values| {
            values
                .iter()
                .enumerate()
                .any(|(other, &v)| other != slot && self.origin(v) == param)
        });
        (!moved).then_some((value, origins))
    }

    /// Whether `value` is written on the way along `path`.
    fn runs_on(&self, path: &[Step], value: ValueId) -> bool {
        let program = self.program;
        path.iter().any(|step| {
            program
                .walk(step.region)
                .take(step.descended)
                .any(|(_, results)| results.contains(&value))
        })
    }

    fn overwrites_safely(
        &self,
        path: &[Step],
        params: &[ValueId],
        value: ValueId,
        param: ValueId,
        orders: &mut Vec<RegionOrder>,
    ) -> Option<Vec<ValueId>> {
        let program = self.program;
        let level = path.iter().position(|step| {
            program
                .walk(step.region)
                .any(|(_, results)| results == [value])
        })?;
        let Step { region, descended } = path[level];
        let ops = program.ops(region);
        let unit = self.find_computation(region, value)?;
        let index = unit[0];
        // A value computed past the instruction the path descends into never
        // runs on the path to this `continue`.
        if level + 1 < path.len() && index > descended {
            return None;
        }

        // Nothing between the computation and the `continue` may read the
        // parameter.
        let known = orders.iter().position(|known| known.region == region);
        let known = known.unwrap_or_else(|| {
            orders.push(RegionOrder {
                region,
                order: self.order(region, params),
            });
            orders.len() - 1
        });
        let order = &orders[known].order;
        let position = order.iter().position(|&at| at == index).expect("emitted");
        let upto = (descended + 1).min(ops.len());
        let after = order[position + 1..]
            .iter()
            .any(|&at| at < upto && self.reads_place(&ops[at], param));
        let deeper = path[level + 1..].iter().any(|step| {
            program
                .ops(step.region)
                .iter()
                .any(|op| self.reads_place(op, param))
        });
        let results: Vec<&[ValueId]> = program.walk(region).map(|(_, results)| results).collect();
        (!after && !deeper).then(|| unit.iter().map(|&at| results[at][0]).collect())
    }

    /// Whether `binary` on `operands`, one of them `read`, giving `result`,
    /// may take `read` where it lies: an add, a bitwise operation, or a
    /// subtraction of it, of another value with no deferred work of its
    /// own, and written as an instruction.
    fn takes_in_place(
        &self,
        binary: Binary,
        (left, right): (ValueId, ValueId),
        read: ValueId,
        result: ValueId,
    ) -> bool {
        let other = if right == read { left } else { right };
        let binary = match binary {
            Binary::Monus if !self.may_borrow(left, right) => Binary::Sub,
            binary => binary,
        };
        // Where the other operand is a read taken where it lies too, the
        // operation starts from the left one and applies the right one.
        let both = matches!(self.deferred[other.index()], Some(Deferred::Fetched(..)));
        left != right
            && (right == read || binary != Binary::Sub || both)
            && matches!(
                binary,
                Binary::Add | Binary::Sub | Binary::And | Binary::Or | Binary::Xor
            )
            && self.deferred[result.index()].is_none()
            // A sum that adds whole bytes is its operand, and no
            // instruction is written for it.
            && (binary != Binary::Add || self.added_whole_bytes(left, right, result).is_none())
            && (self.deferred[other.index()].is_none() || both)
    }

    /// Mark each byte or word read through a pointer that one operation
    /// later in its region reads where it lies, as [`Deferred::Fetched`]
    /// says.
    fn mark_fetched(&mut self, region: RegionId, uses: &[u32]) {
        let program = self.program;
        let steps: Vec<(&Op, &[ValueId])> = program.walk(region).collect();
        for (index, &(op, values)) in steps.iter().enumerate() {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.mark_fetched(then_region, uses);
                    self.mark_fetched(else_region, uses);
                }
                Op::Loop { body, .. } => self.mark_fetched(body, uses),
                Op::Load {
                    width,
                    address,
                    offset,
                } if let [result] = values
                    && uses[result.index()] == 1
                    && self.deferred[result.index()].is_none()
                    && self.fetched_by(&steps, index, *result, address) =>
                {
                    self.fused.insert(result.index());
                    self.deferred[result.index()] =
                        Some(Deferred::Fetched(address, offset, machine_width(width)));
                }
                _ => {}
            }
        }
    }

    /// Whether the one reader of `read`, read at `index` of `steps`, is an
    /// operation that may read it where it lies: one that adds it, takes it
    /// away, or combines it bitwise, with nothing between that writes
    /// memory or leaves the region's straight line.
    ///
    /// Nor may anything between but a load read a value the address is
    /// summed from: a loop steps its count in the count's own place, and
    /// the address, or the index `Y` reaches it with, read after the step
    /// would be the next one's. And nothing between reads what another
    /// instruction between works out, so the address is kept only past a
    /// few instructions independent of each other, not a computation that
    /// needs places of its own, unless something after the reader reads
    /// the address too.
    fn fetched_by(
        &self,
        steps: &[(&Op, &[ValueId])],
        index: usize,
        read: ValueId,
        address: ValueId,
    ) -> bool {
        let program = self.program;
        let parts = summed_from(steps, address);
        let mut between: Vec<ValueId> = Vec::new();
        let mut worked_out = false;
        for (at, &(op, results)) in steps.iter().enumerate().skip(index + 1) {
            if let Op::Binary {
                op: binary,
                left,
                right,
            } = *op
                && (left == read || right == read)
            {
                // The address is kept to the reader. That costs nothing
                // where something later reads it anyway.
                return (!worked_out
                    || steps[at + 1..]
                        .iter()
                        .any(|&(later, _)| op_reads(program, later, address)))
                    && self.takes_in_place(binary, (left, right), read, results[0]);
            }
            if op_reads(program, op, read)
                || matches!(
                    op,
                    Op::Store { .. } | Op::Call { .. } | Op::If { .. } | Op::Loop { .. }
                )
                || (!matches!(op, Op::Load { .. })
                    && program.operands(op).any(|value| parts.contains(&value)))
            {
                return false;
            }
            worked_out |= program.operands(op).any(|value| between.contains(&value));
            if !matches!(op, Op::Constant { .. } | Op::AddressOf(_)) {
                between.extend_from_slice(results);
            }
        }
        false
    }

    #[expect(
        clippy::too_many_lines,
        reason = "producer and consumer patterns share one ordered region scan"
    )]
    fn mark(&mut self, region: RegionId, uses: &[u32]) {
        let program = self.program;
        let ops: Vec<&Op> = program.ops(region).iter().collect();
        let results: Vec<&[ValueId]> = program.walk(region).map(|(_, results)| results).collect();
        for (index, (op, values)) in program.walk(region).enumerate() {
            let [result] = values else { continue };
            if uses[result.index()] != 1 {
                continue;
            }
            // Constants and addresses emit nothing, so one between the pair
            // cannot disturb the accumulator or the flags.
            let next = ops[index + 1..]
                .iter()
                .enumerate()
                .find(|(_, op)| !matches!(op, Op::Constant { .. } | Op::AddressOf(_)))
                .map(|(after, op)| (index + 1 + after, *op));
            match (op, next) {
                (Op::Compare { .. }, Some((_, Op::If { condition, .. })))
                    if condition == result =>
                {
                    self.fused.insert(result.index());
                }
                (
                    Op::Binary {
                        op: Binary::Add,
                        left,
                        right,
                    },
                    Some((
                        next,
                        Op::Shift {
                            direction: Direction::Down,
                            value,
                            by: 1,
                        },
                    )),
                ) if value == result
                    && bits(program.class(*left)) <= 8
                    && bits(program.class(*right)) <= 8
                    && bits(program.class(*result)) <= 9
                    && results[next]
                        .first()
                        .is_some_and(|shifted| self.needed(*shifted) <= 8) =>
                {
                    self.fused.insert(result.index());
                    self.deferred[result.index()] = Some(Deferred::Halved(*left, *right));
                }
                (
                    Op::Shift {
                        direction: Direction::Up,
                        value,
                        by: 8,
                    },
                    Some((
                        _,
                        Op::Binary {
                            op: Binary::Or | Binary::Add,
                            left,
                            right,
                        },
                    )),
                ) if bits(program.class(*value)) <= 8
                    && [(left, right), (right, left)]
                        .into_iter()
                        .any(|(shifted, low)| {
                            *shifted == *result && bits(program.class(*low)) <= 8
                        }) =>
                {
                    self.fused.insert(result.index());
                    self.deferred[result.index()] = Some(Deferred::Joined(*value));
                }
                (
                    Op::Binary {
                        op: first,
                        left,
                        right,
                    },
                    Some((
                        next,
                        Op::Binary {
                            op: second,
                            left: next_left,
                            right: next_right,
                        },
                    )),
                ) if matches!(first, Binary::And | Binary::Or | Binary::Xor)
                    && first == second
                    && (*next_left == *result) != (*next_right == *result)
                    && self.needed(*result) <= 8
                    && results[next]
                        .first()
                        .is_some_and(|chained| self.needed(*chained) <= 8) =>
                {
                    self.fused.insert(result.index());
                    self.deferred[result.index()] = Some(Deferred::Chained(*left, *right));
                }
                _ => {}
            }
        }
        for op in ops {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.mark(then_region, uses);
                    self.mark(else_region, uses);
                }
                Op::Loop { body, .. } => self.mark(body, uses),
                _ => {}
            }
        }
    }

    /// An instruction reads a scratch pair at its own width, so a narrow
    /// value is widened here; nothing else widens one, and a place for a
    /// narrow value keeps one byte.
    fn read(&mut self, pair: u8, value: ValueId) {
        // A value of no bits is zero, and nothing keeps a place for it, so
        // its place may contain anything by the time it is read.
        if bits(self.program.class(value)) == 0 {
            self.set_pair(pair, 0);
            return;
        }
        match self.source[value.index()] {
            Source::Const(word) => {
                let word = u16::try_from(word).expect("the value must fit in a target word");
                self.set_pair(pair, word);
            }
            Source::Addr(id) => {
                let at = self.address(id);
                self.set_pair(pair, at);
            }
            Source::Home(home) if home == pair => {}
            Source::Home(home) => {
                self.asm.copy_byte(ByteOperand::Zero(home), pair);
                let high = if self.is_wide(value) {
                    ByteOperand::Zero(home + 1)
                } else {
                    ByteOperand::Imm(0)
                };
                self.asm.copy_byte(high, pair + 1);
            }
            Source::Slot(offset) => {
                // A slot is two bytes at an even offset, so both lie on the
                // same side of 256.
                let SlotAddress { base, index } = Self::slot(offset);
                self.asm.ldy_imm(index);
                self.asm.lda_ind_y(base);
                self.asm.sta_zp(pair);
                if self.is_wide(value) {
                    self.asm.iny();
                    self.asm.lda_ind_y(base);
                } else {
                    self.asm.lda_imm(0);
                }
                self.asm.sta_zp(pair + 1);
            }
        }
    }

    fn is_wide(&self, value: ValueId) -> bool {
        self.needed(value) > 8
    }

    /// A place stores whole bytes, so a narrow value keeps all eight bits of
    /// its byte; counting only the bits read would drop a mask that matters.
    fn stored(&self, value: ValueId) -> u16 {
        let class_bits = bits(self.program.class(value));
        if self.is_wide(value) {
            class_bits
        } else {
            class_bits.min(8)
        }
    }

    fn needed(&self, value: ValueId) -> u16 {
        let class_bits = bits(self.program.class(value));
        self.needs
            .get(value.index())
            .copied()
            .map_or(class_bits, |needs| needs.min(class_bits))
    }

    fn upper_bound(&self, value: ValueId) -> Option<u64> {
        let declared = self
            .program
            .class(value)
            .facts()
            .and_then(|facts| facts.high);
        self.bounds
            .iter()
            .filter_map(|bound| (bound.value == value).then_some(bound.most))
            .fold(declared, |known, high| {
                Some(known.map_or(high, |known| known.min(high)))
            })
    }

    fn fits_on_path(&self, value: ValueId, bits: u16) -> bool {
        self.upper_bound(value).is_some_and(|high| {
            bits >= 64 || (bits == 0 && high == 0) || (bits > 0 && high < (1u64 << bits))
        })
    }

    fn region_below(&mut self, region: RegionId, bound: Option<Bound>) {
        let depth = self.bounds.len();
        self.bounds.extend(bound);
        self.region(region);
        self.bounds.truncate(depth);
    }

    fn operand(&mut self, value: ValueId, scratch: u8) -> Operand {
        if bits(self.program.class(value)) == 0 {
            return Operand::Imm(0);
        }
        match self.source[value.index()] {
            Source::Const(word) => {
                Operand::Imm(u16::try_from(word).expect("the value must fit in a target word"))
            }
            Source::Addr(id) => Operand::Imm(self.address(id)),
            // A count read as a byte has zero in its pair's high byte, set
            // where its loop begins, so both bytes of the pair are its own.
            Source::Home(home) => Operand::Zp {
                at: home,
                width: place_width(self.is_wide(value) || self.narrowed_counts[value.index()]),
            },
            Source::Slot(_) => {
                self.read(scratch, value);
                Operand::pair(scratch)
            }
        }
    }

    fn dest(&self, value: ValueId) -> u8 {
        match self.source[value.index()] {
            Source::Home(home) => home,
            _ => T0,
        }
    }

    /// Data and globals sit one after the other in a writable image; where
    /// the image is read-only, the globals have memory of their own.
    fn address(&self, data: DataId) -> u16 {
        let span = self.program.datum(data);
        let base = match span.origin {
            Origin::Data => usize::from(self.machine.data_start()),
            Origin::Globals => self.machine.globals_start(self.program),
        };
        let start = usize::try_from(span.start).expect("in range");
        u16::try_from(base + start).expect("in range")
    }

    /// A place for a value of eight bits or fewer keeps one byte, because the
    /// pair's high byte is zero and not worth writing.
    fn commit(&mut self, value: ValueId, pair: u8) {
        self.put(value, Operand::pair(pair));
    }

    /// Writing a byte at a time means a literal or a one-byte place needs no
    /// pair to pass through.
    fn put(&mut self, value: ValueId, from: Operand) {
        let wide = self.is_wide(value);
        match self.source[value.index()] {
            Source::Home(home) => {
                let there = matches!(from, Operand::Zp { at, .. } if at == home);
                if !there {
                    self.asm.copy_byte(from.byte(0), home);
                }
                // A one-byte value already in a two-byte place has only its
                // low byte written; the high byte keeps its old contents
                // until zero is written there.
                if wide
                    && !(there
                        && matches!(
                            from,
                            Operand::Zp {
                                width: Width::Word,
                                ..
                            }
                        ))
                {
                    self.asm.copy_byte(from.byte(1), home + 1);
                }
            }
            Source::Slot(offset) => {
                let SlotAddress { base, index } = Self::slot(offset);
                self.asm.ldy_imm(index);
                self.load(from.byte(0));
                self.asm.sta_ind_y(base);
                if wide {
                    self.asm.iny();
                    self.load(from.byte(1));
                    self.asm.sta_ind_y(base);
                }
            }
            Source::Const(_) | Source::Addr(_) => panic!("a computed value needs a place"),
        }
    }

    /// sim65's `write(fd, buffer, count)` and `read(fd, buffer, count)` hooks
    /// take the first two through `CSP` and the count in A and X, and return
    /// the result in A and X.
    fn move_bytes(&mut self, fd: Operand, buffer: ValueId, count: ValueId, hook: u16) {
        let at = self.operand(buffer, T1);
        let count = self.operand(count, T0);
        if let (Some(at), Operand::Imm(fd)) = (self.constant(buffer), fd) {
            let block = self.intern([at, fd]);
            self.asm.lda_imm_half(block, Half::Low);
            self.asm.sta_zp(CSP);
            self.asm.lda_imm_half(block, Half::High);
            self.asm.sta_zp(CSP + 1);
        } else {
            self.build_arguments(&[at, fd]);
        }
        match count.byte(1) {
            ByteOperand::Imm(high) => self.asm.ldx_imm(high),
            ByteOperand::Zero(at) => self.asm.ldx_zp(at),
        }
        self.load(count.byte(0));
        self.jsr_hook(hook);
    }

    /// The hook returns how many bytes moved, or `-1`, its only error.
    fn stream(&mut self, args: &[ValueId], hook: u16, result: ValueId) {
        let fd = self.operand(args[0], PTR);
        self.move_bytes(fd, args[1], args[2], hook);
        self.store_hook_result(result);
    }

    /// Follows cc65's `open`: the zero-terminated name, the flags and the
    /// mode are pushed on the C stack with their byte count in Y, because
    /// the mode is optional; the result is the descriptor, or `-1`.
    fn open_at(&mut self, args: &[ValueId], result: ValueId) {
        let name = self.operand(args[0], T1);
        let flags = self.operand(args[2], T0);
        let mode = self.operand(args[3], PTR);
        self.build_arguments(&[mode, flags, name]);
        self.asm.ldy_imm(6);
        self.jsr_hook(HOOK_OPEN);
        self.store_hook_result(result);
    }

    /// The hook takes the descriptor in A and X and returns zero, or `-1`.
    fn close_fd(&mut self, args: &[ValueId], result: ValueId) {
        let fd = self.operand(args[0], T0);
        match fd.byte(1) {
            ByteOperand::Imm(high) => self.asm.ldx_imm(high),
            ByteOperand::Zero(at) => self.asm.ldx_zp(at),
        }
        self.load(fd.byte(0));
        self.jsr_hook(HOOK_CLOSE);
        self.store_hook_result(result);
    }

    fn store_hook_result(&mut self, result: ValueId) {
        self.asm.sta_zp(T0);
        self.asm.stx_zp(T0 + 1);
        self.commit(result, T0);
    }

    fn build_arguments(&mut self, words: &[Operand]) {
        let bytes = u16::try_from(2 * words.len()).expect("a few words");
        self.set_pair(CSP, CSTACK_TOP - bytes);
        self.asm.ldy_imm(0);
        for (at, word) in words.iter().enumerate() {
            if at > 0 {
                self.asm.iny();
            }
            self.load(word.byte(0));
            self.asm.sta_ind_y(CSP);
            self.asm.iny();
            self.load(word.byte(1));
            self.asm.sta_ind_y(CSP);
        }
    }

    fn intern(&mut self, words: [u16; 2]) -> super::asm::Label {
        if let Some(block) = self.pool.iter().find(|block| block.words == words) {
            return block.label;
        }
        let label = self.asm.label();
        self.pool.push(ArgumentBlock { label, words });
        label
    }

    fn emit_pool(&mut self) {
        for ArgumentBlock { label, words } in std::mem::take(&mut self.pool) {
            self.asm.bind(label);
            self.asm.movable(label);
            for word in words {
                self.asm.word(word);
            }
        }
    }

    fn region(&mut self, region: RegionId) {
        // The walk borrows the program, which outlives this, rather than
        // `self`, so the loop stays one pass over a contiguous run.
        let program = self.program;
        let steps: Vec<(&Op, &[ValueId])> = program.walk(region).collect();
        let params = self
            .loops
            .last()
            .map(|frame| frame.params.clone())
            .unwrap_or_default();
        let order = self.order(region, &params);
        self.run(region, &steps, &order);
        if let Some(terminator) = program.region(region).terminator {
            self.terminator(terminator);
        }
    }

    fn run(&mut self, region: RegionId, steps: &[(&Op, &[ValueId])], order: &[usize]) {
        for (at, &index) in order.iter().enumerate() {
            let (op, results) = steps[index];
            let after = order[at + 1..].iter().map(|&later| steps[later]);
            let jumped = self.plan_jumps(region, op, results, after);
            self.instruction(op, results);
            self.write_shared_leaves(results);
            self.jumps.jumped_result = jumped.or(self.jumps.jumped_result);
            self.release_last_reads(region, op, results);
        }
    }

    /// For `a | b` read by an `if`, computing, storing and testing a one or
    /// a zero costs nineteen cycles, where the two comparisons and their
    /// branches cost eight.
    fn plan_jumps<'o>(
        &mut self,
        region: RegionId,
        op: &Op,
        results: &[ValueId],
        after: impl Iterator<Item = (&'o Op, &'o [ValueId])>,
    ) -> Option<ValueId> {
        let (Op::If { .. }, &[result]) = (op, results) else {
            return None;
        };
        if !self.read_once[result.index()] {
            return None;
        }
        let is_zero_constant =
            |value: ValueId| matches!(self.source[value.index()], Source::Const(0));
        // A value known before the program runs emits nothing.
        let mut after =
            after.filter(|(op, _)| !matches!(op, Op::Constant { .. } | Op::AddressOf(_)));
        match after.next() {
            Some((&Op::If { condition, .. }, _)) if condition == result => {
                let targets = self.branch_targets();
                self.plan_read_by(result, targets, targets);
                None
            }
            // Testing for zero asks the same question the other way up.
            Some((
                &Op::Compare {
                    relation: Relation::Equal,
                    left,
                    right,
                },
                &[tested],
            )) if (left == result && is_zero_constant(right))
                || (right == result && is_zero_constant(left)) =>
            {
                let read_next = matches!(after.next(),
                    Some((&Op::If { condition, .. }, _)) if condition == tested);
                if read_next && self.fused.contains(&tested.index()) {
                    let targets = self.branch_targets();
                    self.plan_read_by(tested, targets, targets.flipped());
                }
                None
            }
            None => self.plan_jumps_through(region, result),
            Some(_) => {
                self.plan_shared_leaves(op, result);
                None
            }
        }
    }

    /// A choice of zero or one made by branches inside branches writes each
    /// number in every arm that ends with it, and each arm then jumps past
    /// the others. Where every arm, however deep, ends with zero or one,
    /// each instead jumps to the one place its number is written.
    fn plan_shared_leaves(&mut self, op: &Op, result: ValueId) {
        let &Op::If {
            then_region,
            else_region,
            ..
        } = op
        else {
            return;
        };
        let mut nested = false;
        let leaves = [then_region, else_region]
            .into_iter()
            .all(|arm| self.ends_in_bits(arm, &mut nested));
        if !leaves || !nested || !matches!(self.source[result.index()], Source::Home(_)) {
            return;
        }
        let targets = self.branch_targets();
        self.jumps.planned = Some(PlannedJumps {
            into: targets,
            next: None,
        });
        self.jumps.shared_leaves.push((result, targets));
    }

    /// Whether every way out of `region` yields zero or one, noting in
    /// `nested` whether one does so through a branch of its own.
    fn ends_in_bits(&self, region: RegionId, nested: &mut bool) -> bool {
        let program = self.program;
        let Some(exit) = program.region(region).terminator else {
            return false;
        };
        let &[value] = program.values(exit.values) else {
            return false;
        };
        if exit.exit != Exit::Yield {
            return false;
        }
        if let Some(number) = self.constant(value) {
            return number <= 1;
        }
        let Some((
            &Op::If {
                then_region,
                else_region,
                ..
            },
            _,
        )) = program
            .walk(region)
            .last()
            .filter(|(_, results)| *results == [value])
        else {
            return false;
        };
        *nested = true;
        self.ends_in_bits(then_region, nested) && self.ends_in_bits(else_region, nested)
    }

    /// Write the number each of a nested choice's arms jumped to write.
    fn write_shared_leaves(&mut self, results: &[ValueId]) {
        let Some((result, BranchTargets { zero, nonzero })) = self
            .jumps
            .shared_leaves
            .pop_if(|(chosen, _)| results == [*chosen])
        else {
            return;
        };
        let dest = self.dest(result);
        let end = self.asm.label();
        let order = if self.asm.jumps_to() == Some(nonzero) {
            [(nonzero, 1), (zero, 0)]
        } else {
            [(zero, 0), (nonzero, 1)]
        };
        for (at, (start, number)) in order.into_iter().enumerate() {
            self.asm.bind(start);
            self.asm.lda_imm(number);
            self.asm.sta_zp(dest);
            if at == 0 {
                self.asm.jmp(end);
            }
        }
        self.asm.bind(end);
        self.commit(result, dest);
    }

    fn plan_jumps_through(&mut self, region: RegionId, result: ValueId) -> Option<ValueId> {
        let program = self.program;
        let yields = program.region(region).terminator.is_some_and(|exit| {
            exit.exit == Exit::Yield && program.values(exit.values) == [result]
        });
        let OpenIf {
            into: Some(targets),
            ..
        } = *self.ifs.last()?
        else {
            return None;
        };
        yields.then(|| {
            self.jumps.planned = Some(PlannedJumps {
                into: targets,
                next: None,
            });
            result
        })
    }

    const fn plan_read_by(&mut self, value: ValueId, into: BranchTargets, arms: BranchTargets) {
        self.jumps.planned = Some(PlannedJumps {
            into,
            next: Some(Jumped {
                value,
                targets: arms,
            }),
        });
    }

    fn branch_targets(&mut self) -> BranchTargets {
        BranchTargets {
            zero: self.asm.label(),
            nonzero: self.asm.label(),
        }
    }

    /// A value read by one instruction in the region that computes it is
    /// dead after that instruction, since no loop reaches the instruction
    /// again without computing the value again first.
    fn release_last_reads(&mut self, region: RegionId, op: &Op, results: &[ValueId]) {
        let program = self.program;
        // An address reached another way has read nothing yet, nor has a
        // sum halved where the shift after it is written.
        let unread = results.first().is_some_and(|result| {
            self.unbuilt[result.index()] || self.deferred[result.index()].is_some()
        });
        if self.asm.has_unread_stores() && !unread {
            let mut dead = Vec::new();
            for value in program.operands(op) {
                if !self.read_once[value.index()] {
                    continue;
                }
                let Source::Home(home) = self.source[value.index()] else {
                    continue;
                };
                let mut named = Some(value);
                let mut alone = true;
                while let Some(name) = named {
                    alone &= self.read_once[name.index()]
                        && self.defined_in[name.index()] == Some(region);
                    named = self.alias[name.index()];
                }
                let last = alone
                    && !results.iter().any(
                        |result| matches!(self.source[result.index()], Source::Home(at) if at == home),
                    );
                if last {
                    dead.push(home);
                }
            }
            // A comparison waiting for its branch reads when the branch is
            // written, so its places are released then; see [`Self::decide`].
            if self.pending.is_some() {
                self.dead_at_branch = dead;
            } else {
                for home in dead {
                    self.asm.mark_dead(home);
                    self.asm.mark_dead(home + 1);
                }
            }
        }
        for &result in results {
            self.defined_in[result.index()] = Some(region);
        }
    }

    /// Performs all the moves as one simultaneous assignment.
    ///
    /// A cycle of moves is broken by saving one source in `T1`.
    fn transfer(&mut self, sources: &[ValueId], destinations: &[ValueId]) {
        // A value already at its destination does not move, so a coalesced
        // loop parameter costs nothing. A one-byte value with a two-byte
        // destination still moves, because the byte above it must be zeroed.
        let mut pending: Vec<Move> = sources
            .iter()
            .zip(destinations)
            .filter(|&(&source, &destination)| {
                !self.unread[destination.index()]
                    && (!self.same_place(source, destination)
                        || (self.is_wide(destination) && !self.is_wide(source)))
            })
            .map(|(&source, &destination)| Move {
                from: Moved::Value(source),
                destination,
            })
            .collect();
        while !pending.is_empty() {
            let free = (0..pending.len()).find(|&at| {
                let destination = pending[at].destination;
                !pending.iter().enumerate().any(|(other, &Move { from, .. })| {
                    other != at
                        && matches!(from, Moved::Value(source) if self.same_place(destination, source))
                })
            });
            let Some(at) = free else {
                let Moved::Value(source) = pending[0].from else {
                    unreachable!("a ring is unwound before the next is found")
                };
                self.read(T1, source);
                pending[0].from = Moved::Saved;
                continue;
            };
            let Move { from, destination } = pending.remove(at);
            match from {
                Moved::Value(source) => {
                    let from = self.operand(source, T0);
                    self.put(destination, from);
                }
                Moved::Saved => self.commit(destination, T1),
            }
        }
    }

    fn same_place(&self, left: ValueId, right: ValueId) -> bool {
        match (self.source[left.index()], self.source[right.index()]) {
            (Source::Home(a), Source::Home(b)) => a == b,
            (Source::Slot(a), Source::Slot(b)) => a == b,
            _ => false,
        }
    }

    fn decide(&mut self, comparison: Comparison, expected: When, target: super::asm::Label) {
        let Comparison {
            relation,
            left,
            right,
        } = comparison;
        let expected = expected == When::Holds;
        let settled = low_settles(self.program, relation, left, right);
        // The flags must survive the operand loads, so both operands are
        // loaded before the comparison.
        let left = self.operand(left, T0);
        let right = self.operand(right, T1);
        // When one byte comparison and one branch decide the result, the
        // operands are read by the time the branch is written. A store of a
        // value taken from a register can then be removed there.
        let once = settled.is_some() || left.byte(1) == right.byte(1);
        for home in std::mem::take(&mut self.dead_at_branch) {
            if once {
                self.asm.mark_dead_at_branch(home);
            }
        }
        match settled {
            None if expected => self.branch_if_holds(relation, left, right, target),
            None => self.branch_unless_holds(relation, left, right, target),
            Some(same) if same == expected => {
                self.branch_if_holds(Relation::Equal, left.low(), right.low(), target);
            }
            Some(_) => self.branch_unless_holds(Relation::Equal, left.low(), right.low(), target),
        }
    }

    fn branch_if_true(
        &mut self,
        condition: ValueId,
        comparison: Option<Comparison>,
        target: super::asm::Label,
    ) {
        if let Some(comparison) = comparison {
            self.decide(comparison, When::Holds, target);
            return;
        }
        self.read(T0, condition);
        self.asm.lda_zp(T0);
        self.asm.ora_zp(T0 + 1);
        self.asm.branch(Cc::NotEqual, target);
    }

    fn branch_if_false(
        &mut self,
        condition: ValueId,
        comparison: Option<Comparison>,
        target: super::asm::Label,
    ) {
        if let Some(comparison) = comparison {
            self.decide(comparison, When::Fails, target);
            return;
        }
        self.read(T0, condition);
        self.asm.lda_zp(T0);
        self.asm.ora_zp(T0 + 1);
        self.asm.branch(Cc::Equal, target);
    }

    /// What each arm of a branch on `comparison` knows of a value's top:
    /// `v < K` holding puts `v` at `K - 1` at most, and `K < v` failing
    /// puts it at `K` at most.
    fn comparison_bounds(&self, comparison: Option<Comparison>) -> [Option<Bound>; 2] {
        let Some(Comparison {
            relation: Relation::Less,
            left,
            right,
        }) = comparison
        else {
            return [None, None];
        };
        let then_bound = match self.source[right.index()] {
            Source::Const(limit) => limit.checked_sub(1).map(|high| Bound {
                value: left,
                most: high,
            }),
            _ => None,
        };
        let else_bound = match self.source[left.index()] {
            Source::Const(limit) => Some(Bound {
                value: right,
                most: limit,
            }),
            _ => None,
        };
        [then_bound, else_bound]
    }

    fn take_comparison(&mut self, condition: ValueId) -> Option<Comparison> {
        self.pending
            .take_if(|pending| pending.condition == condition)
            .map(|pending| pending.comparison)
    }

    fn yields(&self, region: RegionId) -> bool {
        self.program
            .region(region)
            .terminator
            .is_some_and(|term| term.exit == Exit::Yield)
    }

    fn conditional(
        &mut self,
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
        results: &[ValueId],
    ) {
        let planned_jumps = self.jumps.planned.take();
        let into = planned_jumps.map(|planned| planned.into);
        self.arms(condition, [then_region, else_region], results, into);
        if let Some(PlannedJumps {
            next: Some(threaded),
            ..
        }) = planned_jumps
        {
            self.jumps.threaded = Some(threaded);
        }
    }

    /// Where the arms of a branch on `condition` start, if a branch
    /// before it was written to jump into them.
    fn threaded_into(&mut self, condition: ValueId) -> Option<BranchTargets> {
        self.jumps
            .threaded
            .take_if(|jumped| jumped.value == condition)
            .map(|Jumped { targets, .. }| targets)
    }

    fn arms(
        &mut self,
        condition: ValueId,
        [then_region, else_region]: [RegionId; 2],
        results: &[ValueId],
        into: Option<BranchTargets>,
    ) {
        let comparison = self.take_comparison(condition);
        let [then_bound, else_bound] = self.comparison_bounds(comparison);
        // An arm that exits by jumping never falls through.
        let falls = |yields: bool| yields && into.is_none();
        let (then_yields, else_yields) = (
            falls(self.yields(then_region)),
            falls(self.yields(else_region)),
        );
        if let Some(targets) = self.threaded_into(condition) {
            // A comparison waiting for this branch is never written, so it
            // reads nothing.
            self.dead_at_branch.clear();
            self.emit_threaded_arms(targets, [then_region, else_region], results, into);
            return;
        }

        let open = OpenIf {
            results: results.to_vec(),
            end: None,
            into,
        };
        // An arm that cannot reach the continuation goes first, so the arm
        // that can falls straight into the code after the `if`, without a
        // transfer through storage or a jump over the terminal arm.
        if then_yields && !else_yields {
            let continuing = self.asm.label();
            self.branch_if_true(condition, comparison, continuing);
            self.arm(else_region, open.clone(), else_bound);
            self.asm.bind(continuing);
            self.arm(then_region, open, then_bound);
            return;
        }
        let otherwise = self.asm.label();
        let end = self.asm.label();
        self.branch_if_false(condition, comparison, otherwise);
        // Only a then arm followed by an else arm that also reaches the
        // continuation needs a jump over the else arm. The else arm, written
        // last, falls straight into the continuation.
        let over = then_yields && else_yields;
        let then_open = OpenIf {
            end: over.then_some(end),
            ..open.clone()
        };
        self.arm(then_region, then_open, then_bound);
        self.asm.bind(otherwise);
        self.arm(else_region, open, else_bound);
        self.asm.bind(end);
    }

    fn arm(&mut self, region: RegionId, open: OpenIf, bound: Option<Bound>) {
        self.ifs.push(open);
        self.region_below(region, bound);
        self.ifs.pop();
    }

    /// The target of the last written jump goes first, so that jump is omitted.
    ///
    /// An arm that reaches what follows still goes after one that does not.
    fn emit_threaded_arms(
        &mut self,
        targets: BranchTargets,
        [then_region, else_region]: [RegionId; 2],
        results: &[ValueId],
        into: Option<BranchTargets>,
    ) {
        let falls = |state: &Self, region: RegionId| into.is_none() && state.yields(region);
        let mut order = [
            Arm {
                start: targets.nonzero,
                region: then_region,
            },
            Arm {
                start: targets.zero,
                region: else_region,
            },
        ];
        if self.asm.jumps_to() == Some(targets.zero) {
            order.swap(0, 1);
        }
        if falls(self, order[0].region) && !falls(self, order[1].region) {
            order.swap(0, 1);
        }
        let end = self.asm.label();
        let over = falls(self, order[0].region) && falls(self, order[1].region);
        for (at, Arm { start, region }) in order.into_iter().enumerate() {
            self.asm.bind(start);
            self.ifs.push(OpenIf {
                results: results.to_vec(),
                end: (at == 0 && over).then_some(end),
                into,
            });
            self.region(region);
            self.ifs.pop();
        }
        self.asm.bind(end);
    }

    /// See [`Self::loop_entered_at_test`].
    fn find_loop_test(&self, body: RegionId, order: &[usize]) -> Option<LoopTest> {
        let program = self.program;
        let exit = program.region(body).terminator.map(|exit| exit.exit);
        let ops = program.ops(body);
        let at = order
            .iter()
            .position(|&index| matches!(ops[index], Op::If { .. }))?;
        let (op, results) = program.walk(body).nth(order[at])?;
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            return None;
        };
        // A branch with results is rejected, because what follows reads them.
        if !results.is_empty() {
            return None;
        }
        let reaches_continue = |arm: RegionId| path_to_continue(program, arm, &mut Vec::new());
        let position = if at + 1 == order.len() {
            LoopPosition::Last
        } else {
            LoopPosition::BeforeTail
        };
        let continue_branch = self.continue_branch(exit, position, then_region, else_region)?;
        let (continue_arm, exit_arm) = match continue_branch {
            BranchArm::Then => (then_region, else_region),
            BranchArm::Else => (else_region, then_region),
        };
        // Something must run after the test for a jump back to be saved,
        // and the exit arm must exit the loop.
        let body_follows = at + 1 < order.len() || !program.ops(continue_arm).is_empty();
        let short = self.short_body(body, &order[at + 1..], continue_arm);
        (body_follows && short && !reaches_continue(exit_arm)).then_some(LoopTest {
            at,
            condition,
            continue_arm,
            exit_arm,
            continue_branch,
        })
    }

    /// A branch reaches only 127 bytes back, and past that the loop pays for
    /// a branch over a jump as well as the jump in.
    fn short_body(&self, body: RegionId, after: &[usize], continue_arm: RegionId) -> bool {
        let program = self.program;
        let following: Vec<&Op> = after
            .iter()
            .map(|&index| &program.ops(body)[index])
            .chain(program.ops(continue_arm))
            .collect();
        following.len() <= SHORT_BODY
            && following
                .iter()
                .all(|op| !matches!(op, Op::If { .. } | Op::Loop { .. } | Op::Call { .. }))
    }

    fn continue_branch(
        &self,
        exit: Option<Exit>,
        position: LoopPosition,
        then_region: RegionId,
        else_region: RegionId,
    ) -> Option<BranchArm> {
        let reaches_continue = |arm: RegionId| path_to_continue(self.program, arm, &mut Vec::new());
        let (then_continues, else_continues) = match exit {
            // The body continues at its end, so the arm that yields continues.
            Some(Exit::Continue) => (self.yields(then_region), self.yields(else_region)),
            None if position == LoopPosition::Last => {
                (reaches_continue(then_region), reaches_continue(else_region))
            }
            _ => return None,
        };
        match (then_continues, else_continues) {
            (true, false) => Some(BranchArm::Then),
            (false, true) => Some(BranchArm::Else),
            _ => None,
        }
    }

    /// The test goes after the body, so each iteration costs one taken
    /// branch, three cycles, instead of a branch past the exit and a jump
    /// back, five.
    fn loop_entered_at_test(
        &mut self,
        body: RegionId,
        order: &[usize],
        test: LoopTest,
        question: super::asm::Label,
    ) {
        let program = self.program;
        let steps: Vec<(&Op, &[ValueId])> = program.walk(body).collect();
        let top = self.asm.label();
        self.asm.jmp(question);
        self.asm.bind_reentered_holding(top, None);
        self.ifs.push(OpenIf {
            results: Vec::new(),
            end: None,
            into: None,
        });
        self.region(test.continue_arm);
        self.ifs.pop();
        self.run(body, &steps, &order[test.at + 1..]);
        if let Some(terminator) = program.region(body).terminator {
            self.terminator(terminator);
        }
        self.asm.bind(question);
        self.run(body, &steps, &order[..test.at]);
        let comparison = self.take_comparison(test.condition);
        if test.continue_branch == BranchArm::Then {
            self.branch_if_true(test.condition, comparison, top);
        } else {
            self.branch_if_false(test.condition, comparison, top);
        }
        self.ifs.push(OpenIf {
            results: Vec::new(),
            end: None,
            into: None,
        });
        self.region(test.exit_arm);
        self.ifs.pop();
    }

    fn repeat(&mut self, initial: &[ValueId], body: RegionId, results: &[ValueId]) {
        let head = self.asm.label();
        let end = self.asm.label();

        let program = self.program;
        let params = program.values(program.region(body).params);
        let kept = self.keep_slots(body);
        self.base_pairs(body);
        let (x, index) = self.enter(initial, body, params);
        let order = self.order(body, params);
        let test = self.find_loop_test(body, &order);
        // A loop with an index in `Y` reads every byte through it, and one
        // holding a number in `Y` reads none so, so at most one applies.
        let y = self.hold_number(body, test.is_none() && index.is_none());
        let open = OpenLoop {
            params: params.to_vec(),
            head,
            y,
            x,
            index,
            results: results.to_vec(),
            end,
        };
        if let Some(test) = test {
            self.loops.push(open);
            self.loop_entered_at_test(body, &order, test, head);
        } else {
            self.asm.bind_reentered_holding(head, y);
            self.loops.push(open);
            self.region(body);
        }
        self.loops.pop();
        self.asm.bind(end);
        if x.is_some() {
            self.asm.drop_x();
        }
        if index.is_some() {
            self.asm.drop_y();
        }
        for KeptSlot { slot, values, .. } in kept {
            for value in values {
                self.source[value.index()] = Source::Slot(slot);
            }
        }
    }

    /// The loop's parameters take their first values, but for a count kept
    /// in `X` and an index kept in `Y`, which the registers load: the place
    /// of that count, and the place and name of that index, if any.
    fn enter(
        &mut self,
        initial: &[ValueId],
        body: RegionId,
        params: &[ValueId],
    ) -> (Option<u8>, Option<(u8, u32)>) {
        let counted = self.counted_in_x(body, params);
        let indexed = self.indexed_in_y(body, params, counted.map(|(index, _)| index));
        let entered = counted.and_then(|(index, at)| {
            let from = self.entry_for_x(initial, params, index)?;
            self.asm.own_x_from(at, from);
            Some(index)
        });
        // `Y` is loaded after the other parameters take their values, which
        // may pass through it; what it loads from is none of theirs.
        let indexed =
            indexed.map(|(index, at)| (index, at, self.entry_for_x(initial, params, index)));
        let skipped = indexed.and_then(|(index, _, from)| from.map(|_| index));
        let rest = |values: &[ValueId]| -> Vec<ValueId> {
            values
                .iter()
                .enumerate()
                .filter(|&(index, _)| Some(index) != entered && Some(index) != skipped)
                .map(|(_, &value)| value)
                .collect()
        };
        self.transfer(&rest(initial), &rest(params));
        self.clear_narrowed_highs(params);
        if let Some((_, at)) = counted
            && entered.is_none()
        {
            self.asm.own_x(at);
        }
        let index = indexed.map(|(index, at, from)| {
            let named = y_name(params[index], 0);
            self.asm.own_y(at, named, from);
            (at, named)
        });
        (counted.map(|(_, at)| at), index)
    }

    /// A narrowed count has its next value computed in both bytes of its
    /// pair, so the high byte starts at zero.
    fn clear_narrowed_highs(&mut self, params: &[ValueId]) {
        for &param in params {
            if let (true, Source::Home(home)) = (
                self.narrowed_counts[param.index()],
                self.source[param.index()],
            ) {
                self.asm.copy_byte(ByteOperand::Imm(0), home + 1);
            }
        }
    }

    /// The place of a count the loop can keep in `X`: a byte parameter of
    /// a loop with no loop, call or routine of its own that writes `X`,
    /// read in the loop only by a step of one in its own place, by
    /// comparisons a branch reads, and by what the loop continues or breaks
    /// with, as the same parameter.
    fn counted_in_x(&self, body: RegionId, params: &[ValueId]) -> Option<(usize, u8)> {
        params.iter().enumerate().find_map(|(at, &param)| {
            let Source::Home(home) = self.source[param.index()] else {
                return None;
            };
            let byte = !self.is_wide(param)
                && !self.narrowed_counts[param.index()]
                && bits(self.program.class(param)) > 0;
            (byte && self.counts_in_x(body, home, at)).then_some((at, home))
        })
    }

    /// What `X` loads the count from as the loop is entered, in place of
    /// storing it: a constant, or a byte that no other parameter is moved
    /// to or from. A count already in its place is loaded from there.
    fn entry_for_x(
        &self,
        initial: &[ValueId],
        params: &[ValueId],
        index: usize,
    ) -> Option<ByteOperand> {
        let source = initial[index];
        if self.is_wide(source)
            || self.deferred[source.index()].is_some()
            || self.same_place(source, params[index])
        {
            return None;
        }
        let Source::Home(count) = self.source[params[index].index()] else {
            return None;
        };
        let covers = |value: ValueId, byte: u8| {
            let wide = self.is_wide(value) || self.narrowed_counts[value.index()];
            matches!(self.source[value.index()], Source::Home(home)
                if home == byte || (wide && home.wrapping_add(1) == byte))
        };
        let moved = |byte: u8| {
            initial
                .iter()
                .zip(params)
                .enumerate()
                .any(|(at, (&from, &to))| at != index && (covers(from, byte) || covers(to, byte)))
        };
        if moved(count) {
            return None;
        }
        match self.source[source.index()] {
            Source::Const(value) => u8::try_from(value).ok().map(ByteOperand::Imm),
            Source::Home(home) => (!moved(home)).then_some(ByteOperand::Zero(home)),
            Source::Addr(_) | Source::Slot(_) => None,
        }
    }

    /// Whether `region` leaves `X` alone and reads what lives at `home`, the
    /// `at`th parameter's place, only as [`Self::counted_in_x`] says.
    fn counts_in_x(&self, region: RegionId, home: u8, at: usize) -> bool {
        let program = self.program;
        program.walk(region).all(|(op, results)| {
            self.plain(op, results, home) && self.keeps_x(region, op, results, home, at)
        }) && self.leaves_x(region, home, at)
    }

    /// Whether `value` lives at `home`.
    fn lives_at(&self, value: ValueId, home: u8) -> bool {
        matches!(self.source[value.index()], Source::Home(place) if place == home)
    }

    /// Whether `op` and its results are held in pairs, not as naturals,
    /// which routines work on, or in the frame, and any at `home` is one
    /// byte there, not a pair beside or over it.
    fn plain(&self, op: &Op, results: &[ValueId], home: u8) -> bool {
        let program = self.program;
        results
            .iter()
            .copied()
            .chain(program.operands(op))
            .all(|value| {
                let pair = self.is_wide(value) || self.narrowed_counts[value.index()];
                let over = match self.source[value.index()] {
                    Source::Home(place) => pair && (place == home || place.wrapping_add(1) == home),
                    _ => false,
                };
                program.class(value) != Class::Natural
                    && !over
                    && !(self.framed[value.index()]
                        && matches!(self.source[value.index()], Source::Slot(_)))
            })
    }

    /// Whether `op` leaves `X` alone and reads the count at `home` only as a
    /// step in its place or as the left of a comparison a branch reads.
    fn keeps_x(&self, region: RegionId, op: &Op, results: &[ValueId], home: u8, at: usize) -> bool {
        let program = self.program;
        let counted = |value: ValueId| self.lives_at(value, home);
        let reads = program.operands(op).any(counted);
        let writes = results.iter().copied().any(counted);
        match *op {
            Op::If {
                then_region,
                else_region,
                condition,
            } => {
                !counted(condition)
                    && !writes
                    && self.counts_in_x(then_region, home, at)
                    && self.counts_in_x(else_region, home, at)
            }
            // A step in the count's own place, `inx` or `dex`.
            Op::Binary {
                op: Binary::Add | Binary::Sub,
                left,
                right,
            } if counted(left) => {
                self.constant(right) == Some(1) && results.iter().copied().all(counted)
            }
            Op::Compare { left, right, .. } => {
                !counted(right) && !writes && (!counted(left) || self.branched_on(region, results))
            }
            Op::Binary { op, left, right } => {
                !reads && !writes && self.leaves_x_to(op, left, right)
            }
            Op::Constant { .. }
            | Op::AddressOf(_)
            | Op::Convert { .. }
            | Op::Select { .. }
            | Op::Shift { .. }
            | Op::Load { .. }
            | Op::Store { .. } => !reads && !writes,
            _ => false,
        }
    }

    /// Whether `op` is worked out without `X`: no product or quotient, and
    /// no operand joined from two bytes.
    fn leaves_x_to(&self, op: Binary, left: ValueId, right: ValueId) -> bool {
        !matches!(
            op,
            Binary::Mul | Binary::MulHigh | Binary::Div | Binary::Mod
        ) && ![left, right]
            .iter()
            .any(|value| matches!(self.deferred[value.index()], Some(Deferred::Joined(_))))
    }

    /// Whether `region` continues with the count at `home` only as the
    /// `at`th parameter, yields it nowhere and returns from no loop.
    fn leaves_x(&self, region: RegionId, home: u8, at: usize) -> bool {
        let program = self.program;
        program.region(region).terminator.is_none_or(|terminator| {
            let values = program.values(terminator.values);
            match terminator.exit {
                Exit::Continue => values
                    .iter()
                    .enumerate()
                    .all(|(index, &value)| self.lives_at(value, home) == (index == at)),
                Exit::Break => true,
                Exit::Yield => !values.iter().any(|&value| self.lives_at(value, home)),
                Exit::Return | Exit::TailCall(_) => false,
            }
        })
    }

    /// Whether the comparison's one result is read only once, as a branch's
    /// condition in `region`, so it is read as flags and never held.
    fn branched_on(&self, region: RegionId, results: &[ValueId]) -> bool {
        let program = self.program;
        let [result] = results else {
            return false;
        };
        let conditions = program
            .walk(region)
            .filter(|(op, _)| matches!(op, Op::If { condition, .. } if condition == result))
            .count();
        let reads = program
            .walk(region)
            .filter(|(op, _)| program.operands(op).any(|value| value == *result))
            .count();
        conditions == 1 && reads == 1 && !program.outgoing(region).contains(result)
    }

    /// The place of an index the loop can keep in `Y`: a byte parameter,
    /// other than the count `X` keeps, of a loop with no loop, call or
    /// routine of its own that sets `Y`, read in the loop only as the `,y`
    /// index of byte loads through a pointer, none past where `Y` stands,
    /// and by a step of one up in its own place, which the loop continues
    /// with as the same parameter. Every byte the loop reads through a
    /// pointer is one of those loads, or one an operation reads where it
    /// lies through the same index, and it stores none.
    fn indexed_in_y(
        &self,
        body: RegionId,
        params: &[ValueId],
        counted: Option<usize>,
    ) -> Option<(usize, u8)> {
        // A parameter in the frame is moved to on each turn through `Y`.
        let paired = params.iter().all(|&param| {
            !(self.framed[param.index()] && matches!(self.source[param.index()], Source::Slot(_)))
        });
        params.iter().enumerate().find_map(|(at, &param)| {
            let Source::Home(home) = self.source[param.index()] else {
                return None;
            };
            let byte = Some(at) != counted
                && paired
                && !self.is_wide(param)
                && !self.narrowed_counts[param.index()]
                && bits(self.program.class(param)) > 0;
            let mut loads = 0;
            (byte && self.indexes_y(body, Index { param, home, at }, &mut loads) && loads > 0)
                .then_some((at, home))
        })
    }

    /// Whether `region` leaves `Y` to the index `param`, at `home`, and
    /// reads it only as [`Self::indexed_in_y`] says, counting its loads.
    fn indexes_y(&self, region: RegionId, index: Index, loads: &mut usize) -> bool {
        let program = self.program;
        program.walk(region).all(|(op, results)| {
            self.plain(op, results, index.home)
                && self.keeps_index(region, op, results, index, loads)
        }) && self.leaves_x(region, index.home, index.at)
    }

    /// Whether `op` leaves `Y` to the index, and reads it only to reach a
    /// byte, to compare it for a branch, or to step it in its place.
    fn keeps_index(
        &self,
        region: RegionId,
        op: &Op,
        results: &[ValueId],
        index: Index,
        loads: &mut usize,
    ) -> bool {
        let program = self.program;
        let indexed = |value: ValueId| self.lives_at(value, index.home);
        let reads = program.operands(op).any(indexed);
        let writes = results.iter().copied().any(indexed);
        if let Some(kept) = self.unwritten(results, index.home) {
            return kept;
        }
        match *op {
            Op::If {
                then_region,
                else_region,
                condition,
            } => {
                !indexed(condition)
                    && !writes
                    && self.indexes_y(then_region, index, loads)
                    && self.indexes_y(else_region, index, loads)
            }
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } if indexed(left) => self.steps_index(right, results, index.home),
            Op::Convert { value } if reads || writes => {
                self.narrows_index(value, results, index.home)
            }
            // A comparison of the index that only a branch reads, `cpy`.
            Op::Compare { left, right, .. } if reads => {
                self.compares_index(region, (left, right), results, index.home)
            }
            Op::Load {
                width: Width::Byte,
                address,
                offset,
            } => {
                *loads += 1;
                !writes && self.reaches_through(index.param, address, offset)
            }
            _ => !reads && !writes && Self::leaves_y_alone(op),
        }
    }

    /// Whether `results`, written by no instruction, keep the index at
    /// `home`, where they are values only reached addresses are formed from
    /// and so never built, or the index under another name in its place.
    fn unwritten(&self, results: &[ValueId], home: u8) -> Option<bool> {
        let writes = results.iter().any(|&value| self.lives_at(value, home));
        if !results.is_empty() && results.iter().all(|value| self.unbuilt[value.index()]) {
            return Some(!writes);
        }
        let [result] = results else {
            return None;
        };
        (writes && self.alias[result.index()].is_some_and(|from| self.lives_at(from, home)))
            .then_some(true)
    }

    /// Whether the index at `home` is compared as the left of a comparison
    /// that only a branch reads, `cpy`.
    fn compares_index(
        &self,
        region: RegionId,
        (left, right): (ValueId, ValueId),
        results: &[ValueId],
        home: u8,
    ) -> bool {
        self.lives_at(left, home)
            && !self.lives_at(right, home)
            && !results.iter().any(|&value| self.lives_at(value, home))
            && !self.is_wide(right)
            && self.branched_on(region, results)
    }

    /// Whether `op` is worked out without `Y`: no product or quotient,
    /// which a routine works out, and no read or write through a pointer.
    const fn leaves_y_alone(op: &Op) -> bool {
        match *op {
            Op::Binary { op, .. } => !matches!(
                op,
                Binary::Mul | Binary::MulHigh | Binary::Div | Binary::Mod
            ),
            Op::Constant { .. }
            | Op::AddressOf(_)
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Select { .. }
            | Op::Shift { .. } => true,
            _ => false,
        }
    }

    /// The value `value` equals in its own place, which `Y` holds it
    /// under: itself, unless it is another's alias where that one lies.
    fn named_as(&self, mut value: ValueId) -> ValueId {
        while let Some(from) = self.alias[value.index()]
            && self.same_place(from, value)
        {
            value = from;
        }
        value
    }

    /// Whether the index at `home` is stepped up by `right` in its own
    /// place, by one, which `iny` writes.
    fn steps_index(&self, right: ValueId, results: &[ValueId], home: u8) -> bool {
        self.constant(right) == Some(1)
            && results.iter().all(|&result| {
                self.lives_at(result, home)
                    && self.needed(result) <= 8
                    && self.deferred[result.index()].is_none()
            })
    }

    /// Whether the stepped index `value` is narrowed in its place at
    /// `home`, which writes nothing.
    fn narrows_index(&self, value: ValueId, results: &[ValueId], home: u8) -> bool {
        let [result] = results else {
            return false;
        };
        let kept = bits(self.program.class(*result));
        self.lives_at(value, home)
            && self.lives_at(*result, home)
            && !self.is_wide(*result)
            && (self.alias[result.index()] == Some(value)
                || (kept <= 8 && kept >= self.stored(value)))
    }

    /// Whether a byte at `offset` past `address` is reached through `Y`
    /// holding the index `param` as it stands.
    fn reaches_through(&self, param: ValueId, address: ValueId, offset: Offset) -> bool {
        let [past, pages] = displacement(offset).to_le_bytes();
        pages == 0
            && self.reached[address.index()].is_some_and(|reached| {
                self.named_as(reached.index) == param && reached.scale == 0 && reached.least == past
            })
    }

    /// The number `Y` holds through the loop, loaded before it, where it is
    /// `asked` to hold one and can.
    fn hold_number(&mut self, body: RegionId, asked: bool) -> Option<u8> {
        let y = asked.then(|| self.held_y(body)).flatten();
        if let Some(at) = y {
            self.asm.ldy_imm(at);
        }
        y
    }

    /// `Y` back at the number the innermost loop's head holds it at, where
    /// it holds one, before an edge back to the head.
    fn hold_y(&mut self) {
        if let Some(at) = self.loops.last().and_then(|open| open.y) {
            self.asm.ldy_imm(at);
        }
    }

    /// The number `Y` can hold through every turn of a loop tested at its
    /// head: the one distance past its pointer of every byte the body reads
    /// or writes, where the body has no loop, call or routine of its own and
    /// nothing else in it sets `Y`. A loop entered at its test may run no
    /// turns, and would pay for loading `Y` before it, so it is not asked.
    fn held_y(&self, body: RegionId) -> Option<u8> {
        let mut at = None;
        self.sets_y_only_to(body, &mut at).then_some(at).flatten()
    }

    fn sets_y_only_to(&self, region: RegionId, held: &mut Option<u8>) -> bool {
        self.program
            .walk(region)
            .all(|(op, results)| self.held_through(op, results) && self.keeps_y(op, held))
    }

    /// Whether what `op` reads and writes is held in pairs, not in the frame
    /// or as a natural, which routines reach through `Y`.
    fn held_through(&self, op: &Op, results: &[ValueId]) -> bool {
        let program = self.program;
        let held = |value: ValueId| {
            !(self.framed[value.index()] && matches!(self.source[value.index()], Source::Slot(_)))
                && program.class(value) != Class::Natural
        };
        results.iter().copied().all(held) && program.operands(op).all(held)
    }

    /// Whether `op` leaves `Y` alone or sets it only to `held`, which the
    /// first byte reached through a pointer sets.
    fn keeps_y(&self, op: &Op, held: &mut Option<u8>) -> bool {
        match *op {
            Op::Constant { .. }
            | Op::AddressOf(_)
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Select { .. }
            | Op::Shift { .. } => true,
            Op::Binary { op, .. } => !matches!(
                op,
                Binary::Mul | Binary::MulHigh | Binary::Div | Binary::Mod
            ),
            Op::If {
                then_region,
                else_region,
                ..
            } => self.sets_y_only_to(then_region, held) && self.sets_y_only_to(else_region, held),
            Op::Load {
                width: Width::Byte,
                address,
                offset,
            }
            | Op::Store {
                width: Width::Byte,
                address,
                offset,
                ..
            } => {
                let [at, pages] = displacement(offset).to_le_bytes();
                self.reached[address.index()].is_none()
                    && pages == 0
                    && *held.get_or_insert(at) == at
            }
            _ => false,
        }
    }

    fn pointer(&mut self, address: ValueId) -> u8 {
        if let Source::Home(home) = self.source[address.index()]
            && self.is_wide(address)
        {
            return home;
        }
        self.read(PTR, address);
        PTR
    }

    fn keep_slots(&mut self, body: RegionId) -> Vec<KeptSlot> {
        let kept: Vec<KeptSlot> = self
            .kept_slots
            .iter()
            .filter(|kept| kept.body == body)
            .cloned()
            .collect();
        for KeptSlot {
            slot, pair, values, ..
        } in &kept
        {
            let SlotAddress { base, index } = Self::slot(*slot);
            self.asm.ldy_imm(index);
            self.asm.lda_ind_y(base);
            self.asm.sta_zp(*pair);
            self.asm.iny();
            self.asm.lda_ind_y(base);
            self.asm.sta_zp(*pair + 1);
            for value in values {
                self.source[value.index()] = Source::Home(*pair);
            }
        }
        kept
    }

    fn base_pairs(&mut self, body: RegionId) {
        let bases: Vec<Base> = self
            .bases
            .iter()
            .filter(|base| base.body == body)
            .cloned()
            .collect();
        for Base {
            pair, fixed, least, ..
        } in bases
        {
            let mut first = true;
            for term in fixed {
                let from = self.term(term);
                if std::mem::take(&mut first) {
                    self.asm.copy_byte(from.byte(0), pair);
                    self.asm.copy_byte(from.byte(1), pair + 1);
                } else {
                    self.add_into(pair, from);
                }
            }
            if least > 0 {
                self.add_into(pair, Operand::Imm(u16::from(least)));
            }
        }
    }

    fn term(&mut self, term: Term) -> Operand {
        let from = match self.operand(term.value, T0) {
            Operand::Zp { at, .. } => Operand::Zp {
                at,
                width: term.width,
            },
            Operand::Imm(known) => return Operand::Imm(known << term.up),
        };
        if term.up == 0 {
            return from;
        }
        self.asm.copy_byte(from.byte(0), T0);
        self.asm.copy_byte(from.byte(1), T0 + 1);
        for _ in 0..term.up {
            self.asm.asl_zp(T0);
            self.asm.rol_zp(T0 + 1);
        }
        Operand::pair(T0)
    }

    fn add_into(&mut self, pair: u8, from: Operand) {
        self.asm.clc();
        self.asm.lda_zp(pair);
        self.accumulate(Binary::Add, from.byte(0));
        self.asm.sta_zp(pair);
        self.asm.lda_zp(pair + 1);
        self.accumulate(Binary::Add, from.byte(1));
        self.asm.sta_zp(pair + 1);
    }

    /// Returns the pair that reaches `address`, with the offset in `Y`, which
    /// is set after anything that might use it.
    fn reaching(&mut self, address: ValueId, offset: Offset) -> u8 {
        let [at, pages] = displacement(offset).to_le_bytes();
        let Some(reached) = self.reached[address.index()] else {
            let base = if pages == 0 {
                self.pointer(address)
            } else {
                self.paged(address, pages)
            };
            self.asm.ldy_imm(at);
            return base;
        };
        assert_eq!(
            pages, 0,
            "an address reached through `Y` is read within its reach"
        );
        // `Y` may still contain the index from the last byte reached with
        // it, and then only steps to this one.
        let named = y_name(self.named_as(reached.index), reached.scale);
        let past = at - reached.least;
        // Loading afresh costs a read of the byte, its shifts, and the steps
        // from there. Stepping back from where `Y` was left costs two cycles
        // a step.
        let afresh = if reached.scale == 0 {
            3 + 2 * u16::from(past)
        } else {
            12 + 2 * reached.scale
        };
        match self.asm.y_past(named) {
            Some(current) if current <= past => {
                for _ in current..past {
                    self.asm.iny();
                }
            }
            Some(current) if 2 * u16::from(current - past) < afresh => {
                for _ in past..current {
                    self.asm.dey();
                }
            }
            _ => self.index_y(reached, named, past),
        }
        reached.pair
    }

    /// `address` moved up `pages` of 256 bytes, in `PTR`: `Y` reaches only
    /// the first 256 bytes past a pointer.
    fn paged(&mut self, address: ValueId, pages: u8) -> u8 {
        self.read(PTR, address);
        self.asm.clc();
        self.asm.lda_zp(PTR + 1);
        self.asm.adc_imm(pages);
        self.asm.sta_zp(PTR + 1);
        PTR
    }

    fn index_y(&mut self, reached: Reached, named: u32, past: u8) {
        match self.operand(reached.index, T1) {
            Operand::Imm(known) => {
                self.asm
                    .ldy_imm((known.to_le_bytes()[0] << reached.scale) + past);
            }
            Operand::Zp { at, .. } if reached.scale == 0 => {
                self.asm.ldy_zp(at);
                self.asm.record_y(named, 0);
                for _ in 0..past {
                    self.asm.iny();
                }
            }
            // The shift and the addition of `past` happen in the
            // accumulator, because `Y` can only step by one.
            Operand::Zp { at, .. } => {
                self.asm.load(ByteOperand::Zero(at));
                for _ in 0..reached.scale {
                    self.asm.asl();
                }
                if past > 0 {
                    self.asm.clc();
                    self.asm.adc_imm(past);
                }
                self.asm.sta_zp(T1);
                self.asm.ldy_zp(T1);
                self.asm.record_y(named, past);
            }
        }
    }

    fn load_at(&mut self, width: Width, address: ValueId, offset: Offset, result: ValueId) {
        // A read taken where it lies is read by its one reader.
        if matches!(self.deferred[result.index()], Some(Deferred::Fetched(..))) {
            return;
        }
        let base = self.reaching(address, offset);
        // The result goes to its home unless that is the pair being read
        // through, whose low byte the read of the high byte still needs.
        let dest = match self.dest(result) {
            dest if dest == base => T0,
            dest => dest,
        };
        self.asm.lda_ind_y(base);
        self.asm.sta_zp(dest);
        if width == Width::Byte && !self.is_wide(result) && dest != T0 {
            self.commit(result, dest);
            return;
        }
        if width == Width::Byte {
            self.asm.lda_imm(0);
        } else {
            self.asm.iny();
            self.asm.lda_ind_y(base);
        }
        self.asm.sta_zp(dest + 1);
        self.commit(result, dest);
    }

    /// The byte at `place` in the argument at `argument`, through the
    /// vector of their addresses the start kept at `ARGV`. `PTR` reaches the
    /// argument's address in the vector, and `T0` its byte less the low byte
    /// of `place`, which `Y` adds.
    fn argument_byte(&mut self, argument: ValueId, place: ValueId, result: ValueId) {
        let argument = self.operand(argument, T0);
        let place = self.operand(place, T1);
        self.load(argument.byte(1));
        self.asm.sta_zp(PTR + 1);
        self.load(argument.byte(0));
        self.asm.asl();
        self.asm.rol_zp(PTR + 1);
        self.asm.clc();
        self.asm.adc_zp(ARGV);
        self.asm.sta_zp(PTR);
        self.asm.lda_zp(PTR + 1);
        self.asm.adc_zp(ARGV + 1);
        self.asm.sta_zp(PTR + 1);
        self.asm.ldy_imm(1);
        self.asm.lda_ind_y(PTR);
        self.asm.clc();
        self.accumulate(Binary::Add, place.byte(1));
        self.asm.sta_zp(T0 + 1);
        self.asm.dey();
        self.asm.lda_ind_y(PTR);
        self.asm.sta_zp(T0);
        match place.byte(0) {
            ByteOperand::Imm(value) => self.asm.ldy_imm(value),
            ByteOperand::Zero(at) => self.asm.ldy_zp(at),
        }
        self.asm.lda_ind_y(T0);
        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        if !self.is_wide(result) && dest != T0 {
            self.commit(result, dest);
            return;
        }
        self.asm.lda_imm(0);
        self.asm.sta_zp(dest + 1);
        self.commit(result, dest);
    }

    fn store_at(&mut self, width: Width, address: ValueId, offset: Offset, value: ValueId) {
        let from = self.operand(value, T0);
        let base = self.reaching(address, offset);
        self.load(from.byte(0));
        self.asm.sta_ind_y(base);
        if matches!(width, Width::Word) {
            self.asm.iny();
            self.load(from.byte(1));
            self.asm.sta_ind_y(base);
        }
    }

    fn known_address(&self, address: ValueId) -> Option<u16> {
        match self.source[address.index()] {
            Source::Const(word) => u16::try_from(word).ok(),
            _ => None,
        }
    }

    fn heap_start(&mut self, result: ValueId) {
        self.set_pair(T1, self.memory().heap_start);
        self.commit(result, T1);
    }

    fn heap_bytes(&mut self, result: ValueId) {
        let MemorySplit {
            heap_start,
            frames_end,
            ..
        } = self.memory();
        self.set_pair(T1, frames_end.saturating_sub(heap_start));
        self.commit(result, T1);
    }

    /// Arguments pass in fixed pairs, so the callee must copy them before
    /// anything it calls overwrites them.
    fn call(&mut self, function: FunctionId, args: &[ValueId], results: &[ValueId]) {
        self.pass(args);
        let target = self.starts[function.index()];
        self.asm.jsr(target);
        self.reach_frame();
        self.take_results(results);
    }

    fn take_results(&mut self, results: &[ValueId]) {
        for (index, &result) in results.iter().enumerate() {
            let index = u8::try_from(index).expect("a few results");
            assert!(index < RESULT_COUNT, "at most four results");
            self.commit(result, R0 + 2 * index);
        }
    }

    fn pass(&mut self, args: &[ValueId]) {
        for (index, &arg) in args.iter().enumerate() {
            let index = u8::try_from(index).expect("a few arguments");
            assert!(index < ARG_COUNT, "at most four arguments");
            self.read(ARGS + 2 * index, arg);
        }
    }

    /// Only explicit narrowing discards bits, including widths inside a byte.
    ///
    /// A promotion leaves a fitting value unchanged.
    fn convert(&mut self, class: Class, value: ValueId, result: ValueId) {
        let kept = bits(class);
        if self.same_place(value, result) && self.alias[result.index()] == Some(value) {
            return;
        }
        if kept <= 8 {
            self.narrow(kept, value, result);
            return;
        }
        // A byte widened is its byte and a zero above it, written where the
        // result lives without passing through a pair.
        if bits(self.program.class(value)) <= 8 {
            let from = self.operand(value, T0);
            self.put(result, from);
            return;
        }
        self.read(T0, value);
        let wide = self.is_wide(result);
        if kept == 0 {
            // Fixed0 has exactly one inhabitant: reduction modulo one.
            self.set_place(T0, 0, place_width(wide));
        } else if kept < bits(self.program.class(value)) && !self.fits_on_path(value, kept) {
            let byte = if kept <= 8 { T0 } else { T0 + 1 };
            let mask = ((1u16 << ((kept - 1) % 8 + 1)) - 1).to_le_bytes()[0];
            if mask != 0xFF {
                self.asm.lda_zp(byte);
                self.asm.and_imm(mask);
                self.asm.sta_zp(byte);
            }
            if kept <= 8 && wide {
                self.asm.lda_imm(0);
                self.asm.sta_zp(T0 + 1);
            }
        }
        self.commit(result, T0);
    }

    fn narrow(&mut self, kept: u16, value: ValueId, result: ValueId) {
        let stored_bits = self.stored(value);
        let from = self.operand(value, T0);
        let dest = self.dest(result);
        if kept == 0 {
            // Fixed0 has exactly one inhabitant: reduction modulo one.
            self.asm.lda_imm(0);
        } else {
            // A result kept in the frame is not yet there: `dest` is then
            // the pair it passes through, where a framed operand is read too.
            let lives_at_dest = matches!(self.source[result.index()], Source::Home(_));
            if kept >= stored_bits
                && lives_at_dest
                && matches!(from, Operand::Zp { at, .. } if at == dest)
            {
                return;
            }
            self.load(from.byte(0));
            let mask = ((1u16 << ((kept - 1) % 8 + 1)) - 1).to_le_bytes()[0];
            if kept < stored_bits && !self.fits_on_path(value, kept) && mask != 0xFF {
                self.asm.and_imm(mask);
            }
        }
        self.asm.sta_zp(dest);
        self.commit(result, dest);
    }

    /// Whether `operand` is a byte `X` or `Y` holds in its place, which only
    /// a step in that register may read.
    const fn held_in_register(&self, operand: Operand) -> bool {
        matches!(operand, Operand::Zp { at, .. } if self.asm.owns_x(at) || self.asm.owns_y(at))
    }

    /// A pair is stepped only when both its bytes belong to the value,
    /// because a byte in a pair says nothing of the byte above it.
    fn stepped(
        &mut self,
        op: Binary,
        left: Operand,
        right: Operand,
        dest: u8,
        width: Width,
    ) -> bool {
        let (
            Operand::Zp {
                at,
                width: operand_width,
            },
            Operand::Imm(1),
        ) = (left, right)
        else {
            return false;
        };
        if at != dest || !matches!(op, Binary::Add | Binary::Sub) {
            return false;
        }
        match (width, op) {
            (Width::Byte, _) if self.asm.owns_x(dest) => self.asm.step_x(op == Binary::Add),
            (Width::Byte, Binary::Add) if self.asm.owns_y(dest) => self.asm.step_y(),
            (Width::Word, _) if operand_width == Width::Word => self.step(op, dest),
            (Width::Byte, Binary::Add) => self.asm.inc_zp(dest),
            (Width::Byte, _) => self.asm.dec_zp(dest),
            _ => return false,
        }
        true
    }

    /// A byte added to a pair in place reaches the high half only as a carry,
    /// so a branch costs three cycles where there is none, against the eight
    /// of adding zero.
    fn carried_up(
        &mut self,
        op: Binary,
        left: Operand,
        right: Operand,
        dest: u8,
        width: Width,
    ) -> bool {
        let (
            Operand::Zp {
                at,
                width: Width::Word,
            },
            ByteOperand::Imm(0),
            Width::Word,
        ) = (left, right.byte(1), width)
        else {
            return false;
        };
        if at != dest || !matches!(op, Binary::Add | Binary::Sub) {
            return false;
        }
        let done = self.asm.label();
        if op == Binary::Add {
            self.asm.branch(Cc::NoCarry, done);
            self.asm.inc_zp(dest + 1);
        } else {
            self.asm.branch(Cc::Carry, done);
            self.asm.dec_zp(dest + 1);
        }
        self.asm.bind(done);
        true
    }

    fn arithmetic(
        &mut self,
        op: Binary,
        mut left: Operand,
        mut right: Operand,
        dest: u8,
        width: Width,
        carry_after: Option<bool>,
    ) {
        // `simplify` shifts a value added to itself only where it sees one
        // value read twice. It misses two values in the same place, and a
        // program passed straight to a target.
        if op == Binary::Add && left == right {
            self.shifted(Direction::Up, left, dest, 1, width);
            if let Some(carry) = carry_after {
                self.asm.record_carry(carry);
            }
            return;
        }
        // An operation whose operands commute starts from the one already
        // in the accumulator. This is byte-only because a word operation
        // starts at its low half while the preceding operation leaves its
        // high half in the accumulator.
        if matches!(op, Binary::Add | Binary::And | Binary::Or | Binary::Xor)
            && width == Width::Byte
            && self.asm.needs_load(left.byte(0))
            && !self.asm.needs_load(right.byte(0))
            && !self.held_in_register(left)
        {
            (left, right) = (right, left);
        }
        if self.stepped(op, left, right, dest, width) {
            return;
        }
        // Both low bytes are read before the low result is written, and both
        // high bytes before the high one, so the destination may be one of
        // the operands.
        self.load(left.byte(0));
        let low = self.begin_chain(op, right.byte(0));
        self.accumulate(op, low);
        self.asm.sta_zp(dest);
        if self.carried_up(op, left, right, dest, width) {
            return;
        }
        // A byte result has no high half to write, and its destination keeps
        // no high byte either.
        if width == Width::Byte {
            if let Some(carry) = carry_after {
                self.asm.record_carry(carry);
            }
            return;
        }
        self.load(left.byte(1));
        self.accumulate(op, right.byte(1));
        self.asm.sta_zp(dest + 1);
        if let Some(carry) = carry_after {
            self.asm.record_carry(carry);
        }
    }

    /// The second of two bitwise operations, the first deferred to it,
    /// starts from its own other operand and applies the first's two. All
    /// three are read before the result is written, since its place may be
    /// one of theirs.
    fn chain_bytes(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) -> bool {
        let (third, [first, second]) =
            match (self.deferred[left.index()], self.deferred[right.index()]) {
                (Some(Deferred::Chained(first, second)), _) => (right, [first, second]),
                (_, Some(Deferred::Chained(first, second))) => (left, [first, second]),
                _ => return false,
            };
        let third = self.operand(third, T0);
        let first = self.operand(first, T1);
        let second = self.operand(second, PTR);
        self.load(third.byte(0));
        self.accumulate(op, first.byte(0));
        self.accumulate(op, second.byte(0));
        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        self.commit(result, dest);
        true
    }

    /// An operation on a byte or word read through a pointer reads each
    /// byte where it lies: `Y` and the pointer first, since reaching may
    /// pass through `A`, then each byte of the other operand into `A` and
    /// the operation on the byte `Y` reaches. A byte read has a zero above.
    fn fetch_into(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) -> bool {
        if let (Some(Deferred::Fetched(..)), Some(Deferred::Fetched(..))) =
            (self.deferred[left.index()], self.deferred[right.index()])
        {
            self.fetch_both(op, left, right, result);
            return true;
        }
        let (other, address, offset, width) =
            match (self.deferred[left.index()], self.deferred[right.index()]) {
                (_, Some(Deferred::Fetched(address, offset, width))) => {
                    (left, address, offset, width)
                }
                (Some(Deferred::Fetched(address, offset, width)), _) => {
                    (right, address, offset, width)
                }
                _ => return false,
            };
        let other = self.operand(other, T0);
        self.fetch_with(op, other, (address, offset, width), result);
        true
    }

    /// The pair a read taken where it lies is reached through and its first
    /// byte's index, when that needs neither `A` nor a step of a loop's
    /// index: an address in a pair of its own, its bytes in the first page.
    fn plainly_reached(&self, address: ValueId, offset: Offset, width: Width) -> Option<(u8, u8)> {
        let Source::Home(home) = self.source[address.index()] else {
            return None;
        };
        let [at, pages] = displacement(offset).to_le_bytes();
        let last = u8::from(width != Width::Byte);
        (self.is_wide(address)
            && self.reached[address.index()].is_none()
            && pages == 0
            && at.checked_add(last).is_some())
        .then_some((home, at))
    }

    /// Both operands read where they lie: each byte of the left one into
    /// `A` and the operation on the right one's, `Y` set for each. Where
    /// either needs `A` to be reached, the left one is read into `T0` first,
    /// as [`Self::fetch_left_first`] says.
    fn fetch_both(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) {
        let fetched = |value: ValueId| match self.deferred[value.index()] {
            Some(Deferred::Fetched(address, offset, width)) => (address, offset, width),
            _ => unreachable!("both operands are read where they lie"),
        };
        let (left_read, right_read) = (fetched(left), fetched(right));
        let wide = self.is_wide(result);
        let plain = |lowering: &Self, (address, offset, width): (ValueId, Offset, Width)| {
            lowering.plainly_reached(address, offset, width)
        };
        let (Some((left_base, left_at)), Some((right_base, right_at))) =
            (plain(self, left_read), plain(self, right_read))
        else {
            self.fetch_left_first(op, left_read, right_read, result);
            return;
        };
        let dest = self.dest(result);
        let mut mnemonic = None;
        for byte in 0..if wide { 2u8 } else { 1 } {
            if byte == 0 || left_read.2 != Width::Byte {
                self.asm.ldy_imm(left_at + byte);
                self.asm.lda_ind_y(left_base);
            } else {
                self.asm.lda_imm(0);
            }
            let applied = *mnemonic.get_or_insert_with(|| self.starting(op));
            if byte == 0 || right_read.2 != Width::Byte {
                self.asm.ldy_imm(right_at + byte);
                self.asm.op_ind_y(applied, right_base);
            } else {
                self.accumulate(op, ByteOperand::Imm(0));
            }
            self.asm.sta_zp(dest + byte);
        }
        self.commit(result, dest);
    }

    /// Both operands read where they lie, the left one into `T0` first,
    /// since reaching either may pass through `A`.
    fn fetch_left_first(
        &mut self,
        op: Binary,
        (address, offset, width): (ValueId, Offset, Width),
        right_read: (ValueId, Offset, Width),
        result: ValueId,
    ) {
        let base = self.reaching(address, offset);
        self.asm.lda_ind_y(base);
        self.asm.sta_zp(T0);
        if self.is_wide(result) {
            if width == Width::Byte {
                self.asm.lda_imm(0);
            } else {
                self.asm.iny();
                self.asm.lda_ind_y(base);
            }
            self.asm.sta_zp(T0 + 1);
        }
        self.fetch_with(op, Operand::pair(T0), right_read, result);
    }

    /// The operation on `other`, byte by byte in `A`, and the read taken
    /// where it lies.
    fn fetch_with(
        &mut self,
        op: Binary,
        other: Operand,
        (address, offset, width): (ValueId, Offset, Width),
        result: ValueId,
    ) {
        let base = self.reaching(address, offset);
        let dest = self.dest(result);
        self.load(other.byte(0));
        let mnemonic = self.starting(op);
        self.asm.op_ind_y(mnemonic, base);
        self.asm.sta_zp(dest);
        if self.is_wide(result) {
            self.load(other.byte(1));
            if width == Width::Byte {
                self.accumulate(op, ByteOperand::Imm(0));
            } else {
                self.asm.iny();
                self.asm.op_ind_y(mnemonic, base);
            }
            self.asm.sta_zp(dest + 1);
        }
        self.commit(result, dest);
    }

    /// The instruction that applies `op` to a byte, with carry clear for
    /// the first byte of a sum and set for a difference's.
    fn starting(&mut self, op: Binary) -> Mnemonic {
        match op {
            Binary::Add => {
                if self.asm.known_carry() != Some(false) {
                    self.asm.clc();
                }
                Mnemonic::Adc
            }
            Binary::Sub => {
                if self.asm.known_carry() != Some(true) {
                    self.asm.sec();
                }
                Mnemonic::Sbc
            }
            Binary::And => Mnemonic::And,
            Binary::Or => Mnemonic::Ora,
            Binary::Xor => Mnemonic::Eor,
            _ => unreachable!("only these read a byte where it lies"),
        }
    }

    /// A byte and a byte shifted up by eight, or'd or added, are a pair's
    /// halves. Both are read before either is written, since the shifted
    /// byte's place may be the pair's.
    fn join_bytes(&mut self, left: ValueId, right: ValueId, result: ValueId) -> bool {
        let (low, high) = match (self.deferred[left.index()], self.deferred[right.index()]) {
            (Some(Deferred::Joined(high)), _) => (right, high),
            (_, Some(Deferred::Joined(high))) => (left, high),
            _ => return false,
        };
        let dest = self.dest(result);
        if matches!(self.source[low.index()], Source::Home(home) if home == dest) {
            // The pair lives where the low byte does, so only the high byte
            // is written.
            let high = self.operand(high, T1);
            self.load(high.byte(0));
            self.asm.sta_zp(dest + 1);
            self.commit(result, dest);
            return true;
        }
        let low = self.operand(low, T0);
        let high = self.operand(high, T1);
        self.load(low.byte(0));
        match high.byte(0) {
            ByteOperand::Imm(value) => self.asm.ldx_imm(value),
            ByteOperand::Zero(at) => self.asm.ldx_zp(at),
        }
        self.asm.sta_zp(dest);
        self.asm.stx_zp(dest + 1);
        self.commit(result, dest);
        true
    }

    fn may_borrow(&self, left: ValueId, right: ValueId) -> bool {
        may_borrow(self.program, left, right)
    }

    /// The caller must ensure that `left - right` does not borrow.
    fn difference(&mut self, left: Operand, right: Operand, result: ValueId) {
        let dest = self.dest(result);
        let width = if self.is_wide(result) {
            Width::Word
        } else {
            Width::Byte
        };
        if self.stepped(Binary::Sub, left, right, dest, width) {
            self.commit(result, dest);
            return;
        }
        self.load(left.byte(0));
        let low = self.begin_chain(Binary::Sub, right.byte(0));
        self.accumulate(Binary::Sub, low);
        self.asm.sta_zp(dest);
        if self.is_wide(result) {
            self.load(left.byte(1));
            self.accumulate(Binary::Sub, right.byte(1));
            self.asm.sta_zp(dest + 1);
        }
        self.commit(result, dest);
    }

    /// The subtraction is the test, because its carry is set exactly when
    /// `left` is at least `right`.
    fn monus(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let borrows = self.may_borrow(left, right);
        let left = self.operand(left, T0);
        let right = self.operand(right, T1);
        let dest = self.dest(result);
        let wide = self.is_wide(result);
        if !borrows {
            return self.difference(left, right, result);
        }
        // High bytes that are the same literal or place leave the borrow that
        // the low bytes set.
        let ties = left.byte(1) == right.byte(1);
        if ties || wide {
            self.load(left.byte(0));
            let low = self.begin_chain(Binary::Sub, right.byte(0));
            self.accumulate(Binary::Sub, low);
            self.asm.sta_zp(dest);
            if !ties || wide {
                self.load(left.byte(1));
                self.accumulate(Binary::Sub, right.byte(1));
                if wide {
                    self.asm.sta_zp(dest + 1);
                }
            }
            let kept = self.asm.label();
            self.asm.branch(Cc::Carry, kept);
            self.clear(dest, place_width(wide));
            self.asm.bind(kept);
        } else {
            // Subtracting the high bytes only for the borrow would push the
            // low byte out of A, so the comparison decides first.
            let under = self.asm.label();
            let done = self.asm.label();
            self.branch_if_holds(Relation::Less, left, right, under);
            self.load(left.byte(0));
            let low = self.begin_chain(Binary::Sub, right.byte(0));
            self.accumulate(Binary::Sub, low);
            self.asm.sta_zp(dest);
            self.asm.jmp(done);
            self.asm.bind(under);
            self.clear(dest, Width::Byte);
            self.asm.bind(done);
        }
        self.commit(result, dest);
    }

    fn clear(&mut self, at: u8, width: Width) {
        self.asm.copy_byte(ByteOperand::Imm(0), at);
        if width == Width::Word {
            self.asm.copy_byte(ByteOperand::Imm(0), at + 1);
        }
    }

    /// A literal can absorb a carry already set the other way: with carry set,
    /// `adc #v-1` gives what `adc #v` gives with it clear, carry out included,
    /// and with carry clear `sbc #v-1` gives what `sbc #v` gives.
    fn begin_chain(&mut self, op: Binary, right: ByteOperand) -> ByteOperand {
        match (op, right, self.asm.known_carry()) {
            (Binary::Add, ByteOperand::Imm(value), Some(true))
            | (Binary::Sub, ByteOperand::Imm(value), Some(false))
                if value > 0 =>
            {
                ByteOperand::Imm(value - 1)
            }
            (Binary::Add, ..) => {
                self.asm.clc();
                right
            }
            (Binary::Sub, ..) => {
                self.asm.sec();
                right
            }
            // No carry goes between the bytes of a bitwise operation.
            (Binary::And | Binary::Or | Binary::Xor, ..) => right,
            _ => unreachable!("multiply/divide use bitwise legalization"),
        }
    }

    fn step(&mut self, op: Binary, dest: u8) {
        let done = self.asm.label();
        match op {
            Binary::Add => {
                self.asm.inc_zp(dest);
                self.asm.branch(Cc::NotEqual, done);
                self.asm.inc_zp(dest + 1);
            }
            Binary::Sub => {
                self.asm.lda_zp(dest);
                self.asm.branch(Cc::NotEqual, done);
                self.asm.dec_zp(dest + 1);
            }
            _ => unreachable!("multiply/divide use bitwise legalization"),
        }
        self.asm.bind(done);
        if matches!(op, Binary::Sub) {
            self.asm.dec_zp(dest);
        }
    }

    /// The carry joins the halves, and neither the store of one byte nor the
    /// load of the next touches it, so a shift up starts at the low byte and a
    /// shift down at the high one.
    fn shifted(&mut self, direction: Direction, value: Operand, dest: u8, by: u16, width: Width) {
        if width == Width::Byte {
            return self.shifted_byte(direction, value, dest, by);
        }
        let (first, second) = match direction {
            Direction::Up => (0, 1),
            Direction::Down => (1, 0),
        };
        if self.shifted_by_bytes(direction, value, dest, by) {
            return;
        }
        self.load(value.byte(first));
        match direction {
            Direction::Up => self.asm.asl(),
            Direction::Down => self.asm.lsr(),
        }
        self.asm.sta_zp(dest + first);
        self.load(value.byte(second));
        match direction {
            Direction::Up => self.asm.rol(),
            Direction::Down => self.asm.ror(),
        }
        self.asm.sta_zp(dest + second);
        for _ in 1..by {
            match direction {
                Direction::Up => {
                    self.asm.asl_zp(dest);
                    self.asm.rol_zp(dest + 1);
                }
                Direction::Down => {
                    self.asm.lsr_zp(dest + 1);
                    self.asm.ror_zp(dest);
                }
            }
        }
    }

    fn shifted_byte(&mut self, direction: Direction, value: Operand, dest: u8, by: u16) {
        self.load(value.byte(0));
        for _ in 0..by {
            match direction {
                Direction::Up => self.asm.asl(),
                Direction::Down => self.asm.lsr(),
            }
        }
        self.asm.sta_zp(dest);
    }

    /// A shift by seven is a byte move and one shift back through the carry,
    /// which takes twenty cycles where one place at a time takes seventy.
    fn shifted_by_bytes(
        &mut self,
        direction: Direction,
        value: Operand,
        dest: u8,
        by: u16,
    ) -> bool {
        // Each half is read before the other is written, so the pair may be
        // shifted in place.
        let (crosses, left) = match direction {
            Direction::Up => (0, 1),
            Direction::Down => (1, 0),
        };
        match by {
            8..=15 => {
                self.load(value.byte(crosses));
                for _ in 8..by {
                    match direction {
                        Direction::Up => self.asm.asl(),
                        Direction::Down => self.asm.lsr(),
                    }
                }
                self.asm.sta_zp(dest + left);
                self.asm.copy_byte(ByteOperand::Imm(0), dest + crosses);
            }
            7 => {
                self.load(value.byte(left));
                match direction {
                    Direction::Up => self.asm.lsr(),
                    Direction::Down => self.asm.asl(),
                }
                self.load(value.byte(crosses));
                match direction {
                    Direction::Up => self.asm.ror(),
                    Direction::Down => self.asm.rol(),
                }
                self.asm.sta_zp(dest + left);
                self.asm.lda_imm(0);
                match direction {
                    Direction::Up => self.asm.ror(),
                    Direction::Down => self.asm.rol(),
                }
                self.asm.sta_zp(dest + crosses);
            }
            _ => return false,
        }
        true
    }

    /// The original remains in its home until the final store, so the result
    /// may share that home without losing the addend.
    fn multiply_by_three(&mut self, value: ValueId, result: ValueId) -> bool {
        if self.needed(result) > 8 {
            return false;
        }
        let from = self.operand(value, T0);
        let dest = self.dest(result);
        self.load(from.byte(0));
        self.asm.asl();
        if self.upper_bound(value).is_some_and(|high| high < 128) {
            self.asm.record_carry(false);
        }
        self.asm.clc();
        self.accumulate(Binary::Add, from.byte(0));
        if self
            .upper_bound(value)
            .and_then(|high| high.checked_mul(3))
            .is_some_and(|high| high < 256)
        {
            self.asm.record_carry(false);
        }
        self.asm.sta_zp(dest);
        self.commit(result, dest);
        true
    }

    /// Multiplying by seven this way takes 17 cycles, where the loop that
    /// finds the bits as it runs takes some sixty.
    fn multiply_by(&mut self, value: ValueId, by: u16, result: ValueId) -> bool {
        // Only the low byte of the product is kept, so only the low byte of
        // the multiplier counts.
        let by = by.to_le_bytes()[0];
        if self.needed(result) > 8 || by < 2 {
            return false;
        }
        let from = self.operand(value, T0);
        let dest = self.dest(result);
        // The original remains in its home until the final store, so the
        // result may share that home without losing the addend.
        self.load(from.byte(0));
        for bit in (0..by.ilog2()).rev() {
            self.asm.asl();
            if by >> bit & 1 == 1 {
                self.asm.clc();
                self.accumulate(Binary::Add, from.byte(0));
            }
        }
        self.asm.sta_zp(dest);
        self.commit(result, dest);
        true
    }

    /// Both source bytes are consumed before the result is written, so the
    /// result may share either source's home.
    fn halve_sum(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let mut left = self.operand(left, T0);
        let mut right = self.operand(right, T1);
        if self.asm.needs_load(left.byte(0)) && !self.asm.needs_load(right.byte(0)) {
            (left, right) = (right, left);
        }
        self.load(left.byte(0));
        self.asm.clc();
        self.accumulate(Binary::Add, right.byte(0));
        // The rotate keeps the sum's ninth bit, which is in the carry.
        self.asm.ror();
        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        self.commit(result, dest);
    }

    /// This is White Flame's 2003 early-exit layout, which clobbers the scratch
    /// bytes and keeps only the low product byte, so overflow and signedness
    /// do not matter.
    fn multiply_byte(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let (mut multiplicand, mut multiplier) = (left, right);
        let left_high = self.upper_bound(left);
        let right_high = self.upper_bound(right);
        if left_high.is_some_and(|left| right_high.is_none_or(|right| left < right)) {
            (multiplicand, multiplier) = (multiplier, multiplicand);
        }
        let multiplicand = self.operand(multiplicand, T0);
        let multiplier = self.operand(multiplier, T1);
        self.load(multiplicand.byte(0));
        self.asm.sta_zp(T0);
        self.load(multiplier.byte(0));
        self.asm.sta_zp(T1);
        self.routine(Routine::ByteProduct);
        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        self.commit(result, dest);
    }

    /// The product of the bytes in `T0` and `T1`, in A.
    fn byte_product(&mut self) {
        let add = self.asm.label();
        let loop_ = self.asm.label();
        let enter = self.asm.label();
        self.asm.lda_imm(0);
        self.asm.branch(Cc::Equal, enter);
        self.asm.bind_reentered(add);
        self.asm.clc();
        self.asm.adc_zp(T0);
        self.asm.bind_reentered(loop_);
        self.asm.asl_zp(T0);
        self.asm.bind(enter);
        self.asm.lsr_zp(T1);
        self.asm.branch(Cc::Carry, add);
        self.asm.branch(Cc::NotEqual, loop_);
    }

    /// Two bytes into a word, a bit of the multiplier at a time: the sum so
    /// far is the product's high byte, in A, and each bit it shifts out
    /// enters the multiplier's byte as the multiplier's own bits leave it,
    /// so eight steps leave the low byte where the multiplier was. This
    /// destroys only the scratch pairs and X.
    fn multiply_bytes(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let multiplicand = self.operand(left, T0);
        let multiplier = self.operand(right, T1);
        self.load(multiplicand.byte(0));
        self.asm.sta_zp(T0);
        self.load(multiplier.byte(0));
        self.asm.sta_zp(T1);
        self.routine(Routine::BytesProduct);
        self.commit(result, T1);
    }

    /// The product of the bytes in `T0` and `T1`, in the pair `T1`.
    fn bytes_product(&mut self) {
        self.asm.lda_imm(0);
        self.asm.ldx_imm(8);
        self.asm.lsr_zp(T1);
        let head = self.asm.label();
        let skip = self.asm.label();
        self.asm.bind_reentered(head);
        self.asm.branch(Cc::NoCarry, skip);
        self.asm.clc();
        self.asm.adc_zp(T0);
        self.asm.bind(skip);
        self.asm.ror();
        self.asm.ror_zp(T1);
        self.asm.dex();
        self.asm.branch(Cc::NotEqual, head);
        self.asm.sta_zp(T1 + 1);
    }

    /// `routine` here, in line where this is the only place that needs it,
    /// and otherwise as a call to the one copy.
    fn routine(&mut self, routine: Routine) {
        let at = routine.index();
        let routines = &mut self.routines;
        routines.seen[at] += 1;
        if routines.needed.len() <= routines.function {
            routines.needed.resize(routines.function + 1, 0);
        }
        routines.needed[routines.function] |= 1 << at;
        if routines.sites[at] < 2 {
            self.routine_loop(routine);
            return;
        }
        let label = self.routines.labels[at].unwrap_or_else(|| self.asm.label());
        self.routines.labels[at] = Some(label);
        self.asm.jsr(label);
    }

    fn routine_loop(&mut self, routine: Routine) {
        match routine {
            Routine::ByteProduct => self.byte_product(),
            Routine::BytesProduct => self.bytes_product(),
            Routine::Product => self.multiply(),
            Routine::Quotient => self.divide(),
            Routine::WideProduct => self.multiply_wide(),
        }
    }

    /// Each routine that is called, after the functions that call it.
    fn write_routines(&mut self) {
        for routine in Routine::ALL {
            let Some(label) = self.routines.labels[routine.index()] else {
                continue;
            };
            self.asm.bind_reentered(label);
            self.asm.movable(label);
            self.routine_loop(routine);
            self.asm.rts();
        }
    }

    /// This destroys only the scratch pairs and X, and the fit proof
    /// guarantees that the final product fits.
    fn multiply(&mut self) {
        self.set_pair(PTR, 0);
        self.asm.ldx_imm(16);
        let head = self.asm.label();
        let skip = self.asm.label();
        self.asm.bind_reentered(head);
        self.asm.lsr_zp(T1 + 1);
        self.asm.ror_zp(T1);
        self.asm.branch(Cc::NoCarry, skip);
        self.arithmetic(
            Binary::Add,
            Operand::pair(PTR),
            Operand::pair(T0),
            PTR,
            Width::Word,
            None,
        );
        self.asm.bind(skip);
        self.asm.asl_zp(T0);
        self.asm.rol_zp(T0 + 1);
        self.asm.dex();
        self.asm.branch(Cc::NotEqual, head);
    }

    /// The low 64 bits of the product of the numbers in the first and the
    /// next four argument pairs, in the result pairs. From the multiplier's
    /// top bit down, the product so far is doubled, and the multiplicand
    /// added where the bit is set. This leaves the multiplier zero.
    fn multiply_wide(&mut self) {
        const BYTES: u8 = 8;
        const MULTIPLIER: u8 = ARGS + BYTES;
        for at in 0..BYTES {
            self.asm.copy_byte(ByteOperand::Imm(0), R0 + at);
        }
        self.asm.ldx_imm(8 * BYTES);
        let head = self.asm.label();
        let skip = self.asm.label();
        self.asm.bind_reentered(head);
        for number in [R0, MULTIPLIER] {
            self.asm.asl_zp(number);
            for at in 1..BYTES {
                self.asm.rol_zp(number + at);
            }
        }
        self.asm.branch(Cc::NoCarry, skip);
        self.asm.clc();
        for at in 0..BYTES {
            self.asm.lda_zp(R0 + at);
            self.asm.adc_zp(ARGS + at);
            self.asm.sta_zp(R0 + at);
        }
        self.asm.bind(skip);
        self.asm.dex();
        self.asm.branch(Cc::NotEqual, head);
    }

    /// Restoring unsigned long division leaves the quotient in T0 and the
    /// remainder in PTR.
    fn divide(&mut self) {
        let zero = self.asm.label();
        let done = self.asm.label();
        let head = self.asm.label();
        let subtract = self.asm.label();
        let next = self.asm.label();
        self.set_pair(PTR, 0);
        self.asm.lda_zp(T1);
        self.asm.ora_zp(T1 + 1);
        self.asm.branch(Cc::Equal, zero);
        self.asm.ldx_imm(16);
        self.asm.bind_reentered(head);
        self.asm.asl_zp(T0);
        self.asm.rol_zp(T0 + 1);
        self.asm.rol_zp(PTR);
        self.asm.rol_zp(PTR + 1);
        // The carry out of the remainder is its seventeenth bit, not something
        // to discard before deciding to subtract.
        self.asm.branch(Cc::Carry, subtract);
        self.branch_if_holds(Relation::Less, Operand::pair(PTR), Operand::pair(T1), next);
        self.asm.bind(subtract);
        self.arithmetic(
            Binary::Sub,
            Operand::pair(PTR),
            Operand::pair(T1),
            PTR,
            Width::Word,
            None,
        );
        self.asm.inc_zp(T0); // The shifted-in quotient bit was zero.
        self.asm.bind(next);
        self.asm.dex();
        self.asm.branch(Cc::NotEqual, head);
        self.asm.jmp(done);
        self.asm.bind(zero);
        self.asm.copy_byte(ByteOperand::Zero(T0), PTR);
        self.asm.copy_byte(ByteOperand::Zero(T0 + 1), PTR + 1);
        self.set_pair(T0, 0);
        self.asm.bind(done);
    }

    fn load(&mut self, byte: ByteOperand) {
        self.asm.load(byte);
    }

    fn accumulate(&mut self, op: Binary, byte: ByteOperand) {
        match (op, byte) {
            (Binary::Add, ByteOperand::Imm(value)) => self.asm.adc_imm(value),
            (Binary::Add, ByteOperand::Zero(at)) => self.asm.adc_zp(at),
            (Binary::Sub, ByteOperand::Imm(value)) => self.asm.sbc_imm(value),
            (Binary::Sub, ByteOperand::Zero(at)) => self.asm.sbc_zp(at),
            (Binary::And, byte) => self.asm.logic(Mnemonic::And, byte),
            (Binary::Or, byte) => self.asm.logic(Mnemonic::Ora, byte),
            (Binary::Xor, byte) => self.asm.logic(Mnemonic::Eor, byte),
            _ => unreachable!("multiply/divide use bitwise legalization"),
        }
    }

    fn compare_byte(&mut self, left: ByteOperand, right: ByteOperand) {
        // Comparing through X preserves a different byte already in A. The
        // argument hook returns a word in A:X, so its high half can be tested
        // without a spill.
        if self.asm.needs_load(left) && self.asm.is_in_x(left) {
            match right {
                ByteOperand::Imm(value) => self.asm.cpx_imm(value),
                ByteOperand::Zero(at) => self.asm.cpx_zp(at),
            }
            return;
        }
        // An index `Y` holds in its place is compared where it is.
        if self.asm.is_in_y(left) {
            match right {
                ByteOperand::Imm(value) => self.asm.cpy_imm(value),
                ByteOperand::Zero(at) => self.asm.cpy_zp(at),
            }
            return;
        }
        self.load(left);
        match right {
            ByteOperand::Imm(value) => self.asm.cmp_imm(value),
            ByteOperand::Zero(at) => self.asm.cmp_zp(at),
        }
    }

    /// The result is in Z only, and a branch on carry must not read it.
    fn test_equal(&mut self, left: ByteOperand, right: ByteOperand) {
        if is_zero(right) {
            if self.asm.is_reflected_in_z(left) {
                return;
            }
            // Loading the byte sets Z, but a byte that `X` holds is compared
            // without a load.
            if matches!(left, ByteOperand::Zero(_))
                && !self.asm.is_in_x(left)
                && !self.asm.is_in_y(left)
            {
                self.load(left);
                if self.asm.is_reflected_in_z(left) {
                    return;
                }
            }
        }
        self.compare_byte(left, right);
    }

    /// High bytes that are the same literal or place tie, so the low byte
    /// decides alone, by one branch with no label after it for anything else
    /// to land on.
    fn branch_if_low_holds(
        &mut self,
        relation: Relation,
        left: Operand,
        right: Operand,
        yes: super::asm::Label,
    ) {
        let cc = match relation {
            Relation::Equal => {
                self.test_equal(left.byte(0), right.byte(0));
                Cc::Equal
            }
            Relation::Less if self.compares_back(left.byte(0), right.byte(0)) => {
                // Below is above the other way round: carry without equal.
                let no = self.asm.label();
                self.compare_byte(right.byte(0), left.byte(0));
                self.asm.branch(Cc::Equal, no);
                self.asm.branch(Cc::Carry, yes);
                self.asm.bind(no);
                return;
            }
            Relation::Less => {
                self.compare_byte(left.byte(0), right.byte(0));
                Cc::NoCarry
            }
            Relation::FloatNotAbove(_) => {
                unreachable!("accepted only where the target compares floats")
            }
        };
        self.asm.branch(cc, yes);
    }

    /// Whether a byte comparison is cheaper the other way round: the right
    /// byte is in A, and the left would be loaded over it, where comparing
    /// A with the left byte reads both where they are.
    const fn compares_back(&self, left: ByteOperand, right: ByteOperand) -> bool {
        self.asm.needs_load(left)
            && !self.asm.is_in_x(left)
            && !self.asm.is_in_y(left)
            && !self.asm.needs_load(right)
    }

    fn branch_if_holds(
        &mut self,
        relation: Relation,
        left: Operand,
        right: Operand,
        yes: super::asm::Label,
    ) {
        if left.byte(1) == right.byte(1) {
            return self.branch_if_low_holds(relation, left, right, yes);
        }
        let no = self.asm.label();
        match relation {
            Relation::Equal => {
                self.test_equal(left.byte(0), right.byte(0));
                self.asm.branch(Cc::NotEqual, no);
                self.test_equal(left.byte(1), right.byte(1));
                self.asm.branch(Cc::Equal, yes);
            }
            // The comparison is unsigned. Nothing is below zero, so against a
            // zero high byte only Z is read.
            Relation::Less if is_zero(right.byte(1)) => {
                self.test_equal(left.byte(1), right.byte(1));
                self.asm.branch(Cc::NotEqual, no);
                self.compare_byte(left.byte(0), right.byte(0));
                self.asm.branch(Cc::NoCarry, yes);
            }
            Relation::Less => {
                self.compare_byte(left.byte(1), right.byte(1));
                self.asm.branch(Cc::NoCarry, yes);
                self.asm.branch(Cc::NotEqual, no);
                self.compare_byte(left.byte(0), right.byte(0));
                self.asm.branch(Cc::NoCarry, yes);
            }
            Relation::FloatNotAbove(_) => {
                unreachable!("accepted only where the target compares floats")
            }
        }
        self.asm.bind(no);
    }

    fn branch_unless_holds(
        &mut self,
        relation: Relation,
        left: Operand,
        right: Operand,
        no: super::asm::Label,
    ) {
        match relation {
            Relation::Equal => {
                self.test_equal(left.byte(0), right.byte(0));
                self.asm.branch(Cc::NotEqual, no);
                if left.byte(1) != right.byte(1) {
                    self.test_equal(left.byte(1), right.byte(1));
                    self.asm.branch(Cc::NotEqual, no);
                }
            }
            Relation::Less
                if left.byte(1) == right.byte(1)
                    && self.compares_back(left.byte(0), right.byte(0)) =>
            {
                // Not below is not above the other way round: no carry, or
                // equal.
                self.compare_byte(right.byte(0), left.byte(0));
                self.asm.branch(Cc::NoCarry, no);
                self.asm.branch(Cc::Equal, no);
            }
            Relation::Less if left.byte(1) == right.byte(1) => {
                self.compare_byte(left.byte(0), right.byte(0));
                self.asm.branch(Cc::Carry, no);
            }
            Relation::Less if is_zero(right.byte(1)) => {
                self.test_equal(left.byte(1), right.byte(1));
                self.asm.branch(Cc::NotEqual, no);
                self.compare_byte(left.byte(0), right.byte(0));
                self.asm.branch(Cc::Carry, no);
            }
            Relation::Less => {
                self.compare_byte(left.byte(1), right.byte(1));
                let yes = self.asm.label();
                self.asm.branch(Cc::NoCarry, yes);
                self.asm.branch(Cc::NotEqual, no);
                self.compare_byte(left.byte(0), right.byte(0));
                self.asm.branch(Cc::Carry, no);
                self.asm.bind(yes);
            }
            Relation::FloatNotAbove(_) => {
                unreachable!("accepted only where the target compares floats")
            }
        }
    }

    fn comparison(&mut self, comparison: Comparison, dest: u8) {
        let yes = self.asm.label();
        let done = self.asm.label();
        self.decide(comparison, When::Holds, yes);
        self.set_pair(dest, 0);
        self.asm.jmp(done);
        self.asm.bind(yes);
        self.set_pair(dest, 1);
        self.asm.bind(done);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one call per op; the length is the patterns"
    )]
    fn instruction(&mut self, op: &Op, results: &[ValueId]) {
        let program = self.program;
        // A value computed only to form a reached address is never read.
        if results
            .first()
            .is_some_and(|result| self.unbuilt[result.index()])
        {
            return;
        }
        match op {
            Op::NaturalConstant(_) => unreachable!("target acceptance rejects arbitrary precision"),
            Op::Float { .. } => unreachable!("this target says it computes no floats"),
            Op::Count { .. } => unreachable!("this target says it counts no bits itself"),
            Op::Truncate { .. } => unreachable!("this target says it truncates no float itself"),
            Op::Frame { .. } => unreachable!("target acceptance rejects frame slots"),
            Op::Block { .. } => unreachable!("preparation writes out block operations here"),
            Op::Select { .. } => unreachable!("target preparation writes a select as a branch"),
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
            Op::Constant { .. } | Op::AddressOf(_) | Op::MayNotEnd => {}
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => {
                // A difference that cannot borrow reads a byte where it
                // lies as a subtraction does.
                if !self.may_borrow(*left, *right)
                    && self.fetch_into(Binary::Sub, *left, *right, results[0])
                {
                    return;
                }
                self.monus(*left, *right, results[0]);
            }
            Op::Binary { op, left, right } => {
                if matches!(
                    self.deferred[results[0].index()],
                    Some(Deferred::Halved(..) | Deferred::Chained(..))
                ) {
                    return;
                }
                if self.chain_bytes(*op, *left, *right, results[0]) {
                    return;
                }
                // A sum equal to an operand whose place it shares is
                // already there. One with a place of its own is written.
                if self.alias[results[0].index()]
                    .is_some_and(|from| self.same_place(from, results[0]))
                {
                    return;
                }
                if self.join_bytes(*left, *right, results[0]) {
                    return;
                }
                if self.fetch_into(*op, *left, *right, results[0]) {
                    return;
                }
                if *op == Binary::Mul {
                    let scaled = match (self.constant(*left), self.constant(*right)) {
                        (Some(3), _) => Some(*right),
                        (_, Some(3)) => Some(*left),
                        _ => None,
                    };
                    if scaled.is_some_and(|value| self.multiply_by_three(value, results[0])) {
                        return;
                    }
                    let known = match (self.constant(*left), self.constant(*right)) {
                        (Some(by), _) => Some((*right, by)),
                        (_, Some(by)) => Some((*left, by)),
                        _ => None,
                    };
                    if known.is_some_and(|(value, by)| self.multiply_by(value, by, results[0])) {
                        return;
                    }
                    if self.needed(results[0]) <= 8 {
                        self.multiply_byte(*left, *right, results[0]);
                        return;
                    }
                    if [*left, *right]
                        .into_iter()
                        .all(|value| self.upper_bound(value).is_some_and(|high| high <= 0xFF))
                    {
                        self.multiply_bytes(*left, *right, results[0]);
                        return;
                    }
                }
                if matches!(op, Binary::Mul | Binary::Div | Binary::Mod) {
                    // Copy both operands before touching any destination: loop
                    // coalescing may give it the same home as an input.
                    self.read(T0, *left);
                    self.read(T1, *right);
                    let pair = if *op == Binary::Mul {
                        self.routine(Routine::Product);
                        PTR
                    } else {
                        self.routine(Routine::Quotient);
                        if *op == Binary::Div { T0 } else { PTR }
                    };
                    self.commit(results[0], pair);
                    return;
                }
                let left_id = *left;
                let right_id = *right;
                let left = self.operand(left_id, T0);
                let right = self.operand(right_id, T1);
                // The width is what readers need, not what the result can
                // hold, so a sum narrowed at once has a high half that nothing
                // reads or writes.
                let width = if self.needed(results[0]) <= 8 {
                    Width::Byte
                } else {
                    Width::Word
                };
                let bits = if width == Width::Byte { 8 } else { 16 };
                let carry_after = (*op == Binary::Add
                    && self
                        .upper_bound(left_id)
                        .zip(self.upper_bound(right_id))
                        .is_some_and(|(left, right)| {
                            left.checked_add(right)
                                .is_some_and(|sum| sum < (1u64 << bits))
                        }))
                .then_some(false);
                let dest = self.dest(results[0]);
                self.arithmetic(*op, left, right, dest, width, carry_after);
                self.commit(results[0], dest);
            }
            Op::Shift {
                direction,
                value,
                by,
            } => {
                if matches!(self.deferred[results[0].index()], Some(Deferred::Joined(_))) {
                    return;
                }
                if *direction == Direction::Down
                    && *by == 1
                    && let Some(Deferred::Halved(left, right)) = self.deferred[value.index()]
                {
                    self.halve_sum(left, right, results[0]);
                    return;
                }
                // A shift down keeps bits from `by` places further up, so it
                // is computed that much wider than it is read, where the value
                // has bits there.
                let read = self.needed(results[0]);
                let class_bits = bits(self.program.class(*value));
                let needed = match direction {
                    Direction::Up => read,
                    Direction::Down => read.max(read.saturating_add(*by).min(class_bits)),
                };
                let from = self.operand(*value, T0);
                let dest = self.dest(results[0]);
                if *direction == Direction::Down && read <= 8 && *by >= 8 && class_bits <= 16 {
                    // A byte of a word shifted down by eight or more is its
                    // high byte shifted down by the rest.
                    self.load(from.byte(1));
                    for _ in 8..*by {
                        self.asm.lsr();
                    }
                    self.asm.sta_zp(dest);
                } else {
                    let width = if needed <= 8 {
                        Width::Byte
                    } else {
                        Width::Word
                    };
                    self.shifted(*direction, from, dest, *by, width);
                }
                self.commit(results[0], dest);
            }
            Op::Compare {
                relation,
                left,
                right,
            } => {
                // When the next `if` is the only reader, the flags carry the
                // result and the one-or-zero word is never built.
                let comparison = Comparison {
                    relation: *relation,
                    left: *left,
                    right: *right,
                };
                if self.fused.contains(&results[0].index()) {
                    self.pending = Some(PendingComparison {
                        condition: results[0],
                        comparison,
                    });
                    return;
                }
                let dest = self.dest(results[0]);
                self.comparison(comparison, dest);
                self.commit(results[0], dest);
            }
            Op::Load {
                width,
                address,
                offset,
            } => self.load_at(machine_width(*width), *address, *offset, results[0]),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => self.store_at(machine_width(*width), *address, *offset, *value),
            Op::Convert { value } => {
                self.convert(program.class(results[0]), *value, results[0]);
            }
            Op::Call { function, args, .. } => {
                if let Some(symbol) = program.function(*function).external() {
                    let routine = faun_machine::targets::find_routine(
                        self.machine.table(),
                        program.name(symbol),
                    )
                    .expect("acceptance rejects any other routine");
                    (routine.body)(&mut Site {
                        lowering: self,
                        operands: program.values(*args),
                        results,
                    });
                } else {
                    self.call(*function, program.values(*args), results);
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

    /// An arm whose last branch already jumped for it has already left.
    fn yield_by_jumping(&mut self, value: ValueId, targets: BranchTargets) {
        let BranchTargets { zero, nonzero } = targets;
        if self.jumps.jumped_result.take() == Some(value) {
            return;
        }
        match self.constant(value) {
            Some(0) => self.asm.jmp(zero),
            Some(_) => self.asm.jmp(nonzero),
            None => {
                let operand = self.operand(value, T0);
                self.branch_unless_holds(Relation::Equal, operand, Operand::Imm(0), nonzero);
                self.asm.jmp(zero);
            }
        }
    }

    fn terminator(&mut self, terminator: Terminator) {
        let program = self.program;
        let values = program.values(terminator.values);
        match terminator.exit {
            Exit::Yield => {
                let OpenIf { results, end, into } =
                    self.ifs.last().expect("a yield inside an if").clone();
                if let Some(targets) = into {
                    self.yield_by_jumping(values[0], targets);
                    return;
                }
                self.transfer(values, &results);
                if let Some(end) = end {
                    self.asm.jmp(end);
                }
            }
            Exit::Continue => {
                let frame = self.loops.last().expect("a continue inside a loop");
                let (params, head) = (frame.params.clone(), frame.head);
                self.hold_y();
                self.transfer(values, &params);
                self.asm.jmp(head);
            }
            Exit::Break => self.break_out(values),
            Exit::Return => self.return_values(values),
            Exit::TailCall(function) => self.tail_call(function, values),
        }
    }

    fn break_out(&mut self, values: &[ValueId]) {
        let frame = self.loops.last().expect("a break inside a loop");
        let (results, end, x, index) = (frame.results.clone(), frame.end, frame.x, frame.index);
        // A count `X` holds, or an index `Y` holds, that the loop's results
        // read is stored back first, and held again for the code after. An
        // index nothing after reads is given up unstored, so `Y` is free to
        // move the results.
        let read = |at: u8| values.iter().any(|&value| self.lives_at(value, at));
        let read_x = x.filter(|&at| read(at));
        let read_y = index.is_some_and(|(at, _)| read(at));
        if read_x.is_some() {
            self.asm.give_back_x();
        }
        if read_y {
            self.asm.give_back_y();
        } else if index.is_some() {
            self.asm.drop_y();
        }
        self.transfer(values, &results);
        self.asm.jmp(end);
        if let Some(at) = read_x {
            self.asm.retake_x(at);
        }
        if let Some((at, named)) = index {
            self.asm.retake_y(at, named);
        }
    }

    /// The arguments go to their pairs before the frame they may be read
    /// from is given up, and the function then returns to this one's caller.
    fn tail_call(&mut self, function: FunctionId, args: &[ValueId]) {
        self.pass(args);
        if self.frame > 0 {
            let frame = self.frame;
            self.adjust_frame(frame, FrameAction::Exit);
        }
        self.asm.jmp(self.starts[function.index()]);
    }

    fn return_values(&mut self, values: &[ValueId]) {
        for (index, &value) in values.iter().enumerate() {
            let index = u8::try_from(index).expect("a few results");
            assert!(index < RESULT_COUNT, "at most four results");
            self.read(R0 + 2 * index, value);
        }
        if self.frame > 0 {
            let frame = self.frame;
            self.adjust_frame(frame, FrameAction::Exit);
        }
        self.asm.rts();
    }

    fn constant(&self, value: ValueId) -> Option<u16> {
        match self.source[value.index()] {
            Source::Const(word) => u16::try_from(word).ok(),
            Source::Addr(id) => Some(self.address(id)),
            Source::Home(_) | Source::Slot(_) => None,
        }
    }

    fn jsr_hook(&mut self, at: u16) {
        let back = self.asm.label();
        self.asm.jsr_abs(at, back);
        self.asm.bind(back);
    }
}

/// A call of a system routine, which its body in [`system`] performs with
/// the operations here, each on the call's operands and result.
pub(crate) struct Site<'s, 'a> {
    lowering: &'s mut Lowering<'a>,
    operands: &'s [ValueId],
    results: &'s [ValueId],
}

impl Site<'_, '_> {
    /// The values the program passes the routine.
    pub(crate) const fn operands(&self) -> &[ValueId] {
        self.operands
    }

    /// The address `operand` always is, where lowering knows it.
    pub(crate) fn known_address(&self, operand: ValueId) -> Option<u16> {
        self.lowering.known_address(operand)
    }

    const fn result(&self) -> ValueId {
        self.results[0]
    }

    /// The result is the byte at `at`, read exactly once.
    pub(crate) fn load_absolute(&mut self, at: u16) {
        let result = self.result();
        let lowering = &mut *self.lowering;
        lowering.asm.lda_abs(at);
        lowering.asm.sta_zp(T0);
        lowering.asm.lda_imm(0);
        lowering.asm.sta_zp(T0 + 1);
        lowering.commit(result, T0);
    }

    /// The result is the byte at the address the first operand gives.
    pub(crate) fn load_through(&mut self) {
        let (address, result) = (self.operands[0], self.result());
        self.lowering
            .load_at(Width::Byte, address, Offset::Bytes(0), result);
    }

    /// Writes the low byte of the second operand at `at`.
    pub(crate) fn store_absolute(&mut self, at: u16) {
        let byte = self.lowering.operand(self.operands[1], T0);
        self.lowering.load(byte.byte(0));
        self.lowering.asm.sta_abs(at);
    }

    /// Writes the low byte of the second operand at the address the first
    /// gives. A store through a pointer reads the byte first.
    pub(crate) fn store_through(&mut self) {
        let (address, value) = (self.operands[0], self.operands[1]);
        self.lowering
            .store_at(Width::Byte, address, Offset::Bytes(0), value);
    }

    /// Ends the program with the low byte of the first operand as its status.
    pub(crate) fn exit(&mut self) {
        let status = self.lowering.operand(self.operands[0], T0);
        self.lowering.load(status.byte(0));
        let exit = self.lowering.machine.exit_address();
        self.lowering.asm.jmp_end(exit);
    }

    /// Calls the routine at `at`, which the machine or the cartridge holds.
    pub(crate) fn call(&mut self, at: u16) {
        self.lowering.jsr_hook(at);
    }

    /// The result is the pair at `pair`, which the program set as it started.
    pub(crate) fn pair(&mut self, pair: u8) {
        let result = self.result();
        self.lowering.commit(result, pair);
    }

    /// The result is the byte at the second operand's place in the argument
    /// at the first's.
    pub(crate) fn argument_byte(&mut self) {
        let [argument, place] = [self.operands[0], self.operands[1]];
        let result = self.result();
        self.lowering.argument_byte(argument, place, result);
    }

    /// Moves bytes through sim65's `read` or `write` hook at `hook`.
    pub(crate) fn stream(&mut self, hook: u16) {
        let result = self.result();
        self.lowering.stream(self.operands, hook, result);
    }

    /// The results are the words of the product of two numbers, each its
    /// words, the lowest first.
    pub(crate) fn wide_product(&mut self) {
        let lowering = &mut *self.lowering;
        lowering.pass(self.operands);
        lowering.routine(Routine::WideProduct);
        lowering.take_results(self.results);
    }

    pub(crate) fn open(&mut self) {
        let result = self.result();
        self.lowering.open_at(self.operands, result);
    }

    pub(crate) fn close(&mut self) {
        let result = self.result();
        self.lowering.close_fd(self.operands, result);
    }

    pub(crate) fn heap_start(&mut self) {
        let result = self.result();
        self.lowering.heap_start(result);
    }

    pub(crate) fn heap_bytes(&mut self) {
        let result = self.result();
        self.lowering.heap_bytes(result);
    }
}

/// `address` and every value it is summed or converted from within
/// `steps`.
fn summed_from(steps: &[(&Op, &[ValueId])], address: ValueId) -> Vec<ValueId> {
    let mut parts = Vec::new();
    let mut next = vec![address];
    while let Some(value) = next.pop() {
        if parts.contains(&value) {
            continue;
        }
        parts.push(value);
        let made = steps.iter().find(|(_, results)| results.contains(&value));
        match made.map(|&(op, _)| *op) {
            Some(Op::Binary { left, right, .. }) => next.extend([left, right]),
            Some(Op::Convert { value }) => next.push(value),
            _ => {}
        }
    }
    parts
}

fn machine_width(width: Width) -> Width {
    match width {
        Width::Byte => Width::Byte,
        Width::Bits16 | Width::Word => Width::Word,
        Width::Bits32 | Width::Bits64 => {
            unreachable!("nothing is wider than a word, which validation checks")
        }
    }
}

fn bits(class: Class) -> u16 {
    class.bits(WORD_BITS)
}

fn displacement(offset: Offset) -> u16 {
    let bytes = match offset {
        Offset::Bytes(bytes) => bytes,
        Offset::Words(words) => words * WORD,
    };
    u16::try_from(bytes).expect("an offset at or past its address, within memory")
}
