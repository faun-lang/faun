//! Lowering the IR to 6502 code.
//!
//! Every value that is not a constant or an address lives in a zero-page
//! pair or a two-byte frame slot, reached as `(FP),Y`, or past the 256
//! bytes that reaches through a pointer to the page of the frame it is
//! in, the first of which is `FQ`: a frame holds as many as sixteen pages
//! do.
//! Two-operand forms read their operands into the scratch pairs and work
//! there, which is unhurried and obviously correct.

use super::asm::{Assembler, ByteOperand, Cc, Half, Mnemonic};
use super::machine::Machine;
use super::{
    ARG_COUNT, ARGC, ARGS, CSP, CSTACK_TOP, Code, FP, FQ, HEAP, HOME_COUNT, HOMES, HOOK_ARGS,
    HOOK_CLOSE, HOOK_OPEN, HOOK_READ, HOOK_WRITE, PTR, R0, RESULT_COUNT, T0, T1, nes,
};
use crate::WORD_BITS;
use faun_core::ir::{
    Binary, Class, DataId, Direction, Exit, FunctionId, Offset, Op, Origin, Program, RegionId,
    Relation, Terminator, ValueId, Width,
};

/// A word here is the width of an address.
const WORD: i32 = 2;

/// The pages a frame may take: `FP` reaches the first with `Y`, and a
/// zero-page pointer of its own each one after.
const FRAME_PAGES: usize = 16;

/// The most two-byte slots a frame holds: as many as its pages do.
const MOST_SLOTS: usize = 128 * FRAME_PAGES;

/// What a program whose calls went too deep says, on standard error, and
/// the status it ends with: the one after the heap's, two.
const STACK_OVERFLOW_MESSAGE: &[u8] = b"stack overflow\n";
const STACK_OVERFLOW_STATUS: u8 = 3;
const STDERR: u16 = 2;

/// The most calls under way at once where the hardware stack is checked:
/// a return address for each of 128, and the entry, which the reset routine
/// may run into rather than call.
const DEEPEST: u32 = 129;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameAction {
    Enter,
    Exit,
}

/// Every instruction in `region`, however deep, with what it answers;
/// every value a region in it hands on; and every value a loop in it
/// takes, which the loop writes each time round.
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

/// How a loop reaches an address: through `pair`, with `Y` the byte
/// `index` moved `scale` places up, counting from `least` bytes into what
/// the pair points at.
#[derive(Clone, Copy)]
struct Reached {
    pair: u8,
    index: ValueId,
    scale: u16,
    least: u8,
}

/// The zero-page pair numbered `at` of those values live in.
fn pair_at(at: usize) -> u8 {
    HOMES + 2 * u8::try_from(at).expect("fewer pairs than a byte counts")
}

/// A pair an address is reached through while a loop runs.
#[derive(Clone)]
struct Base {
    /// The loop's body.
    body: RegionId,
    pair: u8,
    /// What is added up into the pair where the loop begins.
    fixed: Vec<Term>,
    /// The number added last.
    least: u8,
}

/// Something a loop does not change that an address is partly made of: a
/// value, whether it is read as two bytes, and how many places up it is
/// moved first.
#[derive(Clone, Copy)]
struct Term {
    value: ValueId,
    wide: bool,
    up: u16,
}

/// The regions an instruction holds: a branch's two, a loop's body.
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

/// The offsets `address` is read or written at, where every instruction
/// reading it loads or stores there and nothing more: each byte's, so a
/// pair's two.
fn byte_reads(program: &Program, ops: &[(&Op, &[ValueId])], address: ValueId) -> Option<Vec<u8>> {
    let mut offsets = Vec::new();
    let mut reached = |width: Width, offset: Offset| {
        let first = displacement(offset);
        offsets.push(first);
        match width {
            Width::Byte => {}
            Width::Bits16 | Width::Word => offsets.push(first.checked_add(1)?),
            Width::Bits32 => return None,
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

/// What a loop's instructions say of a value: the instruction making it,
/// whether it is made in the loop, and how many read it there.
struct Within<'f, 'p> {
    definition: &'f dyn Fn(ValueId) -> Option<&'p (&'p Op, &'p [ValueId])>,
    is_inside: &'f dyn Fn(ValueId) -> bool,
    readers: &'f dyn Fn(ValueId) -> usize,
}

/// An address a loop reaches as a pair and a byte: see `Lowering::reach`.
struct Reach {
    address: ValueId,
    /// The byte the loop changes, and how many places up it is moved.
    index: ValueId,
    scale: u16,
    /// What the loop does not change, added up into the pair.
    fixed: Vec<Term>,
    /// What the address was worked out through, now never worked out.
    through: Vec<ValueId>,
    /// The least offset a byte is read or written at, added into the pair.
    least: u8,
}

/// What a move across a region's edge still has to read: a value where it
/// lives, or the one saved in `T1` to break a ring.
#[derive(Clone, Copy, Debug)]
enum Moved {
    Value(ValueId),
    Saved,
}

#[derive(Clone, Copy, Debug)]
struct Move {
    from: Moved,
    destination: ValueId,
}

/// Note `value` read from the frame slot `slot`.
fn note_read(read: &mut Vec<SlotReads>, slot: u16, value: ValueId) {
    match read.iter_mut().find(|known| known.slot == slot) {
        Some(known) => known.values.push(value),
        None => read.push(SlotReads {
            slot,
            values: vec![value],
        }),
    }
}

/// Where a function keeps what it holds.
#[derive(Clone, Default)]
struct Plan {
    frame: u16,
    homes: Vec<u8>,
}

/// Each value sharing a place beside the one whose place it is, and which
/// values share at all. A value may live with one that lives with another:
/// each lives where the last of them does, which is the one given a place.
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

/// A value living in the place of `with`.
#[derive(Clone, Copy, Debug)]
struct Sharing {
    value: ValueId,
    with: ValueId,
}

/// Each value beside the one whose place it is, and which values share at all.
#[derive(Debug)]
struct Rooted {
    shared: Vec<Sharing>,
    with: rustc_hash::FxHashMap<ValueId, ValueId>,
}

/// Where something is first and last wanted, in emission order.
#[derive(Clone, Copy, Debug)]
struct Span {
    first: usize,
    last: usize,
}

/// The first of `places`, or a new one while fewer than `most` are taken,
/// that holds nothing wanted while `span` is, now holding that too.
fn free(places: &mut Vec<Vec<Span>>, span: Span, most: usize) -> Option<usize> {
    let disjoint = |held: &Span| held.last < span.first || span.last < held.first;
    // Something never touched is wanted nowhere, and shares with nothing.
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

/// Where each value is first and last touched in emission order, and where
/// the calls are. A value whose span holds a call is live across it.
#[derive(Default)]
struct Spans {
    first: Vec<usize>,
    last: Vec<usize>,
    calls: Vec<usize>,
    /// Each loop's body, and where it begins and ends.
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

    /// Whether a call happens while the value still matters. A call's own
    /// argument dies at it and its result is born there, so neither counts.
    fn crosses_call(&self, value: ValueId) -> bool {
        let (first, last) = (self.first[value.index()], self.last[value.index()]);
        first <= last && self.calls.iter().any(|at| first < *at && *at < last)
    }

    /// What a loop reads that was worked out before it stays live for all
    /// of it, since the body runs again and reads it again. What the body
    /// works out itself is worked out again each time round, before
    /// anything in that round reads it, so it is live only from there to
    /// its last reader, as anywhere else.
    fn widen(&mut self, from: usize, to: usize) {
        for value in 0..self.first.len() {
            let (first, last) = (self.first[value], self.last[value]);
            if first <= last && first < from && last >= from {
                self.last[value] = last.max(to);
            }
        }
    }

    /// The loop of `body`, from `from` to `to`, with what it reads widened.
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

    /// Where a value is first and last touched.
    fn span(&self, value: ValueId) -> Span {
        Span {
            first: self.first[value.index()],
            last: self.last[value.index()],
        }
    }

    /// Whether a call happens inside `span`, the start of a loop's.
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
    /// A zero-page pair. Only a value no call outlives gets one, so a
    /// callee taking the same pair can never be noticed.
    Home(u8),
    /// A place in the frame, this many bytes on from `FP`.
    Slot(u16),
}

/// The most instructions a loop's body may hold after its question for
/// the loop to be begun at the question: see `Lowering::asked_once`.
const SHORT_BODY: usize = 10;

/// The branch a loop's body asks whether to go on by: where it is among
/// the body's instructions as they are written, what it asks, the arm that
/// goes on and the arm that leaves, and whether going on is the first.
#[derive(Clone, Copy)]
struct LoopTest {
    at: usize,
    condition: ValueId,
    continue_arm: RegionId,
    exit_arm: RegionId,
    continue_is_then: bool,
}

/// Where a branch answering by jumping goes: for nought, and for anything
/// else.
#[derive(Clone, Copy, Debug)]
struct BranchTargets {
    zero: super::asm::Label,
    nonzero: super::asm::Label,
}

impl BranchTargets {
    /// The same two, the other way up.
    const fn flipped(self) -> Self {
        Self {
            zero: self.nonzero,
            nonzero: self.zero,
        }
    }
}

/// The answer of a branch, as where it jumped.
#[derive(Clone, Copy, Debug)]
struct Jumped {
    value: ValueId,
    targets: BranchTargets,
}

/// Where a branch answers by jumping, and what the branch reading the answer asks.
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
    results: Vec<ValueId>,
    end: super::asm::Label,
}

/// An arm of a branch on what the branch before it answered by jumping.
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

/// When a comparison branches.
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

/// The pointer and index reaching a byte of the frame.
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

/// Whether the reset routine sets the hardware stack pointer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StackPointer {
    Set,
    Unset,
}

/// Where an instruction can read a value without copying it anywhere first.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Operand {
    Imm(u16),
    /// A zero-page place, and whether a second byte of it is worth reading.
    /// What a class of eight bits or fewer can be has a high half of
    /// nought, so nothing keeps one and nothing reads one back.
    Zp {
        at: u8,
        wide: bool,
    },
}

impl Operand {
    /// Its low byte alone, as an operand with nought above it.
    const fn low(self) -> Self {
        match self {
            Self::Imm(value) => Self::Imm(value & 0xFF),
            Self::Zp { at, .. } => Self::Zp { at, wide: false },
        }
    }

    /// A scratch pair, which holds two bytes whatever is put in it.
    const fn pair(at: u8) -> Self {
        Self::Zp { at, wide: true }
    }

    /// The byte at `index`, low first.
    const fn byte(self, index: u8) -> ByteOperand {
        match self {
            Self::Imm(value) => {
                let [low, high] = value.to_le_bytes();
                ByteOperand::Imm(if index == 0 { low } else { high })
            }
            Self::Zp { at, wide } => {
                if index == 0 {
                    ByteOperand::Zero(at)
                } else if wide {
                    ByteOperand::Zero(at + 1)
                } else {
                    ByteOperand::Imm(0)
                }
            }
        }
    }
}

/// Whether a byte is the number nought, known before the program runs.
///
/// Nothing unsigned is under nought, so a branch saying something is under
/// this one never runs and is not written.
const fn is_zero(byte: ByteOperand) -> bool {
    matches!(byte, ByteOperand::Imm(0))
}

/// Whether `value` is read anywhere in `region`, nested regions included.
fn region_reads(program: &Program, region: RegionId, value: ValueId) -> bool {
    program.outgoing(region).contains(&value)
        || program
            .ops(region)
            .iter()
            .any(|op| op_reads(program, op, value))
}

/// Whether a region works `value` out itself, rather than reading one from
/// somewhere it can see.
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

/// How many `continue`s a loop body has. A nested loop's own belongs to it,
/// so the walk stops at one.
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

/// The chain of regions from a loop body down to its `continue`, each with
/// the index of the instruction descended into. The innermost index is past
/// the last instruction, since the `continue` is that region's terminator.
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

/// A region on the way down to a `continue`, and the instruction descended into.
#[derive(Clone, Copy, Debug)]
struct Step {
    region: RegionId,
    descended: usize,
}

/// Whether the loop goes round along `path` only where `value` was found
/// less than a limit `small` accepts: one of the branches the path takes
/// is the one a comparison of the two sends it down when it holds.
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

/// Which functions anything running from the entry may call, the entry
/// among them, by function index.
///
/// Legalization writes the routines a program's numbers and lists might
/// want beside it, and what is worked out afterwards leaves some of them
/// with nothing calling them. Nothing but a call names a function, so one
/// no call reaches from the entry is never run: it is given no places and
/// written nowhere.
fn called(program: &Program) -> Vec<bool> {
    let mut called = vec![false; program.functions().len()];
    let mut pending = vec![program.entry()];
    called[program.entry().index()] = true;
    while let Some(id) = pending.pop() {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        for op in program.every(body) {
            if let Op::Call { function, .. } = *op
                && !called[function.index()]
            {
                called[function.index()] = true;
                pending.push(function);
            }
        }
    }
    called
}

/// Whether `left - right` can borrow: not where the least the first can
/// be is at least the most the second can.
fn may_borrow(program: &Program, left: ValueId, right: ValueId) -> bool {
    program
        .class(left)
        .facts()
        .zip(program.class(right).facts())
        .is_none_or(|(first, second)| second.high.is_none_or(|most| first.low < most))
}

/// Whether the low bytes of a comparison's two numbers settle it alone,
/// and if they do, whether it holds when they are the same.
///
/// Numbers no more than 255 apart differ in their low bytes, so two that
/// are both known to lie in one such stretch are the same number exactly
/// when their low bytes are. And where the first is never more than the
/// second, it is less wherever it is not the same. A count that goes up to
/// 256 and stops is asked whether it is below 256 so, by whether its low
/// byte has come round to nought, and its high byte is read by nobody.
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

/// How many bits of each value anything reads.
///
/// A value may be able to be more than anything ever looks at: a sum
/// narrowed as soon as it is worked out is read at the width it is narrowed
/// to, and whatever it carried above that was worked out for nobody. Asking
/// what is read rather than what can be there is what keeps a machine from
/// carrying the second.
fn reads(program: &Program) -> Vec<u16> {
    let mut needs = vec![0u16; program.values_count()];
    for function in program.functions() {
        if let Some(body) = function.body() {
            Reads {
                program,
                needs: &mut needs,
            }
            .region(body, Edges::default());
        }
    }
    needs
}

/// Where what a region hands on lands: a branch's answers, the parameters
/// of the loop it goes round, and that loop's answers.
#[derive(Clone, Copy, Default)]
struct Edges<'p> {
    yields: &'p [ValueId],
    params: &'p [ValueId],
    breaks: &'p [ValueId],
}

/// How many bits of each value anything reads, worked back from what reads
/// it.
///
/// The low bits of a sum, a difference, a product or a bitwise answer are
/// worked out of the same low bits of what it is made from and nothing
/// above them, so a value read only into such is read no further than
/// their answers are. That holds round a loop: a total carried round and
/// read at the end as a byte is a byte every time round, and its high
/// half, which nothing ever looks at, is never worked out. Everything
/// else, a comparison, a quotient, an address, a call, reads all of what
/// it is given.
///
/// What reads a value comes after it, so a region is walked backwards and
/// once. Only a loop's parameters are read before they are known, by what
/// goes round to them, so a loop's body is walked again for as long as
/// that found one of them read further than it was taken to be.
struct Reads<'p, 'n> {
    program: &'p Program,
    needs: &'n mut [u16],
}

impl<'p> Reads<'p, '_> {
    /// Say `value` is read as far as `needed` bits, or all of it.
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
                Exit::Return => None,
            };
            for (at, &value) in program.values(terminator.values).iter().enumerate() {
                // As far as where it lands is read; a function's answer,
                // which its callers read, all of it.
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

    /// A branch's arms and a loop's body, each read knowing where what it
    /// hands on lands, and then what the branch or the loop itself reads.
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
                // Again for as long as what goes round to a parameter
                // found it read further than it was taken to be.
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
            _ => unreachable!("only a branch or a loop holds regions"),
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
        // The simulator's exit hook reads only its one-byte status.
        if let Some(status) = exit_status(program, op) {
            return self.require(status, 8);
        }
        match *op {
            // A conversion looks at the bits it keeps and no more.
            Op::Convert { value } => {
                self.require(value, read.min(bits(program.class(results[0]))));
            }
            // A saturating difference that cannot borrow is a difference:
            // a byte less one, written as the byte and 256 less one.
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
            // A comparison its low bytes settle reads those.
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

    /// Everything else reads all of what it is given.
    fn require_all(&mut self, op: &Op) {
        for value in self.program.operands(op) {
            self.require(value, u16::MAX);
        }
    }
}

fn exit_status(program: &Program, op: &Op) -> Option<ValueId> {
    let Op::Call { function, args } = *op else {
        return None;
    };
    program
        .function(function)
        .external()
        .is_some_and(|symbol| program.name(symbol) == "exit!")
        .then(|| program.values(args).first().copied())
        .flatten()
}

/// What a round may learn and never unlearn: that the heap has to start
/// further up. It is not taken back, and an address is two bytes however
/// high it is, so a heap further out never makes the code that names it
/// longer. Every program here settles in two, one to lay the image out and
/// one to confirm it. Reaching this many means a round undid what an
/// earlier one settled.
///
/// How far a branch reaches settles inside the assembling, where the steps
/// can be measured without writing any of them out.
const ROUNDS: usize = 32;

/// # Panics
///
/// If the layout does not settle, which is this target disagreeing with
/// itself rather than anything a program did.
pub(crate) fn lower(program: &Program, machine: Machine) -> Result<Code, String> {
    // Before any code is laid out, the heap starts where the image does,
    // or wherever a machine whose image is only read keeps it.
    let start = machine.heap_start(program, usize::from(machine.data_start()));
    let mut heap = u16::try_from(start).map_err(|_| too_large(machine, start))?;
    // Where that is fixed, what a program keeps there has to fit below the
    // frames before there is any question of the frames themselves.
    if heap > machine.frames_top() {
        return Err(format!(
            "{} globals end at ${heap:X}, past the memory the machine has to write in",
            machine.name()
        ));
    }
    // Nothing here knows yet whether the program calls anything, and one
    // that calls nothing needs no stack to call with. The first round asks
    // the assembling, and dropping the two steps that set it can only take
    // a call away, never add one, so the question is asked once.
    let mut stack = StackPointer::Set;
    // Where each function keeps what it holds is a question about the
    // program alone, asked once for every round and for the frames after.
    let planned = plan_program(program, machine)?;
    for _ in 0..ROUNDS {
        let code = assemble(&planned, heap, stack)?;
        if stack == StackPointer::Set && !code.pushes {
            stack = StackPointer::Unset;
            continue;
        }
        // The heap starts past the image, on an even address, where every
        // object's is.
        let end = machine.heap_start(program, usize::from(code.reset) + code.bytes.len());
        let end = u16::try_from(end).map_err(|_| too_large(machine, end))?;
        if end <= heap {
            check_stack_depth(&planned, heap)?;
            return Ok(code);
        }
        heap = end;
    }
    panic!("the layout did not settle in {ROUNDS} rounds")
}

/// Run the actual home/slot allocation, without emitting instructions: a
/// frame holds what `FP` and the pointers past it reach.
/// This does not prove recursion stack depth or image/stack separation.
pub(crate) fn check_frames(program: &Program, machine: Machine) -> Result<(), String> {
    let mut state = Lowering::new(program, machine, Assembler::new(0));
    state.needs = reads(program);
    for (at, function) in program.functions().iter().enumerate() {
        let Some(body) = function.body().filter(|_| state.called[at]) else {
            continue;
        };
        state.plan(body).map_err(|error| {
            format!(
                "{} function `{}`: {error}",
                machine.name(),
                program.name(function.name)
            )
        })?;
    }
    Ok(())
}

/// Where calls cannot go round, refuse a program whose deepest calls would
/// not fit: more return addresses than the hardware stack holds, or more
/// frames than lie between the heap's start, at the end of the image, and
/// the top of the frames. Nothing checks either as it runs, and saying so
/// here costs the program nothing.
fn check_stack_depth(planned: &Lowering, heap: u16) -> Result<(), String> {
    let (program, machine) = (planned.program, planned.machine);
    let target = machine.name();
    // How many bytes each function's frame takes, and nothing for one the
    // simulator answers.
    let frames: Vec<u32> = planned
        .plans
        .iter()
        .map(|plan| plan.as_ref().map_or(0, |plan| u32::from(plan.frame)))
        .collect();
    let Some(depth) = super::calls::depth(program, &frames) else {
        return Ok(());
    };
    let entry = program.entry();
    let name = |id: FunctionId| program.name(program.function(id).name);
    // The reset routine calls the entry where it comes back, and runs into
    // it where it does not.
    let called = if program.comes_back(entry) {
        super::calls::RETURN_ADDRESS
    } else {
        0
    };
    let pushed = depth.pushed.bytes.saturating_add(called);
    if pushed > machine.usable_stack() {
        let deep = pushed / super::calls::RETURN_ADDRESS;
        let most = machine.usable_stack() / super::calls::RETURN_ADDRESS;
        return Err(format!(
            "{target} calls go {deep} deep, from `{}` down to `{}`, and the hardware stack holds {most} return addresses",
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

fn too_large(machine: Machine, end: usize) -> String {
    format!(
        "{} image ends at ${end:X}, past {}",
        machine.name(),
        machine.image_limit()
    )
}

/// A program with a place for everything each function holds and nothing
/// written yet: what every round of laying it out starts from.
fn plan_program(program: &Program, machine: Machine) -> Result<Lowering<'_>, String> {
    // The data sits at the front of the image and the code after it, so the
    // code's own addresses depend on how much data there is.
    let blob = machine.origin(program);
    let origin = u16::try_from(blob).map_err(|_| too_large(machine, blob))?;

    let mut state = Lowering::new(program, machine, Assembler::new(origin));
    state.starts = (0..program.functions().len())
        .map(|_| state.asm.label())
        .collect();
    if machine.has_streams() {
        // The simulator is told where the stack its hooks take arguments on
        // is, and reads it without any instruction here saying so.
        state.asm.read_outside(CSP);
        state.asm.read_outside(CSP + 1);
    }
    state.needs = reads(program);
    state.plans = program
        .functions()
        .iter()
        .enumerate()
        .map(|(at, function)| {
            function
                .body()
                .filter(|_| state.called[at])
                .map(|body| state.plan(body).expect("accepted frame size"))
        })
        .collect();
    Ok(state)
}

/// The program written out with its heap starting at `heap`.
fn assemble(planned: &Lowering, heap: u16, stack: StackPointer) -> Result<Code, String> {
    let mut state = planned.clone();
    let (program, machine) = (state.program, state.machine);
    state.watch_the_stack(heap);
    state.reset(heap, stack);
    state.functions(stack == StackPointer::Set && !program.comes_back(program.entry()));
    state.emit_pool();
    state.emit_overflow_message();

    let pushes = state.asm.pushes();
    let reset = state.asm.origin();
    let bytes = state
        .asm
        .finish_within()
        .map_err(|end| too_large(machine, end))?;
    let end = usize::from(reset) + bytes.len();
    if end > machine.code_end() {
        return Err(too_large(machine, end));
    }
    Ok(Code {
        bytes,
        reset,
        pushes,
    })
}

#[derive(Clone)]
struct Lowering<'a> {
    program: &'a Program,
    /// The machine the code is for, and so where everything outside it is.
    machine: Machine,
    asm: Assembler,
    source: Vec<Source>,
    frame: u16,
    /// The zero-page pairs this function keeps values in.
    homes: Vec<u8>,
    /// Every function's plan, worked out before any code is emitted.
    plans: Vec<Option<Plan>>,
    /// How many bits of each value anything reads.
    needs: Vec<u16>,
    /// Argument blocks the target lays down itself, one per distinct pair of
    /// constant arguments, emitted after the code.
    pool: Vec<ArgumentBlock>,
    /// Intermediates answered directly by their sole consumer, by value index.
    fused: rustc_hash::FxHashSet<usize>,
    /// A byte sum consumed only by a one-place downward shift. The sum's
    /// ninth bit can remain in carry until the shift reads it.
    halved_sums: Vec<Option<(ValueId, ValueId)>>,
    /// A comparison waiting for the `if` that reads its flags.
    pending: Option<PendingComparison>,
    starts: Vec<super::asm::Label>,
    loops: Vec<OpenLoop>,
    /// An absent label means the arm falls into its continuation.
    /// Each branch being written: what it answers into, where an arm
    /// goes once it has, and, for one answering by jumping, where to for
    /// nought and where to for anything else: see [`Self::plan_jumps`].
    ifs: Vec<OpenIf>,
    /// Where the branch about to be written is to answer by jumping, and
    /// what the branch after it asks and where its arms then begin, where
    /// it is that branch that reads the answer.
    planned_jumps: Option<PlannedJumps>,
    /// The answer of the branch last written, as where it jumped.
    threaded: Option<Jumped>,
    /// The value an arm's last branch answered by jumping, which the
    /// arm's own answer is.
    jumped_result: Option<ValueId>,
    /// Path-local upper bounds established by enclosing comparisons.
    bounds: Vec<Bound>,
    /// For each function in a call cycle, how much of the hardware stack it
    /// checks is left on the way in.
    reserves: Vec<Option<u16>>,
    /// Where a program whose calls can go round says its stack overflowed.
    overflow: Option<Overflow>,
    /// Whether a function making a frame checks that it stays clear of the
    /// heap, or of the image where nothing grows a heap.
    measured: bool,
    /// What each conversion that changes nothing a place holds converts,
    /// by value index: see [`Self::carried_over`].
    alias: Vec<Option<ValueId>>,
    /// For an address worked out in a loop as something the loop does not
    /// change and a byte it does, by the address's value index: the pair
    /// holding the first, the byte, and how far into what the pair points
    /// at the byte counts from. See [`Self::reach`].
    reached: Vec<Option<Reached>>,
    /// The values a reached address was worked out through, which nothing
    /// else reads and so nothing works out, by value index.
    unbuilt: Vec<bool>,
    /// For a loop's body, each pair a reached address goes through, what is
    /// added up into it where the loop begins, each read as wide or not,
    /// and the number added last.
    bases: Vec<Base>,
    /// The order each region is emitted in, kept once it is worked out
    /// with every conversion known: see [`Self::order`].
    orders: std::cell::RefCell<rustc_hash::FxHashMap<RegionId, Vec<usize>>>,
    /// Whether the function being planned has its conversions noted, so
    /// that the order of a region is what it will stay.
    settled: bool,
    /// Which values nothing reads, by value index: a place handed one
    /// across an edge is handed nothing.
    unread: Vec<bool>,
    /// Which values one thing reads, by value index, and the region each
    /// value written so far was worked out in: see [`Self::release_last_reads`].
    read_once: Vec<bool>,
    /// Which functions anything running from the entry may call, by
    /// function index: see [`called`].
    called: Vec<bool>,
    /// The number each value is, where it is one known before the program
    /// runs read at a class that holds it, by value index.
    numbers: Vec<Option<u64>>,
    /// The places a comparison waiting for its branch is the last to read.
    dead_at_branch: Vec<u8>,
    defined_in: Vec<Option<RegionId>>,
    /// Which loop parameters are counts read as a byte though their class
    /// says more, by value index: see [`Self::narrow_counts`].
    narrowed_counts: Vec<bool>,
    /// Whether each value was given a slot of the frame, by value index: a
    /// value given no place at all still says the first slot.
    framed: Vec<bool>,
    /// The spans of what each zero-page pair holds, in the function being
    /// planned: what [`Self::assign_places`] leaves for [`Self::lend`].
    home_spans: Vec<Vec<Span>>,
    /// For a loop's body, the frame slots kept in a zero-page pair while
    /// the loop runs, each with the pair and the values read from it
    /// there: see [`Self::lend`].
    kept_slots: Vec<KeptSlot>,
}

/// The routine saying the stack overflowed, and what it hands the
/// simulator's `write`: the block of its arguments, and the message.
#[derive(Clone, Copy)]
struct Overflow {
    routine: super::asm::Label,
    arguments: super::asm::Label,
    message: super::asm::Label,
}

impl<'a> Lowering<'a> {
    fn new(program: &'a Program, machine: Machine, asm: Assembler) -> Self {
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
            halved_sums: vec![None; program.values_count()],
            pending: None,
            starts: Vec::new(),
            loops: Vec::new(),
            ifs: Vec::new(),
            planned_jumps: None,
            threaded: None,
            jumped_result: None,
            bounds: Vec::new(),
            reserves: Vec::new(),
            overflow: None,
            measured: false,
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
        }
    }
}

impl Lowering<'_> {
    /// The hardware stack where one is needed, the two software stacks, the
    /// heap past the end of the image, then the entry; its result is the
    /// program's status.
    fn reset(&mut self, heap: u16, stack: StackPointer) {
        // Where the simulator leaves the stack pointer is not something a
        // program may read, and there is no way to set it but through `X`.
        // One that never calls anything never pushes, and then what it says
        // about a stack nothing uses is nothing.
        if stack == StackPointer::Set {
            self.asm.ldx_imm(0xFF);
            self.asm.txs();
        }
        // A heap grows up toward the frames, which grow down toward it, so
        // where the frames have reached is what the heap is measured
        // against, whether or not anything has a frame yet.
        let grows = self.program.reaches("grow");
        if grows || self.plans.iter().flatten().any(|plan| plan.frame > 0) {
            self.set_pair(FP, self.machine.frames_top());
        }
        // Where frames are measured and nothing grows, the heap stays where
        // it starts, at the end of the image, and is what they are measured
        // against.
        if self.measured {
            self.set_pair(HEAP, heap);
        }
        if self.machine.has_streams() {
            self.fetch_arguments(heap);
        }

        // An entry that leaves through the exit hook itself never comes back
        // here, so there is nothing to write for after it: no result to read
        // out of `R0`, and no second way out. It is written next, so running
        // off the end of this is entering it.
        if !self.program.comes_back(self.program.entry()) {
            return;
        }
        let entry = self.starts[self.program.entry().index()];
        self.asm.jsr(entry);
        self.asm.lda_zp(R0);
        self.asm.jmp_abs(self.machine.exit_address());
    }

    /// The count and the arguments, where the entry reads them.
    fn fetch_arguments(&mut self, heap: u16) {
        // The hook is handed where to write the arguments themselves, in `A`
        // and `X`, and reads where the argument stack is from the pair the
        // image header named. Nothing has asked for memory yet, so it is
        // told the heap. What is wanted back is the count, which it leaves
        // in `A` and `X`.
        if self.program.entry_parameter(0, "argc").is_some() {
            let [low, high] = heap.to_le_bytes();
            // `X` is free until the hook's argument goes in it, and holds
            // what the stack pointer was set from, so the pair is written
            // through it: a neighbour of a number `X` holds is a step away.
            let [stack_low, stack_high] = (CSTACK_TOP - 2).to_le_bytes();
            self.asm.ldx_imm(stack_low);
            self.asm.stx_zp(CSP);
            self.asm.ldx_imm(stack_high);
            self.asm.stx_zp(CSP + 1);
            self.asm.lda_imm(low);
            self.asm.ldx_imm(high);
            self.jsr_hook(HOOK_ARGS);
            self.asm.sta_zp(ARGC);
            // The high half only where something reads more of the count
            // than its low byte.
            if self.counts_wide() {
                self.asm.stx_zp(ARGC + 1);
            }
            if self.measured {
                self.start_heap_past_arguments(heap);
            }
            // The simulator wrote the arguments on its C stack, and where
            // their addresses lie at the place it was handed: that is the
            // entry's second argument.
            if self.program.entry_parameter(1, "argv").is_some() {
                self.set_pair(T0, heap);
                self.asm.ldy_imm(0);
                self.asm.lda_ind_y(T0);
                self.asm.sta_zp(ARGS + 2);
                self.asm.iny();
                self.asm.lda_ind_y(T0);
                self.asm.sta_zp(ARGS + 3);
            }
        }
    }

    /// Start the heap past the table of the arguments' addresses the hook
    /// wrote where it begins: a pair for each argument and one more, whose
    /// count the hook left in `A` and `X`.
    fn start_heap_past_arguments(&mut self, heap: u16) {
        self.asm.sta_zp(T0);
        self.asm.stx_zp(T0 + 1);
        let next = self.asm.label();
        self.asm.inc_zp(T0);
        self.asm.branch(Cc::NotEqual, next);
        self.asm.inc_zp(T0 + 1);
        self.asm.bind(next);
        self.asm.asl_zp(T0);
        self.asm.rol_zp(T0 + 1);
        let [low, high] = heap.to_le_bytes();
        self.asm.clc();
        self.asm.lda_zp(T0);
        self.asm.adc_imm(low);
        self.asm.sta_zp(HEAP);
        self.asm.lda_zp(T0 + 1);
        self.asm.adc_imm(high);
        self.asm.sta_zp(HEAP + 1);
    }

    /// Whether anything reads more of the count than its low byte.
    ///
    /// The simulator answers in two registers and the reset routine keeps
    /// what it answered, which is a byte nobody wants wherever every
    /// program that asks the count narrows it.
    fn counts_wide(&self) -> bool {
        self.program
            .entry_parameter(0, "argc")
            .is_some_and(|value| self.is_wide(value))
    }

    fn set_pair(&mut self, pair: u8, value: u16) {
        self.set_place(pair, value, true);
    }

    /// A known number where a place holds it, in one byte or two.
    fn set_place(&mut self, at: u8, value: u16, wide: bool) {
        let [low, high] = value.to_le_bytes();
        self.asm.copy_byte(ByteOperand::Imm(low), at);
        if wide {
            self.asm.copy_byte(ByteOperand::Imm(high), at + 1);
        }
    }

    /// Every function. The entry goes first, so the reset routine runs into
    /// it rather than jumping to it, where `fallen`; everything else follows
    /// in the order it was declared. The stack overflowing is said just
    /// before the first function after the entry that checks for it, so
    /// that one reaches it with a short branch back; where only the entry
    /// checks, it is said after the rest.
    fn functions(&mut self, fallen: bool) {
        let entry = self.program.entry();
        let rest = (0..self.program.functions().len())
            .map(FunctionId::at)
            .filter(|id| id.index() != entry.index());
        let mut said = self.overflow.is_none();
        for id in std::iter::once(entry).chain(rest) {
            if !said && id != entry && self.reserves[id.index()].is_some() {
                self.say_stack_overflow();
                said = true;
            }
            self.function(id, fallen && id.index() == entry.index());
        }
        if !said {
            self.say_stack_overflow();
        }
    }

    /// Which functions check the hardware stack, somewhere to say it ran
    /// out where any does, and whether frames are measured as they are
    /// made.
    fn watch_the_stack(&mut self, heap: u16) {
        self.reserves = super::calls::reserves(self.program);
        if self.reserves.iter().any(Option::is_some) {
            self.overflow = Some(Overflow {
                routine: self.asm.label(),
                arguments: self.asm.label(),
                message: self.asm.label(),
            });
        }
        self.measured = self.frames_measured(heap);
    }

    /// `fallen` says the reset routine ran into this one rather than
    /// calling it, which is the one way a body is reached from a place that
    /// knows what it left in the accumulator.
    fn function(&mut self, id: FunctionId, fallen: bool) {
        let function = self.program.function(id);
        // What nothing calls is never run, and is not written.
        let Some(body) = function.body().filter(|_| self.called[id.index()]) else {
            return;
        };
        let start = self.starts[id.index()];
        // A call may come from anywhere, knowing anything, including after
        // this is written; only running into it from the reset routine,
        // which is then the one way in, keeps what that left.
        if fallen {
            self.asm.bind(start);
        } else {
            self.asm.bind_reentered(start);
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
            if self.measured {
                self.clear_of_heap();
            }
        }

        // Arguments arrive in fixed pairs, so a callee takes its own copies
        // before anything it calls can overwrite them.
        let params = self.program.values(self.program.region(body).params);
        for (index, &param) in params.to_vec().iter().enumerate() {
            let pair =
                if id == self.program.entry() && self.program.parameter_name(id, index) == "argc" {
                    ARGC
                } else {
                    ARGS + 2 * u8::try_from(index).expect("a few arguments")
                };
            self.commit(param, pair);
        }
        self.region(body);
    }

    /// `FP` down by the frame, or back up again.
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

    /// Where the frame just made reaches down into the heap, say the stack
    /// overflowed, in a program whose calls can go round; in one whose calls
    /// cannot, how deep the frames go is fixed and the heap took the room,
    /// so leave with status two, as a heap with no more room does.
    fn clear_of_heap(&mut self) {
        self.asm.sec();
        self.asm.lda_zp(FP);
        self.asm.sbc_zp(HEAP);
        self.asm.lda_zp(FP + 1);
        self.asm.sbc_zp(HEAP + 1);
        if let Some(overflow) = self.overflow {
            self.asm.branch(Cc::NoCarry, overflow.routine);
            return;
        }
        let clear = self.asm.label();
        self.asm.branch(Cc::Carry, clear);
        self.asm.lda_imm(2);
        self.asm.jmp_abs(self.machine.exit_address());
        self.asm.bind(clear);
    }

    /// Whether frames have to be measured against the heap as they are made.
    /// They do where a heap grows toward them. Where none does, the image is
    /// all that lies below them, and in a program whose calls can go round,
    /// the hardware stack's check bounds how many frames there are at once:
    /// they are measured only where that many of the largest could reach
    /// the image.
    fn frames_measured(&self, heap: u16) -> bool {
        if self.program.reaches("grow") {
            return true;
        }
        if self.overflow.is_none() {
            return false;
        }
        let largest = self
            .plans
            .iter()
            .flatten()
            .map(|plan| plan.frame)
            .max()
            .unwrap_or(0);
        let deepest = DEEPEST * u32::from(largest);
        let reached = u32::from(heap) + deepest;
        reached > u32::from(self.machine.frames_top())
    }

    /// Say the stack overflowed where fewer than `reserve` bytes of the
    /// hardware stack are left: what this body may push before anything it
    /// calls checks again. `S` is the next byte a push writes, so `S + 1`
    /// are left. Six cycles where the branch reaches, and five bytes.
    fn check_stack(&mut self, reserve: u16) {
        let overflow = self
            .overflow
            .expect("a function that checks has somewhere to say so");
        // What the machine keeps of the stack for itself is not the
        // program's to push into.
        let kept = super::calls::STACK - self.machine.usable_stack();
        let least = u32::from(reserve).saturating_sub(1) + kept;
        let least = u8::try_from(least).unwrap_or(u8::MAX);
        self.asm.tsx();
        self.asm.cpx_imm(least);
        self.asm.branch(Cc::NoCarry, overflow.routine);
    }

    /// Write `stack overflow` on standard error and leave with status 3.
    /// Reached by a branch from wherever the stack ran out, and nothing
    /// runs into it. The simulator's `write` reads where the message is
    /// and the descriptor through `CSP`, and its length in `A` and `X`. Its
    /// `jsr` may push past the stack's end, which only overwrites return
    /// addresses nothing goes back to.
    fn say_stack_overflow(&mut self) {
        let overflow = self.overflow.expect("a routine to write");
        self.asm.bind_reentered(overflow.routine);
        // A machine with nowhere to say it leaves with the status alone.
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

    /// What `write` is handed to say the stack overflowed, after the code.
    fn emit_overflow_message(&mut self) {
        let Some(overflow) = self.overflow else {
            return;
        };
        self.asm.bind(overflow.arguments);
        // A machine with nowhere to say it has nothing to hand a `write`.
        if !self.machine.has_streams() {
            self.asm.bind(overflow.message);
            return;
        }
        self.asm.address_word(overflow.message);
        self.asm.word(STDERR);
        self.asm.bind(overflow.message);
        self.asm.bytes(STACK_OVERFLOW_MESSAGE);
    }

    /// Point a pair at each page of the frame past the first, where a frame
    /// that large has slots `FP` cannot reach with `Y`: `FQ` at the second,
    /// and the pair after it at the third.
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

    /// The pair pointing at page `page` of the frame, the first being
    /// `FP`'s own.
    const fn page(page: u8) -> u8 {
        if page == 0 { FP } else { FQ + 2 * (page - 1) }
    }

    /// The pointer and index reaching the frame's byte `offset`.
    const fn slot(offset: u16) -> SlotAddress {
        let [low, high] = offset.to_le_bytes();
        SlotAddress {
            base: Self::page(high),
            index: low,
        }
    }

    /// Note which of a function's values nothing reads, and which one
    /// thing does.
    fn count_readers(&mut self, values: &[ValueId], uses: &[u32]) {
        for &value in values {
            self.unread[value.index()] = uses[value.index()] == 0;
            self.read_once[value.index()] = uses[value.index()] == 1;
        }
    }

    /// Give every value the function holds a place. The most used get a
    /// zero-page pair, where an instruction can reach them in three cycles
    /// rather than the twenty a frame slot costs; the rest get slots. Use
    /// is counted per loop depth, so an inner loop outbids straight line
    /// code for the pairs.
    fn plan(&mut self, body: RegionId) -> Result<Plan, String> {
        let mut weight = vec![0u64; self.program.values_count()];
        let mut uses = vec![0u32; self.program.values_count()];
        let mut values = Vec::new();
        self.survey(body, 0, &mut weight, &mut uses, &mut values);
        // The count was read at reset and left at a pair nothing writes
        // again, so the entry's `argc` is already where it lives.
        if let Some(argc) = self.program.entry_parameter(0, "argc") {
            values.retain(|&value| value != argc);
            self.source[argc.index()] = Source::Home(ARGC);
        }

        // Value numbers are unique across the program, so what one function
        // marks cannot be mistaken for another's.
        self.mark(body, &uses);
        self.count_readers(&values, &uses);
        self.settled = false;
        self.narrow_counts(body, &mut Vec::new(), &uses);
        self.alias_region(body);
        self.settled = true;
        let shared = self.share(body);

        // A fused comparison answers in the flags and a shared value lives
        // in the parameter's place, so neither needs one of its own. The
        // weight a shared value carried belongs to the parameter it joins.
        let Rooted { shared, with } = rooted(&shared);
        for &Sharing { value, with: param } in &shared {
            weight[param.index()] += weight[value.index()];
        }
        values.retain(|value| !self.fused.contains(&value.index()) && !with.contains_key(value));
        values.sort_by_key(|value| (core::cmp::Reverse(weight[value.index()]), value.index()));

        // A shared value lives where its partner does, so the place has to
        // outlast both: one a call outlives makes the pair one too.
        let mut spans = self.spans(body);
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
        }
        self.lend(&spans, &mut plan);
        Ok(plan)
    }

    /// Keep what a loop reads out of the frame in a zero-page pair while it
    /// runs, wherever a pair is free that long.
    ///
    /// A value a call outlives lives in the frame, where reading it costs
    /// some twenty cycles to a pair's three, and a loop that calls nothing
    /// may read it every time round: a list's start, a limit, a step. Such
    /// a value is worked out before the loop and never written in it, so a
    /// copy made on the way in is good until the way out, and nothing is
    /// written back. A pair is free where nothing it holds is wanted while
    /// the loop runs; a loop inside one that already keeps a slot reads the
    /// same pair.
    fn lend(&mut self, spans: &Spans, plan: &mut Plan) {
        let mut loops = spans.loops.clone();
        // Outer loops first, so an inner one finds what is already kept.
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
            // Those read most first: the pairs may run out.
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

    /// Mark unbuilt each of `through`, what the addresses the loop of
    /// `body` reaches were worked out through, that nothing reads but a
    /// load or a store reaching its address so, or what is itself left
    /// unbuilt. Two addresses may share a part, an element's place moved
    /// up before each field's offset is added, and the part is worked out
    /// for neither; one read by anything else still is.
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

    /// Give each address a loop that calls nothing reaches as a pair and a
    /// byte a pair of its own for as long as the loop runs, before anything
    /// else is given one: the pairs taken, with the span each is held for.
    ///
    /// A pair an address is reached through saves two sums a turn, which
    /// is more than any value it might have held saves by living in one,
    /// and it is wanted for the whole of the loop, where a value worked
    /// out and read inside it is wanted for a few instructions. Half the
    /// pairs at most go this way.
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

    /// The addresses the loop `body` works out, each time round, as
    /// something it does not change and a byte it does, and reads or
    /// writes single bytes at and nothing else.
    ///
    /// A list's element is at where the list is, and where it starts, and
    /// which element it is: two sixteen-bit sums every time round, forty
    /// cycles, to say what `(pair),y` says in none where the pair holds
    /// the first two and `Y` the third. So the sums of what the loop does
    /// not change are made once, into a pair of their own, where the loop
    /// begins, and the sums in the loop are never made.
    #[expect(
        clippy::too_many_lines,
        reason = "one walk of a loop's instructions, with what it asks of them"
    )]
    fn reach(&self, body: RegionId) -> Vec<Reach> {
        let program = self.program;
        let (mut ops, mut outgoing) = (Vec::new(), Vec::new());
        let mut loop_params = program.values(program.region(body).params).to_vec();
        collect_loop_contents(program, body, &mut ops, &mut outgoing, &mut loop_params);
        // Most loops reach nothing: ask before anything is counted.
        if !ops
            .iter()
            .any(|(op, _)| matches!(op, Op::Load { .. } | Op::Store { .. }))
        {
            return Vec::new();
        }
        // Which instruction makes each value, and how many read it, found
        // once: each is asked of every value an address is made of.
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
            // Every reader a byte's load or store at the address.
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
            // `Y` counts on from the byte for each offset past the least,
            // and must not wrap.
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

    /// Take `value`, moved `up` places, apart into what the loop does not
    /// change and the one byte it does, noting each in `reach`: whether it
    /// is a sum of such, through sums, moves up and conversions that change
    /// nothing a place holds, each read by nothing else.
    ///
    /// What the loop does not change is a number known before the program
    /// runs, or a value from before the loop, seen through conversions in
    /// it that change nothing a place holds.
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
                wide: true,
                up,
            });
            return true;
        }
        // A value from before the loop, through conversions in it.
        let mut from = value;
        let mut seen = Vec::new();
        while (loop_.is_inside)(from) {
            // Read by the sum alone, a conversion goes unbuilt with it.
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
                wide: self.is_wide(value),
                up,
            });
            return true;
        }
        // The one byte the loop changes.
        if !self.is_wide(value)
            && bits(self.program.class(value)) > 0
            && reach.index == reach.address
        {
            reach.index = value;
            reach.scale = up;
            return true;
        }
        // Something worked out here from such. Whether it is then worked
        // out at all is asked once every address is known: it is not,
        // where nothing reads it but what is not worked out either.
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

    /// The frame slot a value was given, where it was given one.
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

    /// The frame slots `region` reads, however deep, with each value read
    /// from one as often as it is read, and the slots anything in it is
    /// written to.
    fn frame_reads(&self, region: RegionId, read: &mut Vec<SlotReads>, written: &mut Vec<u16>) {
        let program = self.program;
        let mut reading = |value: ValueId| {
            if let Some(slot) = self.framed_at(value) {
                note_read(read, slot, value);
            }
        };
        // A conversion living where what it converts lives writes nothing,
        // and is read from wherever that is kept.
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

    /// The most used values get a zero-page pair and the rest frame slots,
    /// with room after them to save the pairs, for a function that has
    /// someone to give them back to.
    fn assign_places(
        &mut self,
        values: &[ValueId],
        spans: &Spans,
        reserved: Vec<Vec<Span>>,
    ) -> Result<Plan, String> {
        let mut plan = Plan::default();
        // Each pair and slot, with the spans of what it holds: a value no
        // longer wanted leaves its place to one wanted only after. Some
        // pairs are already held for a loop, and free outside it.
        let mut homes = reserved;
        plan.homes = (0..homes.len()).map(pair_at).collect();
        let mut slots: Vec<Vec<Span>> = Vec::new();
        for &value in values {
            let span = spans.span(value);
            // A callee takes the pairs from the same place, so a value a
            // call outlives cannot hold one; the frame is out of a callee's
            // reach, and that is where such a value goes.
            // The most used take a pair each, as they come; after them,
            // one whose pair is no longer wanted may take it again.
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
        }
        self.home_spans = homes;
        if slots.len() > MOST_SLOTS {
            return Err(format!(
                "frame exceeds {} bytes: {} values are held at once past the zero page, and {MOST_SLOTS} fit",
                2 * MOST_SLOTS,
                slots.len()
            ));
        }
        Ok(plan)
    }

    /// What each value is, and how much the function leans on it.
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

    /// The nested regions after the run they sit in, so each stays one scan
    /// rather than a walk interleaved with recursion. A loop's body counts
    /// for more, since everything in it happens more than once.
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

    /// Spans over the whole function, in the order it is emitted.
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
            program
                .operands(op)
                .for_each(|value| spans.touch(value, *at));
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

    /// Read as a byte every loop parameter in `region`, however deep, that
    /// is never more than one can hold, whatever its class says.
    ///
    /// A loop that asks whether to go round where it goes round counts to
    /// its limit and stops: the count reaches 256 only on the way out, and
    /// its class, which is every number it is worked out as, says nine
    /// bits for a count that is never more than 255 where anything reads
    /// it. A parameter starts as what the loop is handed and is after that
    /// only what a `continue` carries, so one that starts within a byte and
    /// is carried only under a test that it is below 256 is always within
    /// one. Its place still holds two: its next value may be worked out
    /// there, and that is the one that reaches 256.
    fn narrow_counts(&mut self, region: RegionId, small: &mut Vec<ValueId>, uses: &[u32]) {
        let program = self.program;
        // Each value this region found below 256, by the test saying so.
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
                    // What a test found below 256 is within a byte for as
                    // long as the branch it sends that way.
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
                // The count's next value was wanted as far as the count
                // was before this found it a byte. Read by the test and by
                // going round and nothing else, and the test settled by
                // its low byte, it is a byte as well.
                let settled = |limit| low_settles(program, Relation::Less, next, limit).is_some();
                if uses[next.index()] == 2 && tested_below(program, &path, next, settled) {
                    self.needs[next.index()] = self.needs[next.index()].min(8);
                }
            }
        }
    }

    /// Note that `result` is the number `value` is, where that is one
    /// known before the program runs and `result` reads it at a class that
    /// holds it: a count handed to its loop at the class it goes round at
    /// starts at the number it was, whatever the class says it may reach.
    fn number_read(&mut self, value: ValueId, result: ValueId) {
        let facts = self.program.class(result).facts();
        if let (Source::Const(known), Some(facts)) = (self.source[value.index()], facts)
            && facts.low <= known
            && facts.high.is_none_or(|high| known <= high)
        {
            self.numbers[result.index()] = Some(known);
        }
    }

    /// Whether a value is never more than `most`, by its class or by being
    /// a number known before the program runs.
    fn is_within(&self, value: ValueId, most: u64) -> bool {
        self.at_most(value).is_some_and(|high| high <= most)
    }

    /// The most a value can be, where its class or its being a number
    /// known before the program runs says.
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

    /// The value a conversion reads, where the conversion changes nothing a
    /// place holds: it takes nothing off that is there and wants nothing
    /// that is not, so its answer may live where what it converts lives.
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
            // Nothing taken off: only a place of one byte read as two has
            // a byte still to be made nought.
            !self.is_wide(result) || self.is_wide(value)
        } else {
            // Taken off at a byte's edge, which is not reading the bytes
            // above it.
            kept.is_multiple_of(8)
        };
        whole.then_some(value)
    }

    /// The number a sum is the low byte of, where the other is a number
    /// of whole bytes known before the program runs and the sum is read
    /// as one byte: 256 added before one is taken off, which is how a
    /// byte less one that wraps is written, leaves the byte as it was.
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

    /// What a value is a conversion of, through every conversion that
    /// changes nothing a place holds: the value whose place it may share.
    fn origin(&self, value: ValueId) -> ValueId {
        let mut value = value;
        while let Some(from) = self.alias[value.index()] {
            value = from;
        }
        value
    }

    /// Note every conversion in `region`, however deep, that changes
    /// nothing a place holds.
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

    /// The value a branch answers with at `slot` whichever arm is taken,
    /// where there is one: worked out before the branch, and held as wide
    /// as the answer is.
    ///
    /// A record with one field changed down one arm and none down the
    /// other answers with every other field as it was, and those answers
    /// are the fields: nothing is moved for them, and they want no places
    /// of their own. Each arm's answer may be the value under other names,
    /// a conversion of it or what a branch inside the arm answered, so it
    /// is the nearest value both are that is looked for. An arm that
    /// leaves another way answers with nothing, and says nothing against
    /// it.
    fn common_result(&self, slot: usize, result: ValueId, arms: [RegionId; 2]) -> Option<ValueId> {
        let program = self.program;
        let kept = bits(program.class(result));
        // Whether `value` is `named`, under whatever names.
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

    /// Whether `op`, or anything inside it, reads `param` or a conversion
    /// of it that may be living in its place.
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

    /// The instructions a `continue` carries the results of, which are read
    /// nowhere else in the region and so can be computed last: each a sum
    /// or the like, with whatever conversions stand between it and the
    /// `continue`, changing nothing a place holds, each read by the next
    /// alone.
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
        // The one instruction of the region reading `value`, where one does
        // and nothing inside another does.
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
                // Each conversion on the way to the `continue` goes with it.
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

    /// The order a region's instructions are emitted in. Among the deferred
    /// definitions, one that would overwrite a loop parameter goes after
    /// every other that still has to read it, which is what lets the
    /// parameter and its next value share a place.
    fn order(&self, region: RegionId, params: &[ValueId]) -> Vec<usize> {
        // Asked for by everything that walks a region as it is emitted,
        // and the same each time once conversions are known.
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

        // Which parameter the instructions of `unit` would overwrite.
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

    /// The arithmetic working `value` out in `region`, and the conversions
    /// that change nothing a place holds between it and `value`, each read
    /// by the next alone: where each is among the region's instructions,
    /// the arithmetic first.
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

    /// Where the arithmetic working `value` out in `region` may be moved to
    /// so that it comes after whatever still reads `param`, whose place it
    /// is to take: the instruction it then goes before, its first reader,
    /// and the unit moved. Nothing where it is already late enough, or
    /// where nothing between still reads the parameter.
    ///
    /// It is moved up to the test that reads it too, whatever is between,
    /// where it reads none of the loop's other parameters: stepping a byte
    /// where it lives leaves the flags saying whether it came to nought,
    /// and what is worked out between would lose them.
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
        // A comparison answering in the flags for the branch after it
        // stays beside that branch.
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

    /// Each unit [`Self::sunk`] moves in `region`, the instruction it goes
    /// before, and the parameter its value becomes, in the order they are
    /// to be worked out where several go before one instruction.
    fn sinking(&self, region: RegionId, params: &[ValueId]) -> Vec<Sunk> {
        let program = self.program;
        // Only a loop's own body: what is inside a branch of it is on the
        // way to the `continue` or it is not, and is deferred there.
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

    /// One that overwrites a parameter goes after any other moved to the
    /// same place that still reads it.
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

    /// Put the unit working out `tested`'s next value last of those moved
    /// before the test that reads it, where no other there is to overwrite
    /// what it reads: a byte stepped where it lives leaves the flags
    /// saying whether it came to nought, which is then the test.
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

    /// `order`, with a parameter's next value worked out as late as it may
    /// be where the loop goes round from inside a branch of this region.
    ///
    /// The next value is then read by the test that decides whether to go
    /// round, so nothing defers it, and worked out where it was written it
    /// comes before whatever still reads the parameter, which keeps it out
    /// of the parameter's place. Just before its first reader it comes
    /// after them. Arithmetic reads only values, so it may be worked out
    /// anywhere before what reads it; a comparison answering in the flags
    /// for the branch after it stays beside that branch.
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

    /// Loop parameters whose `continue` value can simply overwrite them, so
    /// the back edge copies nothing. A pair is safe when the loop has one
    /// `continue`, the value is computed by arithmetic -- which reads both
    /// low bytes before writing the low result, and so tolerates sharing a
    /// place with its own operands -- and nothing reads the parameter
    /// between that computation and the `continue`.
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
                        // An answer that is one value whichever arm is
                        // taken lives where that value does.
                        for &result in results {
                            if let Some(value) = self.alias[result.index()] {
                                self.share_convert(value, result, &mut out);
                            }
                        }
                        self.share_if(results, [then_region, else_region], &mut out);
                    }
                    Op::Loop { body, .. } => {
                        loops.push(body);
                        self.share_loop(body, &mut out);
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

    /// An arm's answer worked out where the branch's answer lives, so that
    /// leaving the arm moves nothing.
    ///
    /// The two are never both wanted: what a branch answers is not read
    /// until the branch is over, and what an arm works out is not read once
    /// it has left. Both arms may do it, being alternatives rather than a
    /// sequence.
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
                // Only what the arm works out itself, and only where
                // leaving is all the arm does with it. Anything else has a
                // reader this knows nothing about.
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

    /// A conversion that changes nothing a place holds lives where what it
    /// converts lives.
    ///
    /// Reading a value at a width it already fits is not something a machine
    /// does; it is something a program says. Where the two are in one place
    /// nothing is said at all. A value is written once, where it is worked
    /// out, so its place holds it for as long as the conversion is wanted:
    /// only a loop's parameter is written again, and its next value takes
    /// its place early only once nothing reads a conversion of it either.
    fn share_convert(&self, value: ValueId, result: ValueId, out: &mut Vec<Sharing>) {
        if self.alias[result.index()] != Some(value)
            || out.iter().any(|sharing| sharing.value == result)
        {
            return;
        }
        // A number known before the program runs has no place to share.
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
        // The order each region on the path is emitted in, worked out the
        // first time a parameter asks: it is the same for every one of
        // them, and a loop may carry many.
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
            // A parameter carried on into another's place is still wanted
            // where the loop goes round, as it was.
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

    /// Whether computing `value` may write straight into `param`'s place,
    /// and if so every value that then lives there: it is arithmetic, with
    /// whatever conversions that change nothing a place holds stand
    /// between it and the `continue`; it runs on the way to the `continue`;
    /// and nothing between it and the `continue` still reads the parameter
    /// or a conversion living in its place. `orders` keeps the order each
    /// region asked of is emitted in.
    fn overwrites_safely(
        &self,
        path: &[Step],
        params: &[ValueId],
        value: ValueId,
        param: ValueId,
        orders: &mut Vec<RegionOrder>,
    ) -> Option<Vec<ValueId>> {
        let program = self.program;
        // Where the value is computed, and how far down the path.
        let level = path.iter().position(|step| {
            program
                .walk(step.region)
                .any(|(_, results)| results == [value])
        })?;
        let Step { region, descended } = path[level];
        let ops = program.ops(region);
        // Back through the conversions to the arithmetic.
        let unit = self.find_computation(region, value)?;
        let index = unit[0];
        // Computed past the instruction the path descends into, so it never
        // runs on the way to this `continue`.
        if level + 1 < path.len() && index > descended {
            return None;
        }

        // Nothing between the computation and the `continue` may read the
        // parameter: the rest of this region in the order it is emitted, and
        // every deeper level in full.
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

    /// Mark adjacent producer/consumer pairs that can share machine state
    /// instead of materializing their intermediate.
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
            // cannot disturb accumulator or flags.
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
                    self.halved_sums[result.index()] = Some((*left, *right));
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

    /// Read `value` into a zero-page pair, both bytes of it.
    ///
    /// A scratch pair is read at whatever width the instruction reading it
    /// works at, which is not something the value being read knows, so a
    /// value narrower than a pair is widened on the way in. Nothing else
    /// widens one: a place that holds a narrow value keeps one byte.
    fn read(&mut self, pair: u8, value: ValueId) {
        // A value of no bits is nought, and nothing keeps a place for it:
        // what its place holds by the time it is read is anything.
        if bits(self.program.class(value)) == 0 {
            self.set_pair(pair, 0);
            return;
        }
        match self.source[value.index()] {
            Source::Const(word) => {
                let word = u16::try_from(word).expect("a word this target can hold");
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

    /// Whether a value wants both bytes of a place.
    ///
    /// What a class of eight bits or fewer can be fits one, and the tier
    /// above worked out what every value can be, so this is a question
    /// already answered rather than one a target decides.
    fn is_wide(&self, value: ValueId) -> bool {
        self.needed(value) > 8
    }

    /// How many bits of a value are actually there.
    ///
    /// A place holds whole bytes, so a value nothing reads above its eighth
    /// bit still has eight of them, and whatever the value was above those
    /// eight is in the one byte kept. Asking what is read rather than what
    /// is there is how a mask gets left out that was doing something.
    fn stored(&self, value: ValueId) -> u16 {
        let class_bits = bits(self.program.class(value));
        if self.is_wide(value) {
            class_bits
        } else {
            class_bits.min(8)
        }
    }

    /// How many bits of a value anything reads, which is never more than it
    /// can be and is sometimes fewer.
    fn needed(&self, value: ValueId) -> u16 {
        let class_bits = bits(self.program.class(value));
        self.needs
            .get(value.index())
            .copied()
            .map_or(class_bits, |needs| needs.min(class_bits))
    }

    /// The greatest this value can be along the path being emitted.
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

    /// Whether taking this many low bits loses nothing on the current path.
    fn fits_on_path(&self, value: ValueId, bits: u16) -> bool {
        self.upper_bound(value).is_some_and(|high| {
            bits >= 64 || (bits == 0 && high == 0) || (bits > 0 && high < (1u64 << bits))
        })
    }

    /// Emit a region under one bound established by the branch entering it.
    fn region_below(&mut self, region: RegionId, bound: Option<Bound>) {
        let depth = self.bounds.len();
        self.bounds.extend(bound);
        self.region(region);
        self.bounds.truncate(depth);
    }

    /// `value` where an instruction can read it, copied into `scratch` only
    /// when it lives in the frame.
    fn operand(&mut self, value: ValueId, scratch: u8) -> Operand {
        if bits(self.program.class(value)) == 0 {
            return Operand::Imm(0);
        }
        match self.source[value.index()] {
            Source::Const(word) => {
                Operand::Imm(u16::try_from(word).expect("a word this target can hold"))
            }
            Source::Addr(id) => Operand::Imm(self.address(id)),
            // A count read as a byte has nought above it in its pair, made
            // so where its loop begins, so both bytes there are its own.
            Source::Home(home) => Operand::Zp {
                at: home,
                wide: self.is_wide(value) || self.narrowed_counts[value.index()],
            },
            Source::Slot(_) => {
                self.read(scratch, value);
                Operand::pair(scratch)
            }
        }
    }

    /// Where a result is computed: its own pair, or the scratch it will be
    /// written out of.
    fn dest(&self, value: ValueId) -> u8 {
        match self.source[value.index()] {
            Source::Home(home) => home,
            _ => T0,
        }
    }

    /// Where a datum sits. The two regions differ only in where they
    /// begin: one after the other where the image is loaded into memory a
    /// program writes, and the globals in memory of their own where the
    /// image is only read.
    fn address(&self, data: DataId) -> u16 {
        let span = self.program.datum(data);
        let base = match span.origin {
            Origin::Data => usize::from(self.machine.data_start()),
            Origin::Globals => self.machine.globals_start(self.program),
        };
        let start = usize::try_from(span.start).expect("in range");
        u16::try_from(base + start).expect("in range")
    }

    /// A pair holding `value`'s result reaches wherever the value lives.
    ///
    /// Only as much of it as the value can be: a place holding a value of
    /// eight bits or fewer keeps one byte, and whatever the pair had above
    /// it was nought and is not worth writing down.
    fn commit(&mut self, value: ValueId, pair: u8) {
        self.put(value, Operand::pair(pair));
    }

    /// Write `from` wherever `value` lives, a byte at a time, so that a
    /// literal or a one-byte place needs no pair to pass through.
    fn put(&mut self, value: ValueId, from: Operand) {
        let wide = self.is_wide(value);
        match self.source[value.index()] {
            Source::Home(home) => {
                let there = matches!(from, Operand::Zp { at, .. } if at == home);
                if !there {
                    self.asm.copy_byte(from.byte(0), home);
                }
                // A one-byte value already in a two-byte place wrote only
                // the low byte of it: the high one is whatever the place
                // held before, until nought is written there.
                if wide && !(there && matches!(from, Operand::Zp { wide: true, .. })) {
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

    /// Move bytes through sim65's `write(fd, buffer, count)` or
    /// `read(fd, buffer, count)` hook: the first two through `CSP`, the count
    /// in A and X, and what it answers left in A and X.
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

    /// Move bytes to or from what a descriptor names, and answer how many
    /// moved, or the hook's `-1`, which is a word that far short of the
    /// top: an error, the only one it says.
    fn stream(&mut self, args: &[ValueId], hook: u16, result: ValueId) {
        let fd = self.operand(args[0], PTR);
        self.move_bytes(fd, args[1], args[2], hook);
        self.store_hook_result(result);
    }

    /// Open a name, ended by a nought byte, as cc65's `open` does: the
    /// name, the flags and who may read and write what it makes, on the C
    /// stack, and how many bytes of them in Y, since the last is optional.
    /// The descriptor, or `-1`.
    fn open_at(&mut self, args: &[ValueId], result: ValueId) {
        let name = self.operand(args[0], T1);
        let flags = self.operand(args[2], T0);
        let mode = self.operand(args[3], PTR);
        self.build_arguments(&[mode, flags, name]);
        self.asm.ldy_imm(6);
        self.jsr_hook(HOOK_OPEN);
        self.store_hook_result(result);
    }

    /// Give up a descriptor, handed in A and X: nought, or `-1`.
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

    /// What a hook left in A and X, as `result`.
    fn store_hook_result(&mut self, result: ValueId) {
        self.asm.sta_zp(T0);
        self.asm.stx_zp(T0 + 1);
        self.commit(result, T0);
    }

    /// Read one byte through sim65's `read(0, buffer, 1)` hook. Its result
    /// count is at most one, so a low-byte comparison distinguishes success,
    /// EOF, and the hook's `-1` error result.
    fn read_byte(&mut self, result: ValueId) {
        let block = self.intern([u16::from(T0), 0]);
        self.asm.lda_imm_half(block, Half::Low);
        self.asm.sta_zp(CSP);
        self.asm.lda_imm_half(block, Half::High);
        self.asm.sta_zp(CSP + 1);
        self.asm.lda_imm(1);
        self.asm.ldx_imm(0);
        self.jsr_hook(HOOK_READ);

        let eof = self.asm.label();
        let done = self.asm.label();
        self.asm.cmp_imm(1);
        self.asm.branch(Cc::NotEqual, eof);
        self.asm.lda_zp(T0);
        self.asm.clc();
        self.asm.adc_imm(1);
        self.asm.sta_zp(T0);
        self.asm.lda_imm(0);
        self.asm.adc_imm(0);
        self.asm.sta_zp(T0 + 1);
        self.asm.jmp(done);

        self.asm.bind(eof);
        self.set_pair(T0, 0);
        self.asm.bind(done);
        self.commit(result, T0);
    }

    /// Words a hook pops, written into the block below the C stack top,
    /// the first where the C stack pointer is left.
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

    /// The label of a block holding `words`, added to the pool if it is new.
    fn intern(&mut self, words: [u16; 2]) -> super::asm::Label {
        if let Some(block) = self.pool.iter().find(|block| block.words == words) {
            return block.label;
        }
        let label = self.asm.label();
        self.pool.push(ArgumentBlock { label, words });
        label
    }

    /// The pool, after the code it belongs to.
    fn emit_pool(&mut self) {
        for ArgumentBlock { label, words } in std::mem::take(&mut self.pool) {
            self.asm.bind(label);
            for word in words {
                self.asm.word(word);
            }
        }
    }

    fn region(&mut self, region: RegionId) {
        // The program outlives this, so the walk borrows it rather than
        // `self`, and the loop stays one pass over a contiguous run.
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

    /// Write the instructions of `region` that `order` names, in that
    /// order.
    fn run(&mut self, region: RegionId, steps: &[(&Op, &[ValueId])], order: &[usize]) {
        for (at, &index) in order.iter().enumerate() {
            let (op, results) = steps[index];
            let after = order[at + 1..].iter().map(|&later| steps[later]);
            let jumped = self.plan_jumps(region, op, results, after);
            self.instruction(op, results);
            self.jumped_result = jumped.or(self.jumped_result);
            self.release_last_reads(region, op, results);
        }
    }

    /// Have a branch answer by jumping where what it answers is only asked
    /// whether it is nought, by the branch written next or by the arm it
    /// ends answering so itself. The value it answers, in the second case.
    ///
    /// `a | b` is a branch on `a` answering one, or else whatever a branch
    /// on `b` answers, and the `if` reading that is a third branch: a one
    /// or a nought worked out, kept and tested, nineteen cycles where the
    /// two comparisons and their branches are eight. An arm that answers a
    /// number known before the program runs jumps to where the reader
    /// would have gone for it, and the reader's arms begin there.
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
        // What is written next: a number known before the program runs is
        // nothing written.
        let mut after =
            after.filter(|(op, _)| !matches!(op, Op::Constant { .. } | Op::AddressOf(_)));
        match after.next() {
            Some((&Op::If { condition, .. }, _)) if condition == result => {
                let targets = self.branch_targets();
                self.plan_read_by(result, targets, targets);
                None
            }
            // Asked whether it is nought, which is the same question the
            // other way up.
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
            Some(_) => None,
        }
    }

    /// [`Self::plan_jumps`] for a branch its arm ends by answering with, where
    /// the arm's own branch answers by jumping: this one goes where that
    /// does. The value it answers, where it does.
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
            self.planned_jumps = Some(PlannedJumps {
                into: targets,
                next: None,
            });
            result
        })
    }

    /// Have the branch about to be written answer by jumping to `into`, and
    /// the branch after it, asking `value`, begin its arms at `arms`.
    const fn plan_read_by(&mut self, value: ValueId, into: BranchTargets, arms: BranchTargets) {
        self.planned_jumps = Some(PlannedJumps {
            into,
            next: Some(Jumped {
                value,
                targets: arms,
            }),
        });
    }

    /// Two new labels, for nought and for anything else.
    fn branch_targets(&mut self) -> BranchTargets {
        BranchTargets {
            zero: self.asm.label(),
            nonzero: self.asm.label(),
        }
    }

    /// Tell the assembler which places the instruction just written was
    /// the last to read, so that a store to one it took from a register
    /// instead is taken back: see [`Assembler::mark_dead`].
    ///
    /// A value one instruction reads, worked out in the region that
    /// instruction is in, is read by nothing once that instruction is
    /// written: nothing goes round to it again without its being worked
    /// out again first. A value that is another under a new name, in the
    /// other's place, is so read where the other is read by its renaming
    /// alone, all the way back. And the place is given up only where the
    /// instruction's answer was not worked out there.
    fn release_last_reads(&mut self, region: RegionId, op: &Op, results: &[ValueId]) {
        let program = self.program;
        // An address reached another way has read nothing yet; and with
        // no store unread there is nothing to take back.
        let unbuilt = results
            .first()
            .is_some_and(|result| self.unbuilt[result.index()]);
        if self.asm.has_unread_stores() && !unbuilt {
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
            // written, and its places are given up then: see
            // [`Self::decide`].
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

    /// Store each source into its destination as one simultaneous
    /// assignment, however many there are.
    ///
    /// A move is made once nothing still to be moved reads the place it
    /// writes, so most need no scratch: each destination is written once,
    /// and what is left when none is free is moves going round in a ring,
    /// each writing what the next reads. One of a ring's sources is then
    /// held aside in `T1`, which frees the move writing its place, and the
    /// ring unwinds from there to the move that takes `T1`, before another
    /// ring can want it.
    fn transfer(&mut self, sources: &[ValueId], destinations: &[ValueId]) {
        // A value that already lives where it is going does not move, which
        // is what makes a coalesced loop parameter free -- unless it is one
        // byte and where it is going is two: it was written as one, and the
        // byte above it still has to be made nought.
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

    /// Whether two values are held in the very same place.
    fn same_place(&self, left: ValueId, right: ValueId) -> bool {
        match (self.source[left.index()], self.source[right.index()]) {
            (Source::Home(a), Source::Home(b)) => a == b,
            (Source::Slot(a), Source::Slot(b)) => a == b,
            _ => false,
        }
    }

    /// Branch to `target` when a comparison comes out as `expected`, and fall
    /// through when it does not: by its low bytes alone where those settle
    /// it, see [`low_settles`].
    fn decide(&mut self, comparison: Comparison, expected: When, target: super::asm::Label) {
        let Comparison {
            relation,
            left,
            right,
        } = comparison;
        let expected = expected == When::Holds;
        let settled = low_settles(self.program, relation, left, right);
        // The operands may load, and the flags have to outlive that, so
        // both are in hand before the comparison itself.
        let left = self.operand(left, T0);
        let right = self.operand(right, T1);
        // Where one comparison of a byte and one branch settle it, what
        // it reads is read by the time the branch is written, and a store
        // of what it took from a register instead is taken back there.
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

    /// Branch when a condition is true.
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

    /// Branch when a condition is false.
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

    /// The upper bound established in the true arm of a comparison.
    fn comparison_bound(&self, comparison: Option<Comparison>) -> Option<Bound> {
        let Comparison {
            relation: Relation::Less,
            left,
            right,
        } = comparison?
        else {
            return None;
        };
        let Source::Const(limit) = self.source[right.index()] else {
            return None;
        };
        limit.checked_sub(1).map(|high| Bound {
            value: left,
            most: high,
        })
    }

    /// The comparison waiting for the branch on `condition`, where one is.
    fn take_comparison(&mut self, condition: ValueId) -> Option<Comparison> {
        self.pending
            .take_if(|pending| pending.condition == condition)
            .map(|pending| pending.comparison)
    }

    /// Whether this arm reaches its enclosing `if`'s continuation.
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
        let planned_jumps = self.planned_jumps.take();
        let into = planned_jumps.map(|planned| planned.into);
        self.arms(condition, [then_region, else_region], results, into);
        if let Some(PlannedJumps {
            next: Some(threaded),
            ..
        }) = planned_jumps
        {
            self.threaded = Some(threaded);
        }
    }

    /// A branch's two arms, answering into `results` or, given `into`, by
    /// jumping there: see [`Self::plan_jumps`].
    fn arms(
        &mut self,
        condition: ValueId,
        [then_region, else_region]: [RegionId; 2],
        results: &[ValueId],
        into: Option<BranchTargets>,
    ) {
        let comparison = self.take_comparison(condition);
        let bound = self.comparison_bound(comparison);
        // An arm answering by jumping never runs into what follows.
        let falls = |yields: bool| yields && into.is_none();
        let (then_yields, else_yields) = (
            falls(self.yields(then_region)),
            falls(self.yields(else_region)),
        );
        if let Some(Jumped { targets, .. }) =
            self.threaded.take_if(|jumped| jumped.value == condition)
        {
            // A comparison that was waiting for this branch is never
            // written, and reads nothing.
            self.dead_at_branch.clear();
            self.emit_threaded_arms(targets, [then_region, else_region], results, into);
            return;
        }

        let open = OpenIf {
            results: results.to_vec(),
            end: None,
            into,
        };
        // Put an arm that cannot reach the continuation before the one that
        // can. The yielding arm then runs straight into the instructions
        // after the `if`, without a transfer through storage or a jump over
        // the terminal arm.
        if then_yields && !else_yields {
            let continuing = self.asm.label();
            self.branch_if_true(condition, comparison, continuing);
            self.arm(else_region, open.clone(), None);
            self.asm.bind(continuing);
            self.arm(then_region, open, bound);
            return;
        }
        let otherwise = self.asm.label();
        let end = self.asm.label();
        self.branch_if_false(condition, comparison, otherwise);
        // Only a then arm with an else arm after it that also reaches the
        // continuation has something to jump over. The else arm, written
        // last, runs straight into it.
        let over = then_yields && else_yields;
        let then_open = OpenIf {
            end: over.then_some(end),
            ..open.clone()
        };
        self.arm(then_region, then_open, bound);
        self.asm.bind(otherwise);
        self.arm(else_region, open, None);
        self.asm.bind(end);
    }

    /// One arm of a branch being written as `open` says, under `bound`.
    fn arm(&mut self, region: RegionId, open: OpenIf, bound: Option<Bound>) {
        self.ifs.push(open);
        self.region_below(region, bound);
        self.ifs.pop();
    }

    /// The arms of a branch on what the branch before it answered by
    /// jumping: each begins where that one jumped for it, and nothing is
    /// asked. The arm the last jump written goes to comes first, so that
    /// jump is to the next instruction and is not written; but an arm
    /// reaching what follows comes after one that does not, and runs into
    /// it.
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

    /// Where a loop's body asks whether to go on, where what it asks first
    /// settles that: one arm leaves the loop and the other goes on with
    /// the body. See [`Self::loop_entered_at_test`].
    fn find_loop_test(&self, body: RegionId, order: &[usize]) -> Option<LoopTest> {
        let program = self.program;
        let exit = program.region(body).terminator.map(|exit| exit.exit);
        // The first branch the body comes to, and nothing if it answers
        // anything: what follows it would read that.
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
        if !results.is_empty() {
            return None;
        }
        let reaches_continue = |arm: RegionId| path_to_continue(program, arm, &mut Vec::new());
        let ends_body = at + 1 == order.len();
        let continue_is_then = self.continues_first(exit, ends_body, [then_region, else_region])?;
        let (continue_arm, exit_arm) = if continue_is_then {
            (then_region, else_region)
        } else {
            (else_region, then_region)
        };
        // Something has to go round after the question for there to be a
        // jump back to save, and the arm leaving must leave.
        let body_follows = at + 1 < order.len() || !program.ops(continue_arm).is_empty();
        let short = self.short_body(body, &order[at + 1..], continue_arm);
        (body_follows && short && !reaches_continue(exit_arm)).then_some(LoopTest {
            at,
            condition,
            continue_arm,
            exit_arm,
            continue_is_then,
        })
    }

    /// Whether what goes round after a loop's question, the arm `on` and
    /// the instructions of `body` that `after` names, is a few
    /// instructions, none holding instructions of its own.
    ///
    /// A branch reaches 127 bytes back. Past that it is a branch over a
    /// jump, which is what going round cost before, and the jump in is
    /// then paid for nothing.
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

    /// Whether the first arm of the branch a loop's body asks by is the
    /// one that goes on, where one arm goes on and the other leaves.
    fn continues_first(
        &self,
        exit: Option<Exit>,
        ends_body: bool,
        [then_region, else_region]: [RegionId; 2],
    ) -> Option<bool> {
        let program = self.program;
        let reaches_continue = |arm: RegionId| path_to_continue(program, arm, &mut Vec::new());
        match exit {
            // The body goes round at its end: the arm that comes back to
            // it goes on, and the other leaves.
            Some(Exit::Continue) if self.yields(then_region) != self.yields(else_region) => {
                Some(self.yields(then_region))
            }
            // The branch ends the body: one arm goes round and the other
            // does not.
            None if ends_body && reaches_continue(then_region) != reaches_continue(else_region) => {
                Some(reaches_continue(then_region))
            }
            _ => None,
        }
    }

    /// A loop begun by a jump to its question, which is written after its
    /// body rather than before:
    ///
    /// ```text
    ///         jmp question
    /// body:   ...
    /// question: ...
    ///         branch to body where it goes on
    ///         ... leaving
    /// ```
    ///
    /// Written as it reads, question first, each turn branches past the
    /// way out and jumps back at the end: five cycles. Written so, the
    /// question's own branch is the one that goes back, three, and the
    /// jump is paid once, on the way in. It is the same instructions run
    /// in the same order, so nothing needs showing but that every way to
    /// the question is written before it: the way in, and each going
    /// round from the body, the arm that leaves holding none.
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
        self.asm.bind_reentered(top);
        // The arm that goes on, then whatever of the body follows the
        // branch, going round by running into the question.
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
        if test.continue_is_then {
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
        self.transfer(initial, params);
        // A count read as a byte starts with nought above it in its pair:
        // its next value is worked out there in both.
        for &param in params {
            if let (true, Source::Home(home)) = (
                self.narrowed_counts[param.index()],
                self.source[param.index()],
            ) {
                self.asm.copy_byte(ByteOperand::Imm(0), home + 1);
            }
        }
        let order = self.order(body, params);
        let open = OpenLoop {
            params: params.to_vec(),
            head,
            results: results.to_vec(),
            end,
        };
        if let Some(test) = self.find_loop_test(body, &order) {
            self.loops.push(open);
            self.loop_entered_at_test(body, &order, test, head);
        } else {
            self.asm.bind_reentered(head);
            self.loops.push(open);
            self.region(body);
        }
        self.loops.pop();
        self.asm.bind(end);
        for KeptSlot { slot, values, .. } in kept {
            for value in values {
                self.source[value.index()] = Source::Slot(slot);
            }
        }
    }

    /// The zero-page pair an address is reached through: the pair it
    /// lives in, where it lives in one, and otherwise `PTR`, read into.
    fn pointer(&mut self, address: ValueId) -> u8 {
        if let Source::Home(home) = self.source[address.index()]
            && self.is_wide(address)
        {
            return home;
        }
        self.read(PTR, address);
        PTR
    }

    /// Read what the loop `body` reads out of the frame every time round
    /// into the pair kept for each, once, and say it lives there: each
    /// slot kept, with its pair and the values read from it.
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

    /// Add up, where the loop `body` begins, what each address it reaches
    /// through a pair is of that the loop does not change.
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

    /// Where a term of an address can be read, both bytes, moved up as it
    /// says: a number as it then is, a value as it lives, and one moved up
    /// in `T0`.
    fn term(&mut self, term: Term) -> Operand {
        let from = match self.operand(term.value, T0) {
            Operand::Zp { at, .. } => Operand::Zp {
                at,
                wide: term.wide,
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

    /// A pair with something added to it, both bytes.
    fn add_into(&mut self, pair: u8, from: Operand) {
        self.asm.clc();
        self.asm.lda_zp(pair);
        self.accumulate(Binary::Add, from.byte(0));
        self.asm.sta_zp(pair);
        self.asm.lda_zp(pair + 1);
        self.accumulate(Binary::Add, from.byte(1));
        self.asm.sta_zp(pair + 1);
    }

    /// The pair an address is reached through, with `Y` saying how far on:
    /// the pair a loop keeps for it and the byte the loop changes, where it
    /// reaches the address so, and otherwise the address itself and the
    /// offset alone. `Y` is set last, after anything that might use it.
    fn reaching(&mut self, address: ValueId, offset: Offset) -> u8 {
        let at = displacement(offset);
        let Some(reached) = self.reached[address.index()] else {
            let base = self.pointer(address);
            self.asm.ldy_imm(at);
            return base;
        };
        // `Y` may hold the byte still, from the last byte reached with it,
        // and then steps on to this one.
        let named = u32::try_from(reached.index.index()).expect("fewer values") << 3
            | u32::from(reached.scale);
        let past = at - reached.least;
        // Loading it afresh costs a read of the byte, moving it up where
        // it is moved up, and the steps on from there; stepping back from
        // where `Y` was left costs the steps, two cycles each.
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

    /// Load `Y` with the byte an address is reached by, moved up as it is
    /// to be, and `past` more, and say that it holds it.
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
            // Moved up in the accumulator, with the offset past the least
            // added there, since `Y` has only its steps of one.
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
        let base = self.reaching(address, offset);
        // The answer goes where it lives, unless that is the pair it is
        // being read through, whose low half the high one still needs.
        let dest = match self.dest(result) {
            dest if dest == base => T0,
            dest => dest,
        };
        self.asm.lda_ind_y(base);
        self.asm.sta_zp(dest);
        // A byte read as a byte has nothing above it to write.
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

    fn platform_call(&mut self, name: &str, args: &[ValueId], results: &[ValueId]) {
        match name {
            "write!" => self.move_bytes(Operand::Imm(1), args[0], args[1], HOOK_WRITE),
            "write_fd!" => self.stream(args, HOOK_WRITE, results[0]),
            "read_fd!" => self.stream(args, HOOK_READ, results[0]),
            "open_at!" => self.open_at(args, results[0]),
            "fd_close!" => self.close_fd(args, results[0]),
            "read_byte!" => self.read_byte(results[0]),
            "exit!" => {
                let status = self.operand(args[0], T0);
                self.load(status.byte(0));
                self.asm.jmp_abs(self.machine.exit_address());
            }
            // The console's memory, which is where everything it has is
            // reached: a byte written where an address names, or read.
            "poke!" => self.poke(args[0], args[1]),
            "peek!" => self.peek(args[0], results[0]),
            "frame_shown!" => self.jsr_hook(nes::SHOW_FRAME),
            // There is no kernel to ask, so the region is the next unused
            // memory above the image, as far as where the frames have
            // reached down to.
            "grow" => {
                self.grow(args[0]);
                self.commit(results[0], T1);
            }
            other => panic!("`{other}` is not one this answers for, which `accepts` says first"),
        }
    }

    /// Write a byte where an address names. One known before the program
    /// runs is written to directly, which reads nothing on the way: the
    /// console's registers are reached so, and several of them count what
    /// reads them. One worked out is reached through a pointer, which reads
    /// the byte before writing it, so only memory may be named that way.
    fn poke(&mut self, address: ValueId, value: ValueId) {
        if let Some(at) = self.known_address(address) {
            let byte = self.operand(value, T0);
            self.load(byte.byte(0));
            self.asm.sta_abs(at);
        } else {
            self.store_at(Width::Byte, address, Offset::Bytes(0), value);
        }
    }

    /// The address a value is, where that is known before the program runs.
    fn known_address(&self, address: ValueId) -> Option<u16> {
        match self.source[address.index()] {
            Source::Const(word) => u16::try_from(word).ok(),
            _ => None,
        }
    }

    /// The byte an address names, read once.
    fn peek(&mut self, address: ValueId, result: ValueId) {
        if let Some(at) = self.known_address(address) {
            self.asm.lda_abs(at);
            self.asm.sta_zp(T0);
            self.asm.lda_imm(0);
            self.asm.sta_zp(T0 + 1);
            self.commit(result, T0);
        } else {
            self.load_at(Width::Byte, address, Offset::Bytes(0), result);
        }
    }

    /// `bytes` more of the heap, where it starts in `T1`: or, where that
    /// would pass the frames or the end of memory, `$FFFF`, which is where
    /// no request fits, as a target that has no more answers.
    fn grow(&mut self, bytes: ValueId) {
        self.read(T0, bytes);
        let no_room = self.asm.label();
        let done = self.asm.label();
        // Where the heap would end, in `T0`.
        self.asm.clc();
        self.asm.lda_zp(HEAP);
        self.asm.adc_zp(T0);
        self.asm.sta_zp(T0);
        self.asm.lda_zp(HEAP + 1);
        self.asm.adc_zp(T0 + 1);
        self.asm.sta_zp(T0 + 1);
        self.asm.branch(Cc::Carry, no_room);
        // Past the frame pointer is into the frames.
        self.asm.sec();
        self.asm.lda_zp(FP);
        self.asm.sbc_zp(T0);
        self.asm.lda_zp(FP + 1);
        self.asm.sbc_zp(T0 + 1);
        self.asm.branch(Cc::NoCarry, no_room);
        self.asm.lda_zp(HEAP);
        self.asm.sta_zp(T1);
        self.asm.lda_zp(HEAP + 1);
        self.asm.sta_zp(T1 + 1);
        self.asm.lda_zp(T0);
        self.asm.sta_zp(HEAP);
        self.asm.lda_zp(T0 + 1);
        self.asm.sta_zp(HEAP + 1);
        self.asm.jmp(done);
        self.asm.bind(no_room);
        self.asm.lda_imm(0xFF);
        self.asm.sta_zp(T1);
        self.asm.sta_zp(T1 + 1);
        self.asm.bind(done);
    }

    /// Arguments go in fixed pairs, so the callee has to take its copies
    /// before anything it calls overwrites them.
    fn call(&mut self, function: FunctionId, args: &[ValueId], results: &[ValueId]) {
        for (index, &arg) in args.iter().enumerate() {
            let index = u8::try_from(index).expect("a few arguments");
            assert!(index < ARG_COUNT, "at most four arguments");
            self.read(ARGS + 2 * index, arg);
        }
        let target = self.starts[function.index()];
        self.asm.jsr(target);
        self.reach_frame();
        for (index, &result) in results.iter().enumerate() {
            let index = u8::try_from(index).expect("a few results");
            assert!(index < RESULT_COUNT, "at most four results");
            self.commit(result, R0 + 2 * index);
        }
    }

    /// Only explicit narrowing discards bits, including widths inside a byte.
    /// A promotion leaves a fitting value unchanged.
    /// A value read at another width.
    ///
    /// An answer of eight bits or fewer is one byte worked out of one byte:
    /// nothing above them survives, so nothing above them is read. Only a
    /// wider answer goes through a scratch pair, where the half being kept
    /// may be the high one.
    fn convert(&mut self, class: Class, value: ValueId, result: ValueId) {
        let kept = bits(class);
        // Nothing to take off that a place holds, nothing wanted that is
        // not there, and already where it is going.
        if self.same_place(value, result) && self.alias[result.index()] == Some(value) {
            return;
        }
        if kept <= 8 {
            self.narrow(kept, value, result);
            return;
        }
        self.read(T0, value);
        let wide = self.is_wide(result);
        if kept == 0 {
            // Fixed0 has exactly one inhabitant: reduction modulo one.
            self.set_place(T0, 0, wide);
        } else if kept < bits(self.program.class(value)) && !self.fits_on_path(value, kept) {
            let byte = if kept <= 8 { T0 } else { T0 + 1 };
            let mask = ((1u16 << ((kept - 1) % 8 + 1)) - 1).to_le_bytes()[0];
            if mask != 0xFF {
                self.asm.lda_zp(byte);
                self.asm.and_imm(mask);
                self.asm.sta_zp(byte);
            }
            // What is left above the bits kept is dropped by not writing it
            // down, wherever the answer is narrow enough not to have any.
            if kept <= 8 && wide {
                self.asm.lda_imm(0);
                self.asm.sta_zp(T0 + 1);
            }
        }
        self.commit(result, T0);
    }

    /// The same, where the answer is one byte: read the byte it is worked
    /// out of, take off what the width does not keep, and write it down.
    fn narrow(&mut self, kept: u16, value: ValueId, result: ValueId) {
        let stored_bits = self.stored(value);
        let from = self.operand(value, T0);
        let dest = self.dest(result);
        if kept == 0 {
            // Fixed0 has exactly one inhabitant: reduction modulo one.
            self.asm.lda_imm(0);
        } else {
            // A value already where it is going, with nothing to take off
            // it, is a value this has nothing to do about.
            if kept >= stored_bits && matches!(from, Operand::Zp { at, .. } if at == dest) {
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

    /// A step of one over the place the result already occupies is an
    /// increment there: of a byte, or of a pair, which carries into the high
    /// byte only on a wrap. Both bytes of a pair have to be the value's: a
    /// byte in a pair says nothing of the byte above it. Whether it was
    /// stepped so.
    fn stepped(
        &mut self,
        op: Binary,
        left: Operand,
        right: Operand,
        dest: u8,
        width: Width,
    ) -> bool {
        let (Operand::Zp { at, wide }, Operand::Imm(1)) = (left, right) else {
            return false;
        };
        if at != dest || !matches!(op, Binary::Add | Binary::Sub) {
            return false;
        }
        match (width, op) {
            (Width::Word, _) if wide => self.step(op, dest),
            (Width::Byte, Binary::Add) => self.asm.inc_zp(dest),
            (Width::Byte, _) => self.asm.dec_zp(dest),
            _ => return false,
        }
        true
    }

    /// A byte added to a pair where the pair lives, its low half already
    /// summed, reaches the high half only as a carry, which is a step
    /// taken or not: three cycles where there is none, to the eight of
    /// adding nought. Whether the high half was done so.
    fn carried_up(
        &mut self,
        op: Binary,
        left: Operand,
        right: Operand,
        dest: u8,
        width: Width,
    ) -> bool {
        let (Operand::Zp { at, wide: true }, ByteOperand::Imm(0), Width::Word) =
            (left, right.byte(1), width)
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
        // A value added to itself is that value moved up one place.
        // `simplify` says so wherever it can see one value read twice; what
        // it cannot see is two values given the same place, and a place
        // holds what it holds. It also never sees a program handed straight
        // to a target.
        if op == Binary::Add && left == right {
            self.shifted(Direction::Up, left, dest, 1, width);
            if let Some(carry) = carry_after {
                self.asm.record_carry(carry);
            }
            return;
        }
        // Addition may start from either side. Keep the source order on a tie,
        // but do not replace the byte already in the accumulator with the
        // other one. This is deliberately byte-only: a word operation starts
        // at its low half while the preceding operation leaves its high half
        // in the accumulator.
        if op == Binary::Add
            && width == Width::Byte
            && self.asm.needs_load(left.byte(0))
            && !self.asm.needs_load(right.byte(0))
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
        // An answer of eight bits or fewer has nothing above them to write,
        // and the place it goes to keeps nothing above them either.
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

    /// A step of one over a pair, which reaches the high byte only where the
    /// low one wrapped.
    /// Whether `left - right` can borrow: not where the least the first
    /// can be is at least the most the second can.
    fn may_borrow(&self, left: ValueId, right: ValueId) -> bool {
        may_borrow(self.program, left, right)
    }

    /// `left - right` where nothing borrows: a subtraction with no test,
    /// of the low bytes alone where that is all the answer is.
    fn difference(&mut self, left: Operand, right: Operand, result: ValueId) {
        let dest = self.dest(result);
        // One less than what lives there is a step down where it lives.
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

    /// `left - right`, or nought where that borrows.
    ///
    /// The subtraction's carry is the comparison, set exactly where `left`
    /// is at least `right`, so where the borrow is worked out anyway the
    /// subtraction is the test. A one-byte answer out of two-byte operands
    /// would work out a high byte for its borrow alone, pushing the low one
    /// out of A; there the comparison decides first and only the low byte
    /// is subtracted.
    fn monus(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let borrows = self.may_borrow(left, right);
        let left = self.operand(left, T0);
        let right = self.operand(right, T1);
        let dest = self.dest(result);
        let wide = self.is_wide(result);
        if !borrows {
            return self.difference(left, right, result);
        }
        // High bytes that are the same literal or place leave the borrow as
        // the low byte did.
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
            self.clear(dest, wide);
            self.asm.bind(kept);
        } else {
            let under = self.asm.label();
            let done = self.asm.label();
            self.branch_if_holds(Relation::Less, left, right, under);
            self.load(left.byte(0));
            let low = self.begin_chain(Binary::Sub, right.byte(0));
            self.accumulate(Binary::Sub, low);
            self.asm.sta_zp(dest);
            self.asm.jmp(done);
            self.asm.bind(under);
            self.clear(dest, false);
            self.asm.bind(done);
        }
        self.commit(result, dest);
    }

    /// Nought in a place, one byte or both.
    fn clear(&mut self, at: u8, wide: bool) {
        self.asm.copy_byte(ByteOperand::Imm(0), at);
        if wide {
            self.asm.copy_byte(ByteOperand::Imm(0), at + 1);
        }
    }

    /// Ready the carry for the low byte of a sum or difference, and say
    /// what that byte is then combined with.
    ///
    /// A literal can take up a carry already the other way: with carry set,
    /// `adc #v-1` answers what `adc #v` does with it clear, carry out
    /// included, and with carry clear `sbc #v-1` answers `sbc #v`. Nought
    /// has nothing below it to become.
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

    /// A value with its bits moved, which this processor does one place at
    /// a time.
    ///
    /// A byte stays in the accumulator throughout: one instruction a place,
    /// and a single store at the end. Wider than that it cannot, so the
    /// first move reads the value into the answer and the rest move the
    /// answer where it lies, two instructions a place.
    ///
    /// The carry is what joins the halves. Neither the store of one byte nor
    /// the load of the next touches it, so the bit leaving one is still
    /// there to enter the other; moving up that means starting at the low
    /// byte, and moving down, at the high one.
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

    /// A byte moved in the accumulator, a place at a time.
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

    /// A pair moved eight places or more, or seven, which is a byte's
    /// move and the places left over: whether it was written so.
    ///
    /// Eight places up is the low byte where the high one was and nought
    /// below it, and any more are the one byte moved up in the accumulator.
    /// Seven is eight the one way and one back the other, the bit that
    /// crosses going through the carry: twenty cycles, where a place at a
    /// time through both bytes is seventy. Each half is read before the
    /// other is written, so the pair may be moved where it lies.
    fn shifted_by_bytes(
        &mut self,
        direction: Direction,
        value: Operand,
        dest: u8,
        by: u16,
    ) -> bool {
        // The byte that crosses to the other half, and the half it leaves.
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
                // The one bit of the half left behind that stays, in the
                // carry, then into the byte that crosses, whose own last
                // bit goes on into what was nought.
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

    /// Use the accumulator's shift for a byte-sized multiplication by three.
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

    /// A byte multiplied by a number known before the program runs, by
    /// doubling and adding in the accumulator: from the number's top bit
    /// down, the sum so far is doubled, and the byte added where the bit is
    /// set. Seven is two doublings and two additions, 17 cycles where the
    /// loop that finds the bits as it runs takes some sixty. Only the low
    /// byte of the product is kept, so only the number's low byte counts.
    /// The original remains in its home until the final store, so the
    /// result may share that home without losing the addend.
    fn multiply_by(&mut self, value: ValueId, by: u16, result: ValueId) -> bool {
        let by = by.to_le_bytes()[0];
        if self.needed(result) > 8 || by < 2 {
            return false;
        }
        let from = self.operand(value, T0);
        let dest = self.dest(result);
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

    /// Keep a byte sum's ninth bit in carry while dividing it by two.
    /// Both source bytes are consumed before the answer is written, so the
    /// answer may share either source's home.
    fn halve_sum(&mut self, left: ValueId, right: ValueId, result: ValueId) {
        let mut left = self.operand(left, T0);
        let mut right = self.operand(right, T1);
        if self.asm.needs_load(left.byte(0)) && !self.asm.needs_load(right.byte(0)) {
            (left, right) = (right, left);
        }
        self.load(left.byte(0));
        self.asm.clc();
        self.accumulate(Binary::Add, right.byte(0));
        self.asm.ror();
        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        self.commit(result, dest);
    }

    /// Shift/add until an eight-bit multiplier is exhausted. Only the low
    /// product byte is retained, so overflow and signedness do not matter.
    /// Source values survive in their homes; the scratch bytes are clobbered.
    /// This is White Flame's 2003 early-exit layout, with target-owned scratch.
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

        let dest = self.dest(result);
        self.asm.sta_zp(dest);
        self.commit(result, dest);
    }

    /// Shift/add in exactly sixteen rounds, independent of operand values.
    /// Only scratch pairs and X are destroyed; homes, ARGC and call arguments
    /// are untouched. The fit proof guarantees the final product fits.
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

    /// Restoring unsigned long division: T0 becomes the quotient and PTR
    /// the remainder. Each round consumes one dividend bit. The carry out
    /// of the remainder is its seventeenth bit, not something to discard
    /// before deciding to subtract. Division by zero is handled separately.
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
        self.asm.inc_zp(T0); // the shifted-in quotient bit was zero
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

    /// Read a byte the accumulator is about to work on. What it already
    /// holds it does not read again.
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
        // argument hook returns a word in A:X, so this can test its high half
        // without spilling either register merely to load it back.
        if self.asm.needs_load(left) && self.asm.is_in_x(left) {
            match right {
                ByteOperand::Imm(value) => self.asm.cpx_imm(value),
                ByteOperand::Zero(at) => self.asm.cpx_zp(at),
            }
            return;
        }
        self.load(left);
        match right {
            ByteOperand::Imm(value) => self.asm.cmp_imm(value),
            ByteOperand::Zero(at) => self.asm.cmp_zp(at),
        }
    }

    /// Set Z for a branch on whether two bytes are equal, and nothing a
    /// branch on carry could read. Against nought, a byte Z already
    /// reflects needs no compare at all.
    fn test_equal(&mut self, left: ByteOperand, right: ByteOperand) {
        if is_zero(right) {
            if self.asm.is_reflected_in_z(left) {
                return;
            }
            // Read into the accumulator, the byte has just set the flag:
            // unless `X` holds it, and is compared without a read.
            if matches!(left, ByteOperand::Zero(_)) && !self.asm.is_in_x(left) {
                self.load(left);
                if self.asm.is_reflected_in_z(left) {
                    return;
                }
            }
        }
        self.compare_byte(left, right);
    }

    /// [`Self::branch_if_holds`] of two whose high bytes are the same literal or
    /// place, as narrow values' are, both nought: they tie, and the low
    /// byte decides alone, by one branch with no label after it for
    /// anything else to land on.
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

    /// Branch to `yes` when the relation holds, and fall through when it
    /// does not.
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
            // Unsigned, high byte first; the low byte only decides a tie.
            // Nothing is under nought, so against it only Z is read.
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

    /// Branch to `no` when the relation does not hold, and fall through when
    /// it does.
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

    /// `dest = left relation right`, as one or zero.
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
        // What a reached address was worked out through is never read.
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
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => self.monus(*left, *right, results[0]),
            Op::Binary { op, left, right } => {
                if self.halved_sums[results[0].index()].is_some() {
                    return;
                }
                // A sum that is one of its numbers lives where it does.
                if self.alias[results[0].index()].is_some() {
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
                }
                if matches!(op, Binary::Mul | Binary::Div | Binary::Mod) {
                    // Copy both operands before touching any destination: loop
                    // coalescing may give it the same home as an input.
                    self.read(T0, *left);
                    self.read(T1, *right);
                    let pair = if *op == Binary::Mul {
                        self.multiply();
                        PTR
                    } else {
                        self.divide();
                        if *op == Binary::Div { T0 } else { PTR }
                    };
                    self.commit(results[0], pair);
                    return;
                }
                let left_id = *left;
                let right_id = *right;
                let left = self.operand(left_id, T0);
                let right = self.operand(right_id, T1);
                // As wide as anything reads the answer, which is not always
                // as wide as the answer can be: a sum narrowed straight away
                // has a high half nobody looks at and nothing writes it.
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
                if *direction == Direction::Down
                    && *by == 1
                    && let Some((left, right)) = self.halved_sums[value.index()]
                {
                    self.halve_sum(left, right, results[0]);
                    return;
                }
                // What a shift down keeps comes from `by` bits further up,
                // so it is worked out that much wider than it is read,
                // where the value it moves has bits there.
                let read = self.needed(results[0]);
                let class_bits = bits(self.program.class(*value));
                let needed = match direction {
                    Direction::Up => read,
                    Direction::Down => read.max(read.saturating_add(*by).min(class_bits)),
                };
                let from = self.operand(*value, T0);
                let dest = self.dest(results[0]);
                if *direction == Direction::Down && read <= 8 && *by >= 8 && class_bits <= 16 {
                    // A byte read from a word moved down a byte or more is
                    // its high byte moved down the rest.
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
                // answer and the one-or-zero word is never built.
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
            Op::Call { function, args } => {
                if let Some(symbol) = program.function(*function).external() {
                    self.platform_call(program.name(symbol), program.values(*args), results);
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

    /// Leave an arm of a branch that answers by jumping: to where `value`
    /// being nought goes, or to where its being anything else does. An
    /// arm whose last branch answered so for it has already gone.
    fn yield_by_jumping(&mut self, value: ValueId, targets: BranchTargets) {
        let BranchTargets { zero, nonzero } = targets;
        if self.jumped_result.take() == Some(value) {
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
                self.transfer(values, &params);
                self.asm.jmp(head);
            }
            Exit::Break => {
                let frame = self.loops.last().expect("a break inside a loop");
                let (results, end) = (frame.results.clone(), frame.end);
                self.transfer(values, &results);
                self.asm.jmp(end);
            }
            Exit::Return => {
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
        }
    }

    /// `value` when it is known at assembly time, without emitting anything.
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

/// A memory width as this machine moves it: sixteen bits is its word, and
/// nothing is wider than that.
fn machine_width(width: Width) -> Width {
    match width {
        Width::Byte => Width::Byte,
        Width::Bits16 | Width::Word => Width::Word,
        Width::Bits32 => unreachable!("nothing is wider than a word, which validation checks"),
    }
}

/// How wide a class is held, which for anything unfixed is a word.
fn bits(class: Class) -> u16 {
    class.bits(WORD_BITS)
}

/// A byte distance, which is what the machine addresses in.
fn displacement(offset: Offset) -> u8 {
    let bytes = match offset {
        Offset::Bytes(bytes) => bytes,
        Offset::Words(words) => words * WORD,
    };
    u8::try_from(bytes).expect("an offset a single index register can reach")
}
