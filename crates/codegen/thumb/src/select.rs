//! Selection of Thumb operations over virtual registers.
//!
//! Structured machine-IR regions become blocks and edges for the shared
//! allocator. A constant is written again before each use, since seven
//! registers are too few to keep one across a loop. A comparison only a
//! branch reads is selected beside that branch, so the branch reads its
//! flags.

use crate::assembler::{Literal, Reg, Section};
use barb::index::{Pool, Range};
use faun_machine::ir::{
    Binary, Direction, Exit, FrameLayout, FunctionId, Offset, Op, Origin, Program, RegionId,
    Relation, Terminator as SourceTerminator, ValueId, Width,
};
use faun_regalloc::registers::{self, BlockId, Constraint, InstId, Role, Timing, VReg};
use faun_regalloc::selection::stack_argument_room;
use faun_regalloc::{FunctionId as Owner, RegSet};

type OperandSpec = registers::OperandSpec<Reg>;
pub(crate) type Terminator = registers::Terminator<Reg>;
pub(crate) type Block = registers::Block<Reg>;

pub const WORD_BITS: u16 = 32;
const WORD_BYTES: i32 = 4;

/// A call passes its first values here and any others on the stack. Results
/// return the same way.
pub(crate) const CALL_REGISTERS: [Reg; 4] = [Reg::low(0), Reg::low(1), Reg::low(2), Reg::low(3)];
/// The program's entry returns only its exit status.
const STATUS_REGISTER: [Reg; 1] = [Reg::low(0)];

pub(crate) const ALLOCATABLE: [Reg; 7] = [
    Reg::low(0),
    Reg::low(1),
    Reg::low(2),
    Reg::low(3),
    Reg::low(4),
    Reg::low(5),
    Reg::low(6),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operation {
    Constant(Literal),
    Copy,
    Add,
    Subtract,
    /// The number's magnitude is below 256.
    AddNumber(i16),
    /// Subtraction that stops at zero.
    Monus,
    Multiply,
    And,
    Or,
    Xor,
    ShiftUp,
    ShiftDown,
    Divide,
    Remainder,
    ShiftBy {
        direction: Direction,
        by: u8,
    },
    /// Keeps this many low bits.
    Narrow(u8),
    Equal,
    Below,
    EqualNumber(u8),
    BelowNumber(u8),
    Load {
        width: Width,
        offset: i32,
    },
    /// The operands are the address and the value.
    Store {
        width: Width,
        offset: i32,
    },
    Call(FunctionId),
    /// The address of a local, this many bytes into the function's locals.
    FrameAddress(u32),
    /// A call's result after the first, which must be named straight after
    /// the call.
    CallResult(usize),
    /// These move a word of a call's stack area, where arguments come before
    /// results.
    LoadIncoming(u32),
    StoreIncoming(u32),
    LoadOutgoing(u32),
    StoreOutgoing(u32),
    WaitForInterrupt,
    Exit,
}

impl Operation {
    const fn calls_routine(self) -> bool {
        matches!(self, Self::Divide | Self::Remainder)
    }

    /// Whether the operation overwrites the link register.
    pub(crate) const fn links(self) -> bool {
        matches!(self, Self::Call(_)) || self.calls_routine()
    }

    const fn result_constraint(self) -> Constraint<Reg> {
        match self {
            Self::Call(_) | Self::Divide => Constraint::Fixed(CALL_REGISTERS[0]),
            Self::Remainder => Constraint::Fixed(CALL_REGISTERS[1]),
            Self::CallResult(at) => Constraint::Fixed(CALL_REGISTERS[at]),
            _ => Constraint::Any,
        }
    }

    const fn operand_constraint(self, at: usize) -> Constraint<Reg> {
        match self {
            Self::Call(_) | Self::Divide | Self::Remainder | Self::Exit => {
                Constraint::Fixed(CALL_REGISTERS[at])
            }
            _ => Constraint::Any,
        }
    }

    fn clobbers(self) -> RegSet {
        if self.links() {
            RegSet::of(&CALL_REGISTERS)
        } else {
            RegSet::EMPTY
        }
    }

    /// The call's later results stay in their registers until each is named.
    fn scratch(self) -> RegSet {
        match self {
            Self::CallResult(at) => RegSet::of(&CALL_REGISTERS[at..]),
            _ => RegSet::EMPTY,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Inst {
    pub(crate) operation: Operation,
    pub(crate) result: Option<VReg>,
    pub(crate) operands: Range,
}

#[derive(Debug)]
pub(crate) struct Selected {
    pub(crate) instructions: Pool<InstId, Inst>,
    pub(crate) code: registers::Code<Reg>,
    /// How many operands and terminators read each value.
    pub(crate) reads: Vec<u32>,
}

#[derive(Debug)]
struct BlockDraft {
    owner: Owner,
    params: Vec<VReg>,
    constraints: Vec<Constraint<Reg>>,
    instructions: Vec<InstId>,
    terminator: Option<Terminator>,
}

#[derive(Clone, Copy, Default)]
struct Flow {
    join: Option<BlockId>,
    repeat: Option<BlockId>,
    exit: Option<BlockId>,
}

#[derive(Clone, Copy)]
struct Comparison {
    relation: Relation,
    left: ValueId,
    right: ValueId,
}

/// What performs a system routine where a program calls it.
pub type Body = fn(&mut Site<'_, '_>);

/// A call of a system routine, which its [`Body`] performs with the
/// operations here, each on the call's operands and result.
pub struct Site<'s, 'a> {
    selector: &'s mut Selector<'a>,
    block: BlockId,
    result: Option<ValueId>,
    operands: &'s [ValueId],
}

impl std::fmt::Debug for Site<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Site")
            .field("result", &self.result)
            .field("operands", &self.operands)
            .finish_non_exhaustive()
    }
}

impl Site<'_, '_> {
    /// The values the program passes the routine.
    #[must_use]
    pub const fn operands(&self) -> &[ValueId] {
        self.operands
    }

    /// The number `operand` always is, where selection knows it.
    #[must_use]
    pub fn number(&self, operand: ValueId) -> Option<u32> {
        match self.selector.constant(operand) {
            Some(Literal::Number(number)) => Some(number),
            _ => None,
        }
    }

    /// The result is what is at the address the first operand gives.
    pub fn load(&mut self, width: Width) {
        self.perform(Operation::Load { width, offset: 0 });
    }

    /// Writes the second operand at the address the first gives.
    pub fn store(&mut self, width: Width) {
        self.perform(Operation::Store { width, offset: 0 });
    }

    pub fn literal(&mut self, literal: Literal) {
        self.perform(Operation::Constant(literal));
    }

    /// Returns once an interrupt is pending.
    pub fn wait_for_interrupt(&mut self) {
        self.perform(Operation::WaitForInterrupt);
    }

    /// Ends the program with the first operand as its status, where the
    /// target binds [`crate::Generated::stop`].
    pub fn exit(&mut self) {
        self.perform(Operation::Exit);
    }

    fn perform(&mut self, operation: Operation) {
        self.selector
            .emit(self.block, operation, self.result, self.operands);
    }
}

struct Selector<'a> {
    source: &'a Program,
    system: &'a [(&'static str, Body)],
    constants: Vec<Option<Literal>>,
    /// A conversion that changes no bit reads as the value it converts.
    forwarded: Vec<Option<ValueId>>,
    /// A conversion whose value an enclosing comparison already bounds.
    whole: Vec<bool>,
    branch_comparisons: Vec<Option<Comparison>>,
    values: usize,
    operands: Vec<VReg>,
    instructions: Pool<InstId, Inst>,
    blocks: Pool<BlockId, BlockDraft>,
    functions: Vec<registers::Function>,
    /// The locals of the function being selected.
    locals: FrameLayout,
    /// The words of stack arguments each function's caller reserves.
    room: Vec<usize>,
}

fn push_block(code: &mut registers::Code<Reg>, draft: &BlockDraft) {
    let specs: Vec<OperandSpec> = draft
        .constraints
        .iter()
        .map(|&constraint| spec(Role::Def, constraint))
        .collect();
    append(&mut code.block_param_specs, &specs);
    code.blocks.push(Block {
        owner: draft.owner,
        params: append(&mut code.block_params, &draft.params),
        instructions: append(&mut code.order, &draft.instructions),
        terminator: draft.terminator.expect("every block is terminated"),
    });
}

pub(crate) fn owner_of(function: FunctionId) -> Owner {
    Owner::at(function.index())
}

/// `source` must be one the target accepts, so `system` performs each
/// routine it calls.
pub(crate) fn select(source: &Program, system: &[(&'static str, Body)]) -> Selected {
    let mut selector = Selector {
        source,
        system,
        constants: constants(source),
        forwarded: vec![None; source.values_count()],
        whole: faun_machine::ir::conversions_taking_nothing(source),
        branch_comparisons: branch_comparisons(source),
        values: source.values_count(),
        operands: Vec::new(),
        instructions: Pool::default(),
        blocks: Pool::default(),
        functions: Vec::new(),
        locals: FrameLayout::default(),
        room: stack_argument_room(source, CALL_REGISTERS.len()),
    };
    for at in 0..source.functions().len() {
        selector.function(FunctionId::at(at));
    }
    selector.finish()
}

fn constants(source: &Program) -> Vec<Option<Literal>> {
    let mut constants = vec![None; source.values_count()];
    for (op, results) in operations(source) {
        constants[match results {
            [result] => result.index(),
            _ => continue,
        }] = match *op {
            Op::Constant { value } => Some(Literal::Number(
                u32::try_from(value).expect("an accepted constant fits a word"),
            )),
            Op::AddressOf(data) => {
                let span = source.datum(data);
                Some(Literal::Address {
                    section: match span.origin {
                        Origin::Data => Section::Data,
                        Origin::Globals => Section::Globals,
                    },
                    offset: span.start,
                })
            }
            _ => None,
        };
    }
    constants
}

fn operations(source: &Program) -> impl Iterator<Item = (&Op, &[ValueId])> {
    source
        .functions()
        .iter()
        .filter_map(faun_machine::ir::Function::body)
        .flat_map(|body| source.walk_within(body))
}

fn branch_comparisons(source: &Program) -> Vec<Option<Comparison>> {
    let uses = source.use_counts();
    let mut branched = vec![false; source.values_count()];
    for (op, _) in operations(source) {
        if let Op::If { condition, .. } = *op {
            branched[condition.index()] = uses[condition.index()] == 1;
        }
    }
    let mut comparisons = vec![None; source.values_count()];
    for (op, results) in operations(source) {
        if let (
            &Op::Compare {
                relation,
                left,
                right,
            },
            &[result],
        ) = (op, results)
            && branched[result.index()]
        {
            comparisons[result.index()] = Some(Comparison {
                relation,
                left,
                right,
            });
        }
    }
    comparisons
}

impl Selector<'_> {
    fn function(&mut self, id: FunctionId) {
        let source = self.source;
        let Some(body) = source.function(id).body() else {
            return;
        };
        let owner = owner_of(id);
        self.locals = FrameLayout::of(source, body);
        let params = source.values(source.region(body).params);
        let in_registers = params.len().min(CALL_REGISTERS.len());
        let entry = self.block(owner, &params[..in_registers]);
        self.blocks[entry].constraints = CALL_REGISTERS[..in_registers]
            .iter()
            .map(|&reg| Constraint::Fixed(reg))
            .collect();
        for (slot, &param) in params[in_registers..].iter().enumerate() {
            self.emit(
                entry,
                Operation::LoadIncoming(slot_number(slot)),
                Some(param),
                &[],
            );
        }
        self.functions.push(registers::Function {
            source: owner,
            entry,
        });
        self.region(body, entry, Flow::default());
    }

    fn block(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        self.blocks.push(BlockDraft {
            owner,
            params: params.iter().map(|param| VReg::at(param.index())).collect(),
            constraints: vec![Constraint::Any; params.len()],
            instructions: Vec::new(),
            terminator: None,
        })
    }

    fn fresh(&mut self) -> VReg {
        self.values += 1;
        VReg::at(self.values - 1)
    }

    fn resolve(&self, value: ValueId) -> ValueId {
        self.forwarded[value.index()].unwrap_or(value)
    }

    fn constant(&self, value: ValueId) -> Option<Literal> {
        self.constants[self.resolve(value).index()]
    }

    fn small(&self, value: ValueId) -> Option<u8> {
        match self.constant(value) {
            Some(Literal::Number(number)) => u8::try_from(number).ok(),
            _ => None,
        }
    }

    fn read(&mut self, block: BlockId, value: ValueId) -> VReg {
        let Some(literal) = self.constant(value) else {
            return VReg::at(self.resolve(value).index());
        };
        let copy = self.fresh();
        self.push(block, Operation::Constant(literal), Some(copy), &[]);
        copy
    }

    fn read_all(&mut self, block: BlockId, values: &[ValueId]) -> Vec<VReg> {
        values
            .iter()
            .map(|&value| self.read(block, value))
            .collect()
    }

    fn emit(
        &mut self,
        block: BlockId,
        operation: Operation,
        result: Option<ValueId>,
        operands: &[ValueId],
    ) {
        let operands = self.read_all(block, operands);
        let result = result.map(|result| VReg::at(result.index()));
        self.push(block, operation, result, &operands);
    }

    fn push(
        &mut self,
        block: BlockId,
        operation: Operation,
        result: Option<VReg>,
        operands: &[VReg],
    ) {
        let operands = append(&mut self.operands, operands);
        let inst = self.instructions.push(Inst {
            operation,
            result,
            operands,
        });
        self.blocks[block].instructions.push(inst);
    }

    fn terminate(&mut self, block: BlockId, terminator: Terminator) {
        let slot = &mut self.blocks[block].terminator;
        assert!(slot.is_none(), "a block is terminated once");
        *slot = Some(terminator);
    }

    fn jump(&mut self, block: BlockId, target: BlockId, values: &[ValueId]) {
        let args = self.read_all(block, values);
        let args = append(&mut self.operands, &args);
        self.terminate(block, Terminator::Jump { target, args });
    }

    fn region(&mut self, region: RegionId, mut block: BlockId, flow: Flow) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let join = self.block(self.blocks[block].owner, results);
                    let arms = Flow {
                        join: Some(join),
                        ..flow
                    };
                    let [then_block, else_block] = self.branch(block, condition);
                    self.region(then_region, then_block, arms);
                    self.region(else_region, else_block, arms);
                    block = join;
                }
                Op::Loop { initial, body } => {
                    let owner = self.blocks[block].owner;
                    let head = self.block(owner, source.values(source.region(body).params));
                    let exit = self.block(owner, results);
                    self.jump(block, head, source.values(initial));
                    let flow = Flow {
                        join: None,
                        repeat: Some(head),
                        exit: Some(exit),
                    };
                    self.region(body, head, flow);
                    block = exit;
                }
                ref op => self.operation(block, op, results),
            }
        }
        match source.region(region).terminator {
            Some(terminator) => self.leave(block, terminator, flow),
            None => self.terminate(block, Terminator::Halt),
        }
    }

    fn branch(&mut self, block: BlockId, condition: ValueId) -> [BlockId; 2] {
        let owner = self.blocks[block].owner;
        let targets = [self.block(owner, &[]), self.block(owner, &[])];
        if let Some(comparison) = self.branch_comparisons[condition.index()] {
            self.compare(block, comparison, condition);
        }
        let condition = self.read(block, condition);
        self.terminate(
            block,
            Terminator::Branch {
                condition,
                allowed: RegSet::of(&ALLOCATABLE),
                then_target: targets[0],
                then_args: Range::EMPTY,
                else_target: targets[1],
                else_args: Range::EMPTY,
            },
        );
        targets
    }

    #[expect(clippy::too_many_lines, reason = "one arm per operation")]
    fn operation(&mut self, block: BlockId, op: &Op, results: &[ValueId]) {
        match *op {
            Op::Constant { .. } | Op::AddressOf(_) => {}
            Op::Frame { .. } => {
                let offset = self.locals.offset(results[0]);
                self.emit(
                    block,
                    Operation::FrameAddress(offset),
                    Some(results[0]),
                    &[],
                );
            }
            Op::Binary { op, left, right } => self.binary(block, op, [left, right], results[0]),
            Op::Compare {
                relation,
                left,
                right,
            } => {
                if self.branch_comparisons[results[0].index()].is_none() {
                    let comparison = Comparison {
                        relation,
                        left,
                        right,
                    };
                    self.compare(block, comparison, results[0]);
                }
            }
            Op::Load { .. } | Op::Store { .. } => self.memory(block, op, results),
            Op::Shift {
                direction,
                value,
                by,
            } => {
                let by = u8::try_from(by).expect("a distance within a word");
                let shift = Operation::ShiftBy { direction, by };
                self.emit(block, shift, Some(results[0]), &[value]);
            }
            Op::Convert { value } => self.convert(block, value, results[0]),
            Op::Call { function, args, .. } => {
                self.call(block, function, self.source.values(args), results);
            }
            ref op => unreachable!("preparation and acceptance leave no {op:?}"),
        }
    }

    fn memory(&mut self, block: BlockId, op: &Op, results: &[ValueId]) {
        match *op {
            Op::Load {
                width,
                address,
                offset,
            } => {
                let offset = bytes(offset);
                let load = Operation::Load { width, offset };
                self.emit(block, load, results.first().copied(), &[address]);
            }
            Op::Store {
                width,
                address,
                offset,
                value,
            } => {
                let offset = bytes(offset);
                let store = Operation::Store { width, offset };
                self.emit(block, store, None, &[address, value]);
            }
            ref op => unreachable!("{op:?} does not reach memory"),
        }
    }

    fn convert(&mut self, block: BlockId, value: ValueId, result: ValueId) {
        let bits = |value: ValueId| self.source.class(value).bits(WORD_BITS);
        let kept = bits(result);
        let value = self.resolve(value);
        let constant = match self.constants[value.index()] {
            Some(Literal::Number(number)) => kept >= 32 || number >> kept == 0,
            _ => false,
        };
        if constant || bits(value) <= kept || self.whole[result.index()] {
            self.forwarded[result.index()] = Some(value);
            return;
        }
        let kept = u8::try_from(kept).expect("fewer bits than a word");
        self.emit(block, Operation::Narrow(kept), Some(result), &[value]);
    }

    fn compare(&mut self, block: BlockId, comparison: Comparison, result: ValueId) {
        let Comparison {
            relation,
            left,
            right,
        } = comparison;
        let (operation, operands) = match relation {
            Relation::Equal => match (self.small(left), self.small(right)) {
                (_, Some(number)) => (Operation::EqualNumber(number), vec![left]),
                (Some(number), None) => (Operation::EqualNumber(number), vec![right]),
                (None, None) => (Operation::Equal, vec![left, right]),
            },
            Relation::Less => self.small(right).map_or_else(
                || (Operation::Below, vec![left, right]),
                |number| (Operation::BelowNumber(number), vec![left]),
            ),
            Relation::FloatNotAbove(_) => unreachable!("this target compares no floats"),
        };
        self.emit(block, operation, Some(result), &operands);
    }

    fn binary(&mut self, block: BlockId, op: Binary, operands: [ValueId; 2], result: ValueId) {
        let [left, right] = operands;
        let number = |at: ValueId| self.small(at).map(i16::from);
        let simpler = match op {
            Binary::Add => number(right)
                .map(|number| (number, left))
                .or_else(|| number(left).map(|number| (number, right))),
            Binary::Sub => number(right).map(|number| (-number, left)),
            _ => None,
        };
        if let Some((number, value)) = simpler {
            self.emit(block, Operation::AddNumber(number), Some(result), &[value]);
            return;
        }
        let operation = match op {
            Binary::Add => Operation::Add,
            Binary::Sub => Operation::Subtract,
            Binary::Monus => Operation::Monus,
            Binary::Mul => Operation::Multiply,
            Binary::Div => Operation::Divide,
            Binary::Mod => Operation::Remainder,
            Binary::And => Operation::And,
            Binary::Or => Operation::Or,
            Binary::Xor => Operation::Xor,
            Binary::ShiftUp => Operation::ShiftUp,
            Binary::ShiftDown => Operation::ShiftDown,
            Binary::MulHigh => unreachable!("preparation expands a product's high half"),
        };
        self.emit(block, operation, Some(result), &operands);
    }

    fn call(
        &mut self,
        block: BlockId,
        function: FunctionId,
        args: &[ValueId],
        results: &[ValueId],
    ) {
        if let Some(symbol) = self.source.function(function).external() {
            let name = self.source.name(symbol);
            let &(_, body) = self
                .system
                .iter()
                .find(|&&(routine, _)| routine == name)
                .expect("acceptance rejects any other routine");
            body(&mut Site {
                selector: self,
                block,
                result: results.first().copied(),
                operands: args,
            });
            return;
        }
        let (registers, stacked) = args.split_at(args.len().min(CALL_REGISTERS.len()));
        for (slot, &arg) in stacked.iter().enumerate() {
            self.emit(
                block,
                Operation::StoreOutgoing(slot_number(slot)),
                None,
                &[arg],
            );
        }
        self.emit(
            block,
            Operation::Call(function),
            results.first().copied(),
            registers,
        );
        for (at, &result) in results.iter().enumerate().skip(1) {
            let operation = at
                .checked_sub(CALL_REGISTERS.len())
                .map_or(Operation::CallResult(at), |past| {
                    Operation::LoadOutgoing(slot_number(self.room[function.index()] + past))
                });
            self.emit(block, operation, Some(result), &[]);
        }
    }

    fn leave(&mut self, block: BlockId, terminator: SourceTerminator, flow: Flow) {
        let values = self.source.values(terminator.values);
        let target = match terminator.exit {
            Exit::Yield => flow.join,
            Exit::Continue => flow.repeat,
            Exit::Break => flow.exit,
            Exit::Return => return self.return_values(block, values),
            Exit::TailCall(function) => return self.tail_call(block, function, values),
        };
        let target = target.expect("validated IR leaves only what encloses it");
        self.jump(block, target, values);
    }

    fn return_values(&mut self, block: BlockId, values: &[ValueId]) {
        let owner = self.blocks[block].owner;
        let is_entry = owner == owner_of(self.source.entry());
        let registers: &'static [Reg] = if is_entry {
            &STATUS_REGISTER
        } else {
            &CALL_REGISTERS
        };
        let room = self.room[owner.index()];
        let (in_registers, stacked) = values.split_at(values.len().min(registers.len()));
        for (at, &value) in stacked.iter().enumerate() {
            let slot = slot_number(room + at);
            self.emit(block, Operation::StoreIncoming(slot), None, &[value]);
        }
        self.leave_with(block, in_registers, registers, None);
    }

    /// The arguments past the registers go where the caller's own came, in
    /// the room its caller reserved for any function it becomes.
    fn tail_call(&mut self, block: BlockId, function: FunctionId, args: &[ValueId]) {
        let (in_registers, stacked) = args.split_at(args.len().min(CALL_REGISTERS.len()));
        for (slot, &value) in stacked.iter().enumerate() {
            let slot = slot_number(slot);
            self.emit(block, Operation::StoreIncoming(slot), None, &[value]);
        }
        let becomes = Some(owner_of(function));
        self.leave_with(block, in_registers, &CALL_REGISTERS, becomes);
    }

    fn leave_with(
        &mut self,
        block: BlockId,
        in_registers: &[ValueId],
        registers: &'static [Reg],
        becomes: Option<Owner>,
    ) {
        let mut returned: Vec<VReg> = Vec::with_capacity(in_registers.len());
        for &value in in_registers {
            let mut read = self.read(block, value);
            // A value is in one register at a time.
            if returned.contains(&read) {
                let copy = self.fresh();
                self.push(block, Operation::Copy, Some(copy), &[read]);
                read = copy;
            }
            returned.push(read);
        }
        let values = append(&mut self.operands, &returned);
        self.terminate(
            block,
            Terminator::Return {
                values,
                registers,
                becomes,
            },
        );
    }

    fn finish(self) -> Selected {
        let mut specs = Vec::new();
        let instructions = self
            .instructions
            .iter()
            .map(|inst| allocator_inst(inst, &mut specs))
            .collect();
        let mut code = registers::Code {
            values: self.values,
            operands: self.operands,
            instructions,
            specs,
            order: Vec::new(),
            block_params: Vec::new(),
            block_param_specs: Vec::new(),
            blocks: Pool::default(),
            functions: self.functions,
            registers: ALLOCATABLE.to_vec(),
            copy_scratch: Some(crate::assembler::SCRATCH),
            deferred: Vec::with_capacity(self.blocks.len()),
            rounds: Vec::new(),
        };
        for draft in self.blocks {
            code.deferred.push(
                draft
                    .instructions
                    .iter()
                    .any(|&id| matches!(self.instructions[id].operation, Operation::Call(_))),
            );
            push_block(&mut code, &draft);
        }
        Selected {
            reads: reads(&code),
            instructions: self.instructions,
            code,
        }
    }
}

const fn bytes(offset: Offset) -> i32 {
    match offset {
        Offset::Bytes(bytes) => bytes,
        Offset::Words(words) => words * WORD_BYTES,
    }
}

fn slot_number(slot: usize) -> u32 {
    u32::try_from(slot).expect("a call passes fewer than four billion words")
}

fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}

fn spec(role: Role, constraint: Constraint<Reg>) -> OperandSpec {
    OperandSpec {
        role,
        timing: match role {
            Role::Def => Timing::Late,
            Role::Use => Timing::Early,
        },
        constraint,
        allowed: RegSet::of(&ALLOCATABLE),
    }
}

fn allocator_inst(inst: &Inst, specs: &mut Vec<OperandSpec>) -> registers::Inst {
    let start = specs.len();
    if inst.result.is_some() {
        specs.push(spec(Role::Def, inst.operation.result_constraint()));
    }
    specs.extend(
        (0..inst.operands.len()).map(|at| spec(Role::Use, inst.operation.operand_constraint(at))),
    );
    registers::Inst {
        operands: inst.operands,
        result: inst.result,
        specs: Range::of(start, specs.len() - start),
        scratch: inst.operation.scratch(),
        clobbers: inst.operation.clobbers(),
    }
}

fn reads(code: &registers::Code<Reg>) -> Vec<u32> {
    let mut reads = vec![0; code.values];
    for &operand in &code.operands {
        reads[operand.index()] += 1;
    }
    for block in &code.blocks {
        if let Terminator::Branch { condition, .. } = block.terminator {
            reads[condition.index()] += 1;
        }
    }
    reads
}
