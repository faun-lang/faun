//! Random programs must compute the same on their values as on the places
//! the allocation gives them. The allocated program runs the moves, stores
//! and edges in the order a target's lowering emits them.

use rustc_hash::FxHashMap as HashMap;

use super::*;
use crate::parallel_copy::{Move, plan, temporary};

#[test]
fn allocated_programs_compute_what_their_values_do() {
    for size in [3, 6, 12, 24, 48] {
        for seed in 0..1000 {
            let Program { code, ops } = program(seed, size);
            if let Err(error) = run_both(&code, &ops) {
                panic!("seed {seed} at size {size}: {error}\n{code:?}\n{ops:?}");
            }
        }
    }
}

fn run_both(code: &Code<Small>, ops: &[Op]) -> Result<(), String> {
    let (liveness, allocation) = allocate(code)?;
    for &function in &code.functions {
        let expected = run_values(code, ops, function)?;
        let mut machine = Machine {
            code,
            ops,
            liveness: &liveness,
            allocation: &allocation,
            registers: [None; 64],
            frame: HashMap::default(),
            trace: Vec::new(),
        };
        let found = machine.run(function)?;
        if found != expected {
            return Err(format!("allocated {found:?}, expected {expected:?}"));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Small(u8);

impl Register for Small {
    fn number(self) -> u8 {
        self.0
    }
}

static RETURNED: [Small; 2] = [Small(0), Small(1)];

const STEPS: usize = 10_000;

/// The `SplitMix64` generator.
struct Random(u64);

impl Random {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn below(&mut self, count: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(count).unwrap()).unwrap()
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    fn distinct(&mut self, values: &[VReg], most: usize) -> Vec<VReg> {
        let mut picked: Vec<_> = (0..most).map(|_| self.pick(values)).collect();
        picked.sort_unstable();
        picked.dedup();
        picked
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Constant(u64),
    Mix(u64),
    Increment,
    Below,
    Output,
}

fn compute(op: Op, args: &[u64]) -> u64 {
    match op {
        Op::Constant(constant) => constant,
        Op::Mix(seed) => args.iter().fold(seed, |mixed, &arg| {
            (mixed ^ arg)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .rotate_left(17)
        }),
        Op::Increment => args[0] + 1,
        Op::Below => u64::from(args[0] < args[1]),
        Op::Output => 0,
    }
}

#[derive(Clone, Copy, Default)]
struct Effects {
    scratch: RegSet,
    clobbers: RegSet,
    calls: Option<FunctionId>,
}

struct Program {
    code: Code<Small>,
    /// Indexed by instruction.
    ops: Vec<Op>,
}

fn program(seed: u64, size: usize) -> Program {
    let mut random = Random(seed);
    let registers = 2 + u8::try_from(random.below(3)).unwrap();
    let mut builder = Builder {
        code: Code {
            values: 0,
            operands: Vec::new(),
            instructions: Pool::default(),
            specs: Vec::new(),
            order: Vec::new(),
            block_params: Vec::new(),
            block_param_specs: Vec::new(),
            blocks: Pool::default(),
            functions: Vec::new(),
            registers: (0..registers).map(Small).collect(),
            copy_scratch: Some(Small(registers)),
            deferred: Vec::new(),
            rounds: Vec::new(),
        },
        ops: Vec::new(),
        blocks: Vec::new(),
        random,
        budget: 0,
        owner: FunctionId::at(0),
        call: None,
    };
    let functions = 1 + usize::from(builder.random.chance(30));
    if functions == 2 {
        let caller = builder.random.below(2);
        builder.call = Some([caller, 1 - caller].map(FunctionId::at));
    }
    for source in 0..functions {
        builder.budget = size;
        builder.function(FunctionId::at(source));
    }
    builder.finish()
}

struct Builder {
    code: Code<Small>,
    ops: Vec<Op>,
    /// Each block's instructions, laid out in `order` once all are built.
    blocks: Vec<Vec<InstId>>,
    random: Random,
    budget: usize,
    owner: FunctionId,
    /// The function that calls another, and that other.
    call: Option<[FunctionId; 2]>,
}

impl Builder {
    fn finish(self) -> Program {
        let Self {
            mut code,
            blocks,
            ops,
            ..
        } = self;
        for (at, instructions) in blocks.iter().enumerate() {
            code.blocks[BlockId::at(at)].instructions =
                Range::of(code.order.len(), instructions.len());
            code.order.extend(instructions);
        }
        Program { code, ops }
    }

    fn any(&self) -> OperandSpec<Small> {
        OperandSpec {
            role: Role::Use,
            timing: Timing::Early,
            constraint: Constraint::Any,
            allowed: RegSet::of(&self.code.registers),
        }
    }

    fn function(&mut self, source: FunctionId) {
        self.owner = source;
        let (entry, _) = self.block(0);
        self.code.functions.push(Function { source, entry });
        let mut available = vec![self.emit(entry, Op::Constant(1), &[], &[self.any()])];
        let end = self.statements(entry, &mut available, 0);
        let most = self.random.below(3);
        let values = self.random.distinct(&available, most);
        let values_range = self.args(&values);
        self.code.blocks[end].terminator = Terminator::Return {
            values: values_range,
            registers: &RETURNED[..values.len()],
            becomes: None,
        };
    }

    fn block(&mut self, params: usize) -> (BlockId, Vec<VReg>) {
        let start = self.code.block_params.len();
        let values: Vec<_> = (0..params).map(|_| self.value()).collect();
        self.code.block_params.extend(&values);
        let any = self.any();
        self.code
            .block_param_specs
            .extend(values.iter().map(|_| any));
        let id = self.code.blocks.push(Block {
            owner: self.owner,
            params: Range::of(start, params),
            instructions: Range::EMPTY,
            terminator: Terminator::Halt,
        });
        self.blocks.push(Vec::new());
        self.code.deferred.push(self.random.chance(20));
        let rounds = if self.random.chance(50) {
            Rounds::Many
        } else {
            Rounds::Few
        };
        self.code.rounds.push(rounds);
        (id, values)
    }

    fn value(&mut self) -> VReg {
        self.code.values += 1;
        VReg::at(self.code.values - 1)
    }

    fn args(&mut self, values: &[VReg]) -> Range {
        let start = self.code.operands.len();
        self.code.operands.extend(values);
        Range::of(start, values.len())
    }

    fn emit(
        &mut self,
        block: BlockId,
        op: Op,
        operands: &[VReg],
        specs: &[OperandSpec<Small>],
    ) -> VReg {
        let id = self.emit_with(block, op, operands, specs, Effects::default());
        self.code.instructions[id]
            .result
            .expect("an instruction with a result")
    }

    fn emit_with(
        &mut self,
        block: BlockId,
        op: Op,
        operands: &[VReg],
        specs: &[OperandSpec<Small>],
        effects: Effects,
    ) -> InstId {
        let result = (specs.len() > operands.len()).then(|| self.value());
        let spec_start = self.code.specs.len();
        self.code.specs.extend_from_slice(specs);
        let operands = self.args(operands);
        let id = self.code.instructions.push(Inst {
            operands,
            result,
            specs: Range::of(spec_start, specs.len()),
            scratch: effects.scratch,
            clobbers: effects.clobbers,
            calls: effects.calls,
        });
        self.ops.push(op);
        self.blocks[block.index()].push(id);
        id
    }

    /// Returns the block the statements end in.
    fn statements(
        &mut self,
        mut block: BlockId,
        available: &mut Vec<VReg>,
        depth: usize,
    ) -> BlockId {
        while self.budget > 0 && !self.random.chance(10) {
            self.budget -= 1;
            match self.random.below(6) {
                0 => {
                    let constant = Op::Constant(self.random.next() % 8);
                    available.push(self.emit(block, constant, &[], &[self.any()]));
                }
                1 => self.output(block, available),
                2 => self.call(block, available),
                3 if depth < 3 => block = self.diamond(block, available, depth),
                4 if depth < 3 => block = self.repeat(block, available, depth),
                _ => self.mix(block, available),
            }
        }
        block
    }

    fn mix(&mut self, block: BlockId, available: &mut Vec<VReg>) {
        let count = 1 + self.random.below(2);
        let operands: Vec<_> = (0..count).map(|_| self.random.pick(available)).collect();
        let mut specs = vec![self.any(); count + 1];
        let mut effects = Effects::default();
        // No target ties an operand of an instruction that has scratch, and
        // a tie may copy its operand, so a second operand needs a third
        // register.
        if count < self.code.registers.len() && self.random.chance(30) {
            specs[1].constraint = Constraint::Tied(0);
        } else if count + 1 < self.code.registers.len() && self.random.chance(20) {
            effects.scratch = RegSet::of(&[self.random.pick(&self.code.registers)]);
        }
        let op = Op::Mix(self.random.next());
        let id = self.emit_with(block, op, &operands, &specs, effects);
        available.extend(self.code.instructions[id].result);
    }

    fn output(&mut self, block: BlockId, available: &[VReg]) {
        let operands = self.random.distinct(available, 2);
        let mut specs = vec![self.any(); operands.len()];
        if operands.len() == 1 && self.random.chance(30) {
            specs[0].allowed = RegSet::of(&[self.random.pick(&self.code.registers)]);
        }
        self.emit_with(block, Op::Output, &operands, &specs, Effects::default());
    }

    /// The arguments and the result are in fixed registers, and the call
    /// overwrites all registers or all but the last.
    fn call(&mut self, block: BlockId, available: &mut Vec<VReg>) {
        let registers = self.code.registers.clone();
        let most = self.random.below(3);
        let operands = self.random.distinct(available, most);
        let fixed = |reg| OperandSpec {
            constraint: Constraint::Fixed(reg),
            ..self.any()
        };
        let specs: Vec<_> = std::iter::once(registers[0])
            .chain(registers[..operands.len()].iter().copied())
            .map(fixed)
            .collect();
        let kept = usize::from(self.random.chance(50));
        let clobbers = RegSet::of(&registers[..registers.len() - kept]);
        let effects = Effects {
            scratch: RegSet::EMPTY,
            clobbers,
            calls: (self.call.filter(|[caller, _]| *caller == self.owner))
                .map(|[_, called]| called),
        };
        let op = Op::Mix(self.random.next());
        let id = self.emit_with(block, op, &operands, &specs, effects);
        available.extend(self.code.instructions[id].result);
    }

    /// Branches to one arm and to another or straight to the join.
    fn diamond(&mut self, block: BlockId, available: &mut Vec<VReg>, depth: usize) -> BlockId {
        let tested = self.random.pick(available);
        let op = Op::Mix(self.random.next());
        let condition = self.emit(block, op, &[tested], &[self.any(), self.any()]);
        available.push(condition);
        let joining = self.random.below(3);
        let (join, joined) = self.block(joining);
        let then_target = self.arm(join, joined.len(), available, depth);
        let (else_target, else_args) = if self.random.chance(50) {
            let picked: Vec<_> = joined.iter().map(|_| self.random.pick(available)).collect();
            (join, self.args(&picked))
        } else {
            (self.arm(join, joined.len(), available, depth), Range::EMPTY)
        };
        self.code.blocks[block].terminator = Terminator::Branch {
            condition,
            allowed: RegSet::of(&self.code.registers),
            then_target,
            then_args: Range::EMPTY,
            else_target,
            else_args,
        };
        available.extend(joined);
        join
    }

    fn arm(&mut self, join: BlockId, passed: usize, available: &[VReg], depth: usize) -> BlockId {
        let (start, _) = self.block(0);
        let mut inner = available.to_vec();
        let end = self.statements(start, &mut inner, depth + 1);
        let picked: Vec<_> = (0..passed).map(|_| self.random.pick(&inner)).collect();
        let args = self.args(&picked);
        self.code.blocks[end].terminator = Terminator::Jump { target: join, args };
        start
    }

    /// A counted loop, at most three times round, carrying up to two values.
    fn repeat(&mut self, block: BlockId, available: &mut Vec<VReg>, depth: usize) -> BlockId {
        let limit = Op::Constant(self.random.next() % 4);
        let limit = self.emit(block, limit, &[], &[self.any()]);
        let start = self.emit(block, Op::Constant(0), &[], &[self.any()]);
        let mut entering = vec![start];
        entering.extend((0..self.random.below(3)).map(|_| self.random.pick(available)));
        let (head, carried) = self.block(entering.len());
        let args = self.args(&entering);
        self.code.blocks[block].terminator = Terminator::Jump { target: head, args };
        let condition = self.emit(head, Op::Below, &[carried[0], limit], &[self.any(); 3]);
        let (body, _) = self.block(0);
        let (exit, _) = self.block(0);
        self.code.blocks[head].terminator = Terminator::Branch {
            condition,
            allowed: RegSet::of(&self.code.registers),
            then_target: body,
            then_args: Range::EMPTY,
            else_target: exit,
            else_args: Range::EMPTY,
        };
        available.extend([limit, condition]);
        available.extend(&carried);
        let mut inner = available.clone();
        let end = self.statements(body, &mut inner, depth + 1);
        let next = self.emit(end, Op::Increment, &[carried[0]], &[self.any(); 2]);
        let mut back = vec![next];
        back.extend(carried[1..].iter().map(|_| self.random.pick(&inner)));
        let args = self.args(&back);
        self.code.blocks[end].terminator = Terminator::Jump { target: head, args };
        exit
    }
}

/// The values each instruction makes, each branch taken and what is
/// output and returned.
fn run_values(code: &Code<Small>, ops: &[Op], function: Function) -> Result<Vec<u64>, String> {
    let mut values = vec![None; code.values];
    let mut trace = Vec::new();
    let mut block = function.entry;
    for _ in 0..STEPS {
        run_instructions(code, ops, block, &mut values, &mut trace);
        let (target, args) = match code.blocks[block].terminator {
            Terminator::Jump { target, args } => (target, args),
            Terminator::Branch {
                condition,
                then_target,
                then_args,
                else_target,
                else_args,
                ..
            } => {
                let taken = values[condition.index()].expect("a condition") & 1 != 0;
                trace.push(u64::from(taken));
                [(else_target, else_args), (then_target, then_args)][usize::from(taken)]
            }
            Terminator::Return { values: read, .. } => {
                trace.extend(read_values(code, &values, read));
                return Ok(trace);
            }
            Terminator::Halt => return Ok(trace),
        };
        let passed = read_values(code, &values, args);
        let params = &code.block_params[code.blocks[target].params.range()];
        for (param, value) in params.iter().zip(passed) {
            values[param.index()] = Some(value);
        }
        block = target;
    }
    Err("the program runs too long".to_owned())
}

fn run_instructions(
    code: &Code<Small>,
    ops: &[Op],
    block: BlockId,
    values: &mut [Option<u64>],
    trace: &mut Vec<u64>,
) {
    for &id in &code.order[code.blocks[block].instructions.range()] {
        let inst = code.instructions[id];
        let args = read_values(code, values, inst.operands);
        if matches!(ops[id.index()], Op::Output) {
            trace.extend(&args);
        }
        if let Some(defined) = inst.result {
            let result = compute(ops[id.index()], &args);
            values[defined.index()] = Some(result);
            trace.push(result);
        }
    }
}

fn read_values(code: &Code<Small>, values: &[Option<u64>], range: Range) -> Vec<u64> {
    let read = |value: &VReg| values[value.index()].expect("a defined value");
    code.operands[range.range()].iter().map(read).collect()
}

struct Machine<'a> {
    code: &'a Code<Small>,
    ops: &'a [Op],
    liveness: &'a Liveness,
    allocation: &'a Allocation<Small>,
    registers: [Option<u64>; 64],
    frame: HashMap<u32, u64>,
    trace: Vec<u64>,
}

impl Machine<'_> {
    fn run(&mut self, function: Function) -> Result<Vec<u64>, String> {
        let mut block = function.entry;
        for _ in 0..STEPS {
            let layout = &self.liveness.blocks[block.index()];
            self.store(layout.entry)?;
            for points in &layout.instructions {
                self.instruction(points, function.source)?;
            }
            let moves = self.allocation.transitions_at(layout.terminator).to_vec();
            self.transitions(&moves, &[], function.source)?;
            let target = match self.code.blocks[block].terminator {
                Terminator::Jump { target, .. } => target,
                Terminator::Branch {
                    then_target,
                    else_target,
                    ..
                } => {
                    let condition =
                        self.allocation.conditions[block.index()].ok_or("no condition")?;
                    let taken = self.read(place(condition))? & 1 != 0;
                    self.trace.push(u64::from(taken));
                    [else_target, then_target][usize::from(taken)]
                }
                Terminator::Return {
                    values, registers, ..
                } => return self.returned(&registers[..values.len()]),
                Terminator::Halt => return Ok(std::mem::take(&mut self.trace)),
            };
            let edge = (self.allocation.edge_moves.iter())
                .find(|edge| edge.from == block && edge.target == target)
                .ok_or_else(|| {
                    format!("no moves from b{} to b{}", block.index(), target.index())
                })?;
            self.moves(&edge.moves)?;
            block = target;
        }
        Err("the allocated program runs too long".to_owned())
    }

    fn returned(&mut self, registers: &[Small]) -> Result<Vec<u64>, String> {
        for &reg in registers {
            let value = self.read(Place::Register(reg))?;
            self.trace.push(value);
        }
        Ok(std::mem::take(&mut self.trace))
    }

    fn instruction(&mut self, points: &InstPoints, owner: FunctionId) -> Result<(), String> {
        let inst = self.code.instructions[points.instruction];
        let operands: Vec<_> = inst
            .operands
            .range()
            .map(|at| {
                ParallelCopy::between(
                    place(self.allocation.sources[at]),
                    place(self.allocation.operands[at]),
                )
            })
            .collect();
        let early = self.allocation.transitions_at(points.early).to_vec();
        self.transitions(&early, &operands, owner)?;
        let (leaving, entering): (Vec<_>, Vec<_>) =
            (self.allocation.transitions_at(points.late).iter())
                .partition(|transition| matches!(transition.from, Location::Register(_)));
        self.transitions(&leaving, &[], owner)?;
        let args = (inst.operands.range())
            .map(|at| self.read(place(self.allocation.operands[at])))
            .collect::<Result<Vec<_>, _>>()?;
        let op = self.ops[points.instruction.index()];
        if matches!(op, Op::Output) {
            self.trace.extend(&args);
        }
        let mut overwritten = inst.clobbers.union(inst.scratch);
        if let Some(callee) = inst.calls {
            overwritten.0 &= self.call(callee)?.0;
        }
        for (number, register) in self.registers.iter_mut().enumerate() {
            if overwritten.0 & (1 << number) != 0 {
                *register = None;
            }
        }
        if let Some(location) = self.allocation.results[points.instruction.index()] {
            let result = compute(op, &args);
            self.write(place(location), result);
            self.trace.push(result);
        }
        self.transitions(&entering, &[], owner)?;
        self.store(points.late)
    }

    /// The registers a call of `callee` writes as it runs.
    fn call(&self, callee: FunctionId) -> Result<RegSet, String> {
        let function = (self.code.functions.iter())
            .find(|function| function.source == callee)
            .ok_or("no such function")?;
        let mut machine = Machine {
            registers: [None; 64],
            frame: HashMap::default(),
            trace: Vec::new(),
            ..*self
        };
        machine.run(*function)?;
        let written = |&reg: &Small| machine.registers[usize::from(reg.0)].is_some();
        let written: Vec<_> = (self.code.registers.iter().copied())
            .filter(written)
            .collect();
        Ok(RegSet::of(&written))
    }

    fn store(&mut self, point: Point) -> Result<(), String> {
        let stores: Vec<_> = self.allocation.stores_at(point).collect();
        for (reg, SpillSlot(slot)) in stores {
            let value = self.read(Place::Register(reg))?;
            self.write(Place::Frame(FrameSlot::at(slot)), value);
        }
        Ok(())
    }

    /// Plans the moves as the shared lowering does.
    fn transitions(
        &mut self,
        transitions: &[Transition<Small>],
        operands: &[ParallelCopy<Small>],
        owner: FunctionId,
    ) -> Result<(), String> {
        let mut copies: Vec<_> = (transitions.iter())
            .map(|transition| ParallelCopy::between(place(transition.from), place(transition.to)))
            .collect();
        for &copy in operands {
            if !copies.contains(&copy) {
                copies.push(copy);
            }
        }
        let temporary = match temporary(&copies, self.code.copy_scratch) {
            Place::Frame(_) if self.allocation.spill_slots[owner.index()] == 0 => None,
            temporary => Some(temporary),
        };
        let plan = plan(&copies, temporary).map_err(|error| format!("{error:?}"))?;
        self.moves(plan.moves())
    }

    fn moves(&mut self, moves: &[Move<Small>]) -> Result<(), String> {
        for movement in moves {
            let CopySource::Place(source) = movement.source();
            let value = self.read(source)?;
            self.write(movement.destination(), value);
        }
        Ok(())
    }

    fn read(&self, from: Place<Small>) -> Result<u64, String> {
        match from {
            Place::Register(reg) => self.registers[usize::from(reg.0)],
            Place::Frame(slot) => self.frame.get(&slot.number()).copied(),
        }
        .ok_or_else(|| format!("{from:?} is read before it is written"))
    }

    fn write(&mut self, to: Place<Small>, value: u64) {
        match to {
            Place::Register(reg) => self.registers[usize::from(reg.0)] = Some(value),
            Place::Frame(slot) => {
                self.frame.insert(slot.number(), value);
            }
        }
    }
}
