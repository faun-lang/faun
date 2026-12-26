//! One selector for the targets with a register file: it flattens machine
//! IR's regions into blocks and edges and selects an instruction for each
//! operation. A target says what differs through [`Machine`]: its registers,
//! its calling convention, the calls it makes outside the program and how it
//! forms an address.

use barb::index::{Pool, Range};
use faun_machine::ir::natural::Run;
use faun_machine::ir::{
    Binary, Class, Direction, Exit, FrameLayout, FunctionId, Line, Offset, Op as SourceOp,
    Primitive, Program, RegionId, Relation, Slot, Terminator as SourceTerminator, ValueFacts,
    ValueId, Width, float_reads, word_rotates as rotates,
};

use super::addresses::linear_step;
use super::arguments::{Passed, parameters};
use super::in_turn::Asked;
use super::{BlockDraft, Callee, Draft, Function, Immediate, Inst, Lends, Opcode, append, rounds};
use crate::FunctionId as Owner;
use crate::registers::{
    self, Block, BlockId, Constraint, InstId, OperandSpec, Rounds, Terminator, VReg,
};
use crate::{RegSet, Register};

/// What a target tells the selector of itself.
pub trait Machine: Sized {
    type Reg: Register;
    /// The opcodes only this target selects.
    type Extra: Copy + Eq + core::fmt::Debug;

    /// Starts each error the selector reports.
    const NAME: &'static str;
    const WORD_BITS: u16;
    /// Where a call's arguments travel: the vector registers for those read
    /// as floats, the last first, and then the general ones in order.
    const ARG_REGISTERS: &'static [Self::Reg];
    /// How many of those are vector registers.
    const VECTOR_ARGUMENTS: usize;
    const RESULT_REGISTERS: &'static [Self::Reg];
    /// Where the program's entry returns its exit status.
    const EXIT_REGISTER: &'static [Self::Reg];
    const GPRS: RegSet;
    const SCALARS: RegSet;
    /// Whether an indexed memory operand can also hold a byte displacement.
    const INDEX_DISPLACEMENT: bool = false;
    /// Whether a base-only memory operand can also hold a byte displacement.
    const BASE_DISPLACEMENT: bool = Self::INDEX_DISPLACEMENT;
    const SCALED_ADD: Option<Self::Extra> = None;

    /// Width of the register a system routine loads a value into.
    #[must_use]
    fn routine_load_bits(width: Width) -> u16 {
        width.bytes(Self::WORD_BITS) * 8
    }

    /// Where the operands of a call travel, the first `floats` of them in
    /// vector registers.
    #[must_use]
    fn argument_registers(floats: usize) -> &'static [Self::Reg] {
        &Self::ARG_REGISTERS[Self::VECTOR_ARGUMENTS - floats..]
    }

    /// Where operand `at` of a call with this immediate travels.
    #[must_use]
    fn argument_register(call: Immediate, at: usize) -> Option<Self::Reg> {
        let registers = Self::argument_registers(call.float_arguments());
        registers.get(at).copied()
    }

    /// Selects a call of the routine `name`, which the program does not
    /// define, at the end of `block`, and returns the block selection goes
    /// on in: `block`, or one the routine ends in where it branches.
    ///
    /// # Errors
    /// Where the target has no instruction for the routine.
    fn external(
        selector: &mut Selector<'_, Self>,
        block: BlockId,
        name: &str,
        result: Option<ValueId>,
        args: &[ValueId],
    ) -> Result<BlockId, String>;

    /// The base register and offset a load or store reads `base` and
    /// `offset` as, `indexed` where it adds an index register too.
    fn memory_base(
        selector: &mut Selector<'_, Self>,
        base: ValueId,
        offset: Offset,
        indexed: bool,
    ) -> (VReg, Offset) {
        let _ = indexed;
        (selector.vreg(base), offset)
    }

    /// Select a packed map through its store, or keep the word operations.
    fn byte_map(_s: &mut Selector<'_, Self>, _block: BlockId, _id: usize) -> bool {
        false
    }

    /// Called as each value is defined, by an instruction or as a block's
    /// parameter.
    fn defined(&mut self, value: VReg, block: BlockId, by: Option<InstId>) {
        let _ = (value, block, by);
    }

    /// Called once every block is selected, before edges are threaded, which
    /// renumbers the blocks, and constants rematerialized.
    fn drafted(selector: &mut Selector<'_, Self>) {
        let _ = selector;
    }

    /// Called once constants are rematerialized, each written in the block
    /// that reads it and a lone reader's just before it.
    fn rematerialized(draft: &mut Draft<Self::Extra, Self::Reg>) {
        let _ = draft;
    }
}

/// What [`select`] returns: the selected program, and the target with
/// whatever it noted of the program on the way.
#[derive(Debug)]
pub struct Selection<M: Machine> {
    pub selected: Selected<M::Extra, M::Reg>,
    pub machine: M,
    /// What selection proved about the values of the program.
    pub facts: ValueFacts,
}

#[derive(Debug)]
pub struct Selector<'a, M: Machine> {
    pub source: &'a Program,
    pub machine: M,
    pub draft: Draft<M::Extra, M::Reg>,
    /// The block before the outermost loop each block is in, by block.
    pub preheaders: Vec<Option<BlockId>>,
    /// The block before the innermost loop each block is in, by block.
    pub loop_preheaders: Vec<Option<BlockId>>,
    /// How often each value of the program is read.
    pub(super) uses: Vec<usize>,
    indexed: Indexed,
    rotates: rotates::Plan,
    /// An entry is true where an enclosing comparison has already bounded
    /// the conversion.
    facts: ValueFacts,
    /// A conversion that changes no bit reads as the value it converts, so
    /// nothing is emitted for it.
    forwarded: Vec<Option<ValueId>>,
    passed_to_blocks: Vec<bool>,
    /// The locals of the function being selected.
    locals: FrameLayout,
    /// Whether each value is read as a float.
    float_reads: Vec<bool>,
    /// The words of stack arguments each function's caller reserves.
    room: Vec<usize>,
}

/// The IR compares values stored at different widths as numbers, and the
/// narrower one is zero above its width; at the narrower width, only the
/// low bits of the wider would be compared.
fn compared_bits(widths: &[u16], left: ValueId, right: ValueId) -> u16 {
    widths[left.index()].max(widths[right.index()])
}

#[must_use]
pub fn vreg(value: ValueId) -> VReg {
    VReg::at(value.index())
}

#[must_use]
pub fn owner_of(id: FunctionId) -> Owner {
    Owner::at(id.index())
}

#[must_use]
pub fn source_function(owner: Owner) -> FunctionId {
    FunctionId::at(owner.index())
}

#[derive(Debug)]
pub struct Selected<X, R: 'static> {
    pub widths: Vec<u16>,
    pub operands: Vec<VReg>,
    pub instructions: Pool<InstId, Inst<X>>,
    pub order: Vec<InstId>,
    pub block_params: Vec<VReg>,
    pub block_param_specs: Vec<OperandSpec<R>>,
    pub blocks: Pool<BlockId, Block<R>>,
    /// This list is indexed by block.
    pub rounds: Vec<Rounds>,
    /// The block before the innermost loop each block is in, by block. A
    /// block past its end is in none.
    pub loop_preheaders: Vec<Option<BlockId>>,
    pub functions: Vec<Function>,
}

impl<X: Copy + Eq, R> Selected<X, R> {
    /// Describe the selected blocks to the allocator. The target supplies
    /// its register bank and the constraints on each instruction.
    #[must_use]
    pub fn allocation_code(
        &self,
        registers: Vec<R>,
        copy_scratch: R,
        allocator_inst: impl Fn(&Inst<X>, &mut Vec<OperandSpec<R>>) -> registers::Inst,
    ) -> registers::Code<R>
    where
        R: Register,
    {
        let mut specs = Vec::new();
        let instructions = self
            .instructions
            .iter()
            .map(|inst| allocator_inst(inst, &mut specs))
            .collect();
        let functions = self
            .functions
            .iter()
            .map(|function| registers::Function {
                source: function.source,
                entry: function.entry,
            })
            .collect();
        let mut code = registers::Code {
            values: self.widths.len(),
            operands: self.operands.clone(),
            instructions,
            specs,
            order: self.order.clone(),
            block_params: self.block_params.clone(),
            block_param_specs: self.block_param_specs.clone(),
            blocks: self.blocks.clone(),
            functions,
            registers,
            copy_scratch,
            deferred: Vec::new(),
            rounds: self.rounds.clone(),
        };
        code.defer_calls(|id| {
            let inst = self.instructions[id];
            matches!(
                (inst.opcode, inst.immediate),
                (Opcode::Call, Immediate::Function(_))
            )
        });
        code.reserve_call_results(|id| self.instructions[id].opcode == Opcode::CallResult);
        code
    }
}

#[derive(Clone, Copy, Default)]
struct Flow {
    join: Option<BlockId>,
    repeat: Option<BlockId>,
    exit: Option<BlockId>,
    /// The block before the outermost loop this is in.
    preheader: Option<BlockId>,
    /// The block before the innermost loop this is in.
    loop_preheader: Option<BlockId>,
}

/// Loads and stores add these address sums themselves, so none is computed.
///
/// An address scales its index by 1, 2, 4 or 8 before it adds it.
#[derive(Debug)]
struct Indexed {
    addresses: rustc_hash::FxHashMap<ValueId, AddressParts>,
    scaled_adds: rustc_hash::FxHashMap<ValueId, ScaledSum>,
    absorbed: rustc_hash::FxHashSet<ValueId>,
}

/// A sum of `base`, `index` shifted up by `scale`, and `plus`.
#[derive(Clone, Copy, Debug)]
struct ScaledSum {
    base: ValueId,
    index: ValueId,
    scale: u8,
    plus: i32,
}

impl ScaledSum {
    /// The sum of `base` and `scaled`, a shift or a constant and a shift,
    /// and the values it computes itself, which nothing else reads.
    fn of(
        read: &Reads<'_>,
        uses: &[usize],
        base: ValueId,
        scaled: ValueId,
    ) -> Option<(Self, [ValueId; 2])> {
        let (shift, plus) = read
            .steps(scaled)
            .into_iter()
            .flatten()
            .find(|&(shift, _)| read.shifted(shift).is_some())
            .unwrap_or((scaled, 0));
        let (index, scale @ 1..=3) = read.shifted(shift)? else {
            return None;
        };
        let absorbed = [scaled, shift];
        (absorbed.iter().all(|value| uses[value.index()] == 1) && read.constant(base).is_none())
            .then_some((
                Self {
                    base,
                    index,
                    scale,
                    plus,
                },
                absorbed,
            ))
    }
}

#[derive(Clone, Copy, Debug)]
struct AddressParts {
    base: ValueId,
    index: Option<ValueId>,
    scale: u8,
    displacement: i32,
}

#[derive(Clone, Copy, Debug)]
struct SummedAddress {
    address: ValueId,
    sum: ValueId,
    left: ValueId,
    right: ValueId,
    displacement: i32,
}

/// A sum whose second part is a small step from `index`.
struct Displaced {
    base: ValueId,
    index: ValueId,
    displacement: i32,
    /// The step, and its conversion to a word.
    absorbed: [ValueId; 2],
}

struct Reads<'a> {
    candidates: rotates::Candidates<'a>,
    sums: Vec<(ValueId, ValueId, ValueId)>,
    addresses: rustc_hash::FxHashMap<ValueId, Vec<Offset>>,
    passed: Vec<bool>,
}

impl Indexed {
    fn of<M: Machine>(source: &Program, read: &Reads<'_>, uses: &[usize]) -> Self {
        let mut found = Self {
            addresses: rustc_hash::FxHashMap::default(),
            scaled_adds: rustc_hash::FxHashMap::default(),
            absorbed: rustc_hash::FxHashSet::default(),
        };
        let sums = found.sums::<M>(source, read, uses);
        found.fold_addresses(read, uses, sums);
        if M::SCALED_ADD.is_some() {
            found.find_scaled_adds(read, uses);
        }
        found
    }

    fn fold_addresses(&mut self, read: &Reads<'_>, uses: &[usize], sums: Vec<SummedAddress>) {
        // A shift is folded only if every sum that reads it scales it in an
        // address. Otherwise it is computed anyway, and the address adds it
        // unscaled.
        let scaled = Self::scaled(read, &sums);
        let folded = |value: ValueId| scaled.get(&value) == Some(&uses[value.index()]);
        for SummedAddress {
            address,
            sum,
            left,
            right,
            displacement,
        } in sums
        {
            let (base, shift) = if folded(right) {
                (left, Some(right))
            } else if folded(left) {
                (right, Some(left))
            } else {
                (left, None)
            };
            let (index, scale) = shift.map_or((right, 0), |shift| {
                read.shifted(shift).expect("a scaled shift")
            });
            self.addresses.insert(
                address,
                AddressParts {
                    base,
                    index: Some(index),
                    scale,
                    displacement,
                },
            );
            self.absorbed.extend([sum, address]);
            self.absorbed.extend(shift);
        }
    }

    fn find_scaled_adds(&mut self, read: &Reads<'_>, uses: &[usize]) {
        for &(sum, left, right) in &read.sums {
            if self.absorbed.contains(&sum) {
                continue;
            }
            let found = [(left, right), (right, left)]
                .into_iter()
                .find_map(|(base, scaled)| ScaledSum::of(read, uses, base, scaled));
            if let Some((scaled, absorbed)) = found {
                self.absorbed.extend(absorbed);
                self.scaled_adds.insert(sum, scaled);
            }
        }
    }

    fn scaled(read: &Reads<'_>, sums: &[SummedAddress]) -> rustc_hash::FxHashMap<ValueId, usize> {
        let shift = |left: ValueId, right: ValueId| {
            [right, left]
                .into_iter()
                .find(|value| read.shifted(*value).is_some())
        };
        let mut scaled = rustc_hash::FxHashMap::<ValueId, usize>::default();
        for summed in sums {
            if let Some(value) = shift(summed.left, summed.right) {
                *scaled.entry(value).or_default() += 1;
            }
        }
        scaled
    }

    fn sums<M: Machine>(
        &mut self,
        source: &Program,
        read: &Reads<'_>,
        uses: &[usize],
    ) -> Vec<SummedAddress> {
        let once = |value: ValueId| uses[value.index()] == 1;
        // Each load or store computes a shared address itself, as long as
        // nothing else reads it.
        let mut sums = Vec::new();
        for (&address, offsets) in &read.addresses {
            if uses[address.index()] != offsets.len() {
                continue;
            }
            let Some(sum) = read.converted(address) else {
                continue;
            };
            let Some((mut left, mut right)) = read.sum(sum).filter(|_| once(sum)) else {
                continue;
            };
            if M::BASE_DISPLACEMENT
                && source.class(sum) == Class::Word
                && let Some((base, displacement)) =
                    read.base_and_displacement([left, right], offsets, M::WORD_BITS)
            {
                let base = self.address_operand(source, read, uses, base);
                self.fold_offset(address, sum, base, displacement);
                continue;
            }
            let mut displacement = 0;
            if M::INDEX_DISPLACEMENT
                && let Some(displaced) =
                    read.displaced(source, [left, right], offsets, uses, M::WORD_BITS)
            {
                self.absorbed.extend(displaced.absorbed);
                (left, right, displacement) =
                    (displaced.base, displaced.index, displaced.displacement);
            }
            sums.push(SummedAddress {
                address,
                sum,
                left: self.address_operand(source, read, uses, left),
                right: self.address_operand(source, read, uses, right),
                displacement,
            });
        }
        sums
    }

    fn fold_offset(&mut self, address: ValueId, sum: ValueId, base: ValueId, displacement: i32) {
        self.addresses.insert(
            address,
            AddressParts {
                base,
                index: None,
                scale: 0,
                displacement,
            },
        );
        self.absorbed.extend([sum, address]);
    }

    fn address_operand(
        &mut self,
        source: &Program,
        read: &Reads<'_>,
        uses: &[usize],
        value: ValueId,
    ) -> ValueId {
        let Some(inner) = read.converted(value) else {
            return value;
        };
        if !Self::is_free_conversion(source, value, inner) {
            return value;
        }
        if uses[value.index()] == 1 {
            self.absorbed.insert(value);
        }
        inner
    }

    fn address(&self, address: ValueId) -> AddressParts {
        self.addresses
            .get(&address)
            .copied()
            .unwrap_or(AddressParts {
                base: address,
                index: None,
                scale: 0,
                displacement: 0,
            })
    }

    /// When the word is added to, the address can be read in its place. A
    /// conversion of its own would need its own register, copied from the
    /// address's register wherever the address stays live.
    fn is_free_conversion(source: &Program, value: ValueId, inner: ValueId) -> bool {
        source.class(value) == Class::Word && source.class(inner) == Class::Address
    }
}

impl<'a> Reads<'a> {
    fn collect(source: &'a Program, widths: &mut [u16]) -> Self {
        let mut read = Self {
            candidates: rotates::Candidates::new(source),
            sums: Vec::new(),
            addresses: rustc_hash::FxHashMap::default(),
            passed: vec![false; source.values_count()],
        };
        for function in source.functions() {
            let Some(body) = function.body() else {
                continue;
            };
            read.exit(source, body);
            for (op, results) in source.walk_within(body) {
                read.record(source, widths, op, results);
            }
        }
        read
    }

    fn record(
        &mut self,
        source: &Program,
        widths: &mut [u16],
        op: &'a SourceOp,
        results: &[ValueId],
    ) {
        self.candidates.record(op, results);
        match *op {
            SourceOp::If {
                then_region,
                else_region,
                ..
            } => {
                self.exit(source, then_region);
                self.exit(source, else_region);
            }
            SourceOp::Loop { initial, body } => {
                self.mark(source.values(initial));
                self.exit(source, body);
            }
            SourceOp::Constant { value } => {
                // Compare at the narrow width when the constant fits.
                let bits = u16::try_from(value.bit_width()).expect("a word's bits fit sixteen");
                let width = &mut widths[results[0].index()];
                *width = (*width).min(bits);
            }
            SourceOp::Binary {
                op: Binary::Add,
                left,
                right,
            } => self.sums.push((results[0], left, right)),
            SourceOp::Load {
                address, offset, ..
            }
            | SourceOp::Store {
                address, offset, ..
            } => self.addresses.entry(address).or_default().push(offset),
            _ => {}
        }
    }

    fn exit(&mut self, source: &Program, region: RegionId) {
        if let Some(terminator) = source.region(region).terminator
            && terminator.exit != Exit::Return
        {
            self.mark(source.values(terminator.values));
        }
    }

    // A block parameter is stored at its declared width. A conversion that
    // narrows a value passed to a block must preserve that storage width.
    fn mark(&mut self, values: &[ValueId]) {
        for value in values {
            self.passed[value.index()] = true;
        }
    }

    fn constant(&self, id: ValueId) -> Option<i32> {
        let SourceOp::Constant { value } = *self.candidates.definition(id)? else {
            return None;
        };
        i8::try_from(value.cast_signed()).ok().map(i32::from)
    }

    fn shifted(&self, id: ValueId) -> Option<(ValueId, u8)> {
        let SourceOp::Shift {
            direction: Direction::Up,
            value,
            by: by @ 0..=3,
        } = *self.candidates.definition(id)?
        else {
            return None;
        };
        Some((value, u8::try_from(by).ok()?))
    }

    fn sum(&self, id: ValueId) -> Option<(ValueId, ValueId)> {
        let SourceOp::Binary {
            op: Binary::Add,
            left,
            right,
        } = *self.candidates.definition(id)?
        else {
            return None;
        };
        Some((left, right))
    }

    fn converted(&self, id: ValueId) -> Option<ValueId> {
        let SourceOp::Convert { value } = *self.candidates.definition(id)? else {
            return None;
        };
        Some(value)
    }

    fn base_and_displacement(
        &self,
        [left, right]: [ValueId; 2],
        offsets: &[Offset],
        word: u16,
    ) -> Option<(ValueId, i32)> {
        [(left, right), (right, left)].into_iter().find_map(|(base, constant)| {
            let bytes = self.constant(constant)?;
            offsets.iter().all(|&offset| {
                matches!(displaced_offset(offset, bytes, word), Some(Offset::Bytes(offset)) if i8::try_from(offset).is_ok())
            }).then_some((base, bytes))
        })
    }

    /// Each way `id` is a small number of bytes past or before another value.
    fn steps(&self, id: ValueId) -> [Option<(ValueId, i32)>; 2] {
        let past = |index, constant| Some((index, self.constant(constant)?));
        match self.candidates.definition(id) {
            Some(&SourceOp::Binary {
                op: Binary::Add,
                left,
                right,
            }) => [past(left, right), past(right, left)],
            Some(&SourceOp::Binary {
                op: Binary::Sub,
                left,
                right,
            }) => [
                past(left, right).map(|(index, bytes)| (index, -bytes)),
                None,
            ],
            _ => [None, None],
        }
    }

    /// Absorb a step that only feeds this address, whether taken in a word or
    /// in a number that holds every value it can come to. Each memory
    /// operand can grow by at most one byte, and the removed step saves at
    /// least three even if the constant is already in a register.
    fn displaced(
        &self,
        source: &Program,
        [left, right]: [ValueId; 2],
        offsets: &[Offset],
        uses: &[usize],
        word: u16,
    ) -> Option<Displaced> {
        if offsets.len() > 3 {
            return None;
        }
        [(left, right), (right, left)]
            .into_iter()
            .filter(|&(_, extra)| source.class(extra) == Class::Word)
            .find_map(|(base, extra)| {
                let step = self
                    .converted(extra)
                    .filter(|&step| is_number(source.class(step)))
                    .unwrap_or(extra);
                if [extra, step].iter().any(|value| uses[value.index()] != 1) {
                    return None;
                }
                let (index, displacement) =
                    self.steps(step)
                        .into_iter()
                        .flatten()
                        .find(|&(index, bytes)| {
                            let exact = source.class(step) == Class::Word
                                || linear_step(source, index, bytes, source.class(step).bits(word));
                            exact
                                && offsets.iter().all(|&offset| {
                                    let displaced = displaced_offset(offset, bytes, word);
                                    matches!(displaced, Some(Offset::Bytes(offset)) if i8::try_from(offset).is_ok())
                                })
                        })?;
                Some(Displaced {
                    base,
                    index,
                    displacement,
                    absorbed: [extra, step],
                })
            })
    }
}

const fn is_number(class: Class) -> bool {
    matches!(class, Class::Bounded(_) | Class::Word)
}

fn displaced_offset(offset: Offset, displacement: i32, word: u16) -> Option<Offset> {
    if displacement == 0 {
        return Some(offset);
    }
    let bytes = match offset {
        Offset::Bytes(bytes) => bytes,
        Offset::Words(words) => words.checked_mul(i32::from(word / 8))?,
    };
    Some(Offset::Bytes(bytes.checked_add(displacement)?))
}

/// Selects every function of `source` for the machine `M`.
///
/// # Errors
/// Where `source` holds what legalization should have removed, or calls a
/// routine the target has no instruction for.
pub fn select<M: Machine>(source: &Program, machine: M) -> Result<Selection<M>, String> {
    let mut selector = Selector::new(source, machine)?;
    let entry = source.entry();
    let rest = (0..source.functions().len())
        .map(FunctionId::at)
        .filter(|&id| id != entry);
    for source_id in std::iter::once(entry).chain(rest) {
        let function = source.function(source_id);
        let Some(body) = function.body() else {
            continue;
        };
        let params = source.values(source.region(body).params);
        let first = if source_id == entry {
            selector.block(owner_of(source_id), &[])
        } else {
            selector.function_entry(source_id, params)?
        };
        let result_registers = if source_id == entry {
            M::EXIT_REGISTER
        } else {
            M::RESULT_REGISTERS
        };
        selector.locals = FrameLayout::of(source, body);
        selector.draft.functions.push(Function {
            source: owner_of(source_id),
            entry: first,
            stack_params: selector.passed(source_id, params).stacked.len(),
            stack_results: (function.returns.classes().len())
                .saturating_sub(result_registers.len()),
            locals: selector.locals.bytes(),
        });
        selector.region(owner_of(source_id), body, first, Flow::default())?;
    }
    selector.finish()
}

impl<'a, M: Machine> Selector<'a, M> {
    fn memory_address(&self, address: ValueId, offset: Offset) -> (AddressParts, Offset) {
        let parts = self.indexed.address(address);
        let offset = displaced_offset(offset, parts.displacement, M::WORD_BITS)
            .expect("the indexed address fits every reader's displacement");
        (parts, offset)
    }

    /// The bits each value takes, where none is arbitrary-precision.
    fn widths(source: &Program) -> Result<Vec<u16>, String> {
        (0..source.values_count())
            .map(|at| match source.class(ValueId::at(at)) {
                Class::Natural => Err(format!(
                    "{} selection received an arbitrary-precision value",
                    M::NAME
                )),
                class => Ok(class.bits(M::WORD_BITS)),
            })
            .collect()
    }

    fn new(source: &'a Program, machine: M) -> Result<Self, String> {
        let mut widths = Self::widths(source)?;
        let uses = source.use_counts();
        let (indexed, rotates, passed_to_blocks) = {
            let read = Reads::collect(source, &mut widths);
            let indexed = Indexed::of::<M>(source, &read, &uses);
            (
                indexed,
                read.candidates.plan(M::WORD_BITS, uses.clone()),
                read.passed,
            )
        };
        let float_reads = float_reads(source);
        let stacked = |function| {
            let params = parameters(source, function);
            let passed = Passed::new::<M>(source, &float_reads, function, params);
            passed.stacked.len()
        };
        Ok(Self {
            room: super::stack_argument_room(source, stacked),
            float_reads,
            source,
            machine,
            draft: Draft::new(widths),
            preheaders: Vec::new(),
            loop_preheaders: Vec::new(),
            uses,
            indexed,
            facts: ValueFacts::of(source),
            forwarded: vec![None; source.values_count()],
            passed_to_blocks,
            locals: FrameLayout::default(),
            rotates,
        })
    }
}

impl<M: Machine> Selector<'_, M> {
    /// How `args` are passed to `function`.
    fn passed(&self, function: FunctionId, args: &[ValueId]) -> Passed {
        Passed::new::<M>(self.source, &self.float_reads, function, args)
    }

    fn function_entry(
        &mut self,
        function: FunctionId,
        params: &[ValueId],
    ) -> Result<BlockId, String> {
        let passed = self.passed(function, params);
        let block = self.block(owner_of(function), &passed.registers);
        let specs = &mut self.draft.blocks[block].param_specs;
        for (spec, &reg) in specs.iter_mut().zip(M::argument_registers(passed.floats)) {
            spec.constraint = Constraint::Fixed(reg);
        }
        for (slot, &value) in passed.stacked.iter().enumerate() {
            self.emit(
                block,
                Opcode::LoadIncoming,
                Some(value),
                &[],
                stack_slot::<M>(slot)?,
            );
        }
        Ok(block)
    }

    fn finish(mut self) -> Result<Selection<M>, String> {
        self.draft.constants_right();
        M::drafted(&mut self);
        self.draft.thread();
        self.draft.rematerialize();
        M::rematerialized(&mut self.draft);
        let rounds = self.draft.blocks.iter().map(|block| block.rounds).collect();
        let Flattened {
            order,
            block_params,
            block_param_specs,
            blocks,
        } = flatten(self.draft.blocks, M::NAME)?;
        let selected = Selected {
            widths: self.draft.widths,
            operands: self.draft.operands,
            instructions: self.draft.instructions,
            order,
            block_params,
            block_param_specs,
            blocks,
            rounds,
            loop_preheaders: self.loop_preheaders,
            functions: self.draft.functions,
        };
        Ok(Selection {
            selected,
            machine: self.machine,
            facts: self.facts,
        })
    }

    fn block(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        let params: Vec<_> = params.iter().copied().map(vreg).collect();
        self.block_of(owner, &params)
    }

    fn block_of(&mut self, owner: Owner, params: &[VReg]) -> BlockId {
        let block = BlockId::at(self.draft.blocks.len());
        for &param in params {
            self.machine.defined(param, block, None);
        }
        self.draft.blocks.push(BlockDraft {
            owner,
            params: params.to_vec(),
            param_specs: vec![
                OperandSpec {
                    constraint: Constraint::Any,
                    allowed: M::SCALARS,
                };
                params.len()
            ],
            instructions: Vec::new(),
            terminator: None,
            rounds: Rounds::Few,
        })
    }

    fn result_block(&mut self, owner: Owner, results: &[ValueId]) -> BlockId {
        self.block(owner, results)
    }

    #[must_use]
    pub fn vreg(&self, value: ValueId) -> VReg {
        vreg(self.read_as(value))
    }

    /// A new virtual register `bits` wide, which no value of the program
    /// names, for a target to compute a routine with.
    pub fn temporary(&mut self, bits: u16) -> VReg {
        let value = VReg::at(self.draft.widths.len());
        self.draft.widths.push(bits);
        value
    }

    /// From here on `value` reads as `computed`, which a routine left it
    /// in, so that no copy is written.
    pub fn define_as(&mut self, value: ValueId, computed: VReg) {
        if computed != vreg(value) {
            self.forwarded[value.index()] = Some(ValueId::at(computed.index()));
        }
    }

    /// A new block, in the function and the loops `from` is in, whose
    /// parameters are `params`, for a routine that branches.
    pub fn split(&mut self, from: BlockId, params: &[VReg]) -> BlockId {
        let owner = self.draft.blocks[from].owner;
        let at = |preheaders: &[Option<BlockId>]| preheaders.get(from.index()).copied().flatten();
        let (preheader, loop_preheader) = (at(&self.preheaders), at(&self.loop_preheaders));
        let block = self.block_of(owner, params);
        self.set_preheaders(block, preheader, loop_preheader);
        block
    }

    /// The offset in the current function's locals of `bytes` that a
    /// routine may use while it runs. Each routine of a function is given
    /// the same bytes, as none runs while another does.
    ///
    /// # Panics
    /// Outside a function, where no routine is called.
    pub fn routine_bytes(&mut self, bytes: u32) -> u32 {
        let at = self.locals.bytes().next_multiple_of(8);
        let function = self
            .draft
            .functions
            .last_mut()
            .expect("a routine is called within a function");
        function.locals = function.locals.max(at + bytes);
        at
    }

    fn read_as(&self, value: ValueId) -> ValueId {
        self.forwarded[value.index()].unwrap_or(value)
    }

    fn compared_bits(&self, left: ValueId, right: ValueId) -> u16 {
        compared_bits(&self.draft.widths, self.read_as(left), self.read_as(right))
    }

    /// A forwarded conversion emits nothing and copies no register where the
    /// converted value stays live past it.
    fn forward(&mut self, result: ValueId, value: ValueId) -> bool {
        let value = self.read_as(value);
        let fits = self.draft.widths[value.index()] <= self.draft.widths[result.index()]
            || (self.facts.is_lossless(result) && !self.passed_to_blocks[result.index()]);
        if fits {
            self.forwarded[result.index()] = Some(value);
        }
        fits
    }

    pub fn emit(
        &mut self,
        block: BlockId,
        opcode: Opcode<M::Extra>,
        result: Option<ValueId>,
        operands: &[ValueId],
        immediate: Immediate,
    ) {
        let operands: Vec<_> = operands.iter().map(|&value| self.vreg(value)).collect();
        self.emit_vregs(block, opcode, result.map(vreg), &operands, immediate);
    }

    /// [`Selector::emit`] over virtual registers, which a routine may have
    /// made with [`Selector::temporary`].
    pub fn emit_vregs(
        &mut self,
        block: BlockId,
        opcode: Opcode<M::Extra>,
        result: Option<VReg>,
        operands: &[VReg],
        immediate: Immediate,
    ) {
        let operands = append(&mut self.draft.operands, operands);
        let id = self.draft.instructions.push(Inst {
            opcode,
            result,
            operands,
            immediate,
            at: self.draft.writing,
        });
        self.draft.blocks[block].instructions.push(id);
        if let Some(result) = result {
            self.machine.defined(result, block, Some(id));
        }
    }

    fn set_preheaders(
        &mut self,
        block: BlockId,
        preheader: Option<BlockId>,
        loop_preheader: Option<BlockId>,
    ) {
        if self.preheaders.len() <= block.index() {
            self.preheaders.resize(block.index() + 1, None);
            self.loop_preheaders.resize(block.index() + 1, None);
        }
        self.preheaders[block.index()] = preheader;
        self.loop_preheaders[block.index()] = loop_preheader;
    }

    fn emit_scaled_add(&mut self, block: BlockId, result: ValueId) -> bool {
        let Some((operation, sum)) =
            M::SCALED_ADD.zip(self.indexed.scaled_adds.get(&result).copied())
        else {
            return false;
        };
        self.emit(
            block,
            Opcode::Target(operation),
            Some(result),
            &[sum.base, sum.index],
            Immediate::Sum {
                scale: sum.scale,
                plus: sum.plus,
                bits: self.source.class(result).bits(M::WORD_BITS),
            },
        );
        true
    }

    fn emit_rotate(&mut self, block: BlockId, result: ValueId, rotate: rotates::Rotate) {
        let bits = rotate.bits;
        match rotate.count {
            rotates::Count::Immediate(by) => self.emit(
                block,
                Opcode::RotateLeft,
                Some(result),
                &[rotate.value],
                Immediate::Rotate { bits, by: Some(by) },
            ),
            rotates::Count::Register(count) => self.emit(
                block,
                Opcode::RotateLeft,
                Some(result),
                &[rotate.value, count],
                Immediate::Rotate { bits, by: None },
            ),
        }
    }

    /// Ends `block` with `terminator`.
    ///
    /// # Panics
    /// Where `block` is already terminated.
    pub fn terminate(&mut self, block: BlockId, terminator: Terminator<M::Reg>) {
        let slot = &mut self.draft.blocks[block].terminator;
        assert!(slot.is_none(), "a block is terminated once");
        *slot = Some(terminator);
    }

    /// A value returned twice is copied for its second register, because a
    /// value is in one register at a time.
    /// The arguments past the registers go where the caller's own came, in
    /// the room its caller reserved for any function it becomes.
    fn tail_call(
        &mut self,
        block: BlockId,
        function: FunctionId,
        args: &[ValueId],
    ) -> Result<(), String> {
        let passed = self.passed(function, args);
        for (slot, &value) in passed.stacked.iter().enumerate() {
            self.emit(
                block,
                Opcode::StoreIncoming,
                None,
                &[value],
                stack_slot::<M>(slot)?,
            );
        }
        let values = self.return_values(block, &passed.registers);
        self.terminate(
            block,
            Terminator::Return {
                values,
                registers: M::argument_registers(passed.floats),
                becomes: Some(owner_of(function)),
            },
        );
        Ok(())
    }

    fn return_values(&mut self, block: BlockId, values: &[ValueId]) -> Range {
        let mut returned: Vec<VReg> = Vec::with_capacity(values.len());
        for &value in values {
            let mut read = self.vreg(value);
            if returned.contains(&read) {
                let copy = VReg::at(self.draft.widths.len());
                self.draft.widths.push(self.draft.widths[read.index()]);
                let operands = append(&mut self.draft.operands, &[read]);
                let id = self.draft.instructions.push(Inst {
                    opcode: Opcode::Convert,
                    result: Some(copy),
                    operands,
                    immediate: Immediate::None,
                    at: Line::default(),
                });
                self.draft.blocks[block].instructions.push(id);
                read = copy;
            }
            returned.push(read);
        }
        append(&mut self.draft.operands, &returned)
    }

    fn edge_args(&mut self, values: &[ValueId]) -> Range {
        let values: Vec<_> = values.iter().map(|&value| self.vreg(value)).collect();
        append(&mut self.draft.operands, &values)
    }

    /// Select a region. What is selected after it is at no line until the
    /// next operation.
    fn region(
        &mut self,
        owner: Owner,
        region: RegionId,
        block: BlockId,
        flow: Flow,
    ) -> Result<(), String> {
        let outer = self.draft.writing;
        let selected = self.operations(owner, region, block, flow);
        self.draft.writing = outer;
        selected
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one selection arm per machine-IR operation"
    )]
    fn operations(
        &mut self,
        owner: Owner,
        region: RegionId,
        mut block: BlockId,
        flow: Flow,
    ) -> Result<(), String> {
        let source = self.source;
        self.set_preheaders(block, flow.preheader, flow.loop_preheader);
        let mut operations = source.walk(region);
        if !source.byte_chunks().is_empty()
            && let [index] = source.values(source.region(region).params)
            && let Some(id) = source.byte_chunks().iter().position(|c| c.index == *index)
            && M::byte_map(self, block, id)
        {
            for _ in 0..source.byte_chunks()[id].stores() {
                operations
                    .find(|(op, _)| matches!(op, SourceOp::Store { .. }))
                    .expect("map store");
            }
        }
        for (op, results) in operations {
            // An operation that has no line, such as a store, is at the
            // line of the one before it.
            if let line @ Some(_) = source.line(*op, results) {
                self.draft.writing = line;
            }
            if let [result] = *results {
                if self.rotates.omitted.contains(&result) || self.indexed.absorbed.contains(&result)
                {
                    continue;
                }
                if let Some(&rotate) = self.rotates.roots.get(&result) {
                    self.emit_rotate(block, result, rotate);
                    continue;
                }
                if self.emit_scaled_add(block, result) {
                    continue;
                }
            }
            let primitive = source.primitive(*op).ok_or_else(|| {
                format!("{} selection received {op:?} before legalization", M::NAME)
            })?;
            match primitive {
                Primitive::Constant { value } => self.emit(
                    block,
                    Opcode::Constant,
                    results.first().copied(),
                    &[],
                    Immediate::Integer(value),
                ),
                Primitive::AddressOf(data) => self.emit(
                    block,
                    Opcode::DataAddress,
                    results.first().copied(),
                    &[],
                    Immediate::Data(data),
                ),
                Primitive::Select {
                    condition,
                    then,
                    otherwise,
                } => self.emit(
                    block,
                    Opcode::Select,
                    results.first().copied(),
                    &[condition, then, otherwise],
                    Immediate::None,
                ),
                Primitive::Frame { .. } => self.emit(
                    block,
                    Opcode::FrameAddress,
                    results.first().copied(),
                    &[],
                    Immediate::Integer(self.locals.offset(results[0]).into()),
                ),
                Primitive::Binary { op, left, right } => {
                    // A monus whose left operand can be no less than its
                    // right never borrows, so it equals the difference.
                    let borrows = || {
                        let least = source.class(left).facts().map_or(0, |facts| facts.low);
                        source
                            .class(right)
                            .facts()
                            .and_then(|facts| facts.high)
                            .is_none_or(|most| most > least)
                    };
                    let opcode = match op {
                        Binary::Add => Opcode::Add,
                        Binary::Sub => Opcode::Subtract,
                        Binary::Monus if !borrows() => Opcode::Subtract,
                        Binary::Monus => Opcode::Monus,
                        Binary::Mul => Opcode::Multiply,
                        Binary::MulHigh => Opcode::MultiplyHigh,
                        Binary::Div => Opcode::Divide,
                        Binary::Mod => Opcode::Modulo,
                        Binary::And => Opcode::And,
                        Binary::Or => Opcode::Or,
                        Binary::Xor => Opcode::Xor,
                        Binary::ShiftUp => Opcode::ShiftUp,
                        Binary::ShiftDown => Opcode::ShiftDown,
                    };
                    // A monus returns no more than its left operand, but it
                    // borrows where its right is greater. At the left's width
                    // it would subtract only the low bits of a wider right.
                    let bits = if opcode == Opcode::Monus {
                        self.compared_bits(left, right)
                    } else {
                        source.class(results[0]).bits(M::WORD_BITS)
                    };
                    self.emit(
                        block,
                        opcode,
                        results.first().copied(),
                        &[left, right],
                        Immediate::Bits(bits),
                    );
                }
                Primitive::Compare {
                    relation,
                    left,
                    right,
                } => {
                    let (opcode, bits) = match relation {
                        Relation::FloatNotAbove(format) => (Opcode::FloatNotAbove, format.bits()),
                        Relation::Equal => (Opcode::Equal, self.compared_bits(left, right)),
                        Relation::Less => (Opcode::Below, self.compared_bits(left, right)),
                    };
                    self.emit(
                        block,
                        opcode,
                        results.first().copied(),
                        &[left, right],
                        Immediate::Bits(bits),
                    );
                }
                Primitive::Load {
                    width,
                    address,
                    offset,
                } => {
                    let (
                        AddressParts {
                            base, index, scale, ..
                        },
                        offset,
                    ) = self.memory_address(address, offset);
                    let (base, offset) = M::memory_base(self, base, offset, index.is_some());
                    let operands: Vec<VReg> = std::iter::once(base)
                        .chain(index.map(|index| self.vreg(index)))
                        .collect();
                    self.emit_vregs(
                        block,
                        Opcode::Load,
                        results.first().copied().map(vreg),
                        &operands,
                        Immediate::Memory {
                            width,
                            offset,
                            scale,
                        },
                    );
                }
                Primitive::Store {
                    width,
                    address,
                    offset,
                    value,
                } => {
                    // The value stays second, where a store's operand may be
                    // a float register. An index goes after it.
                    let (
                        AddressParts {
                            base, index, scale, ..
                        },
                        offset,
                    ) = self.memory_address(address, offset);
                    let (base, offset) = M::memory_base(self, base, offset, index.is_some());
                    let operands: Vec<VReg> = [base, self.vreg(value)]
                        .into_iter()
                        .chain(index.map(|index| self.vreg(index)))
                        .collect();
                    self.emit_vregs(
                        block,
                        Opcode::Store,
                        None,
                        &operands,
                        Immediate::Memory {
                            width,
                            offset,
                            scale,
                        },
                    );
                }
                Primitive::Convert { value } if self.forward(results[0], value) => {}
                Primitive::Convert { value } => {
                    // A value that an enclosing comparison has already put
                    // below what the conversion keeps loses nothing to it, so
                    // the conversion gives no width.
                    let kept = if self.facts.is_lossless(results[0]) {
                        Immediate::None
                    } else {
                        Immediate::Bits(source.class(results[0]).bits(M::WORD_BITS))
                    };
                    self.emit(
                        block,
                        Opcode::Convert,
                        results.first().copied(),
                        &[value],
                        kept,
                    );
                }
                Primitive::Shift {
                    direction,
                    value,
                    by,
                } => self.emit(
                    block,
                    Opcode::Shift,
                    results.first().copied(),
                    &[value],
                    Immediate::Shift {
                        direction,
                        by: u8::try_from(by)
                            .map_err(|_| format!("{} shift distance exceeds 255", M::NAME))?,
                        bits: source.class(results[0]).bits(M::WORD_BITS),
                    },
                ),
                Primitive::Block {
                    block: operation,
                    operands,
                } => {
                    self.emit(
                        block,
                        Opcode::Block,
                        results.first().copied(),
                        operands,
                        Immediate::Block(operation),
                    );
                }
                Primitive::Count { count, value } => self.emit(
                    block,
                    Opcode::CountBits,
                    results.first().copied(),
                    &[value],
                    Immediate::Count(count),
                ),
                Primitive::SwapBytes { bits, value } => self.emit(
                    block,
                    Opcode::SwapBytes,
                    results.first().copied(),
                    &[value],
                    Immediate::Bits(bits),
                ),
                Primitive::Truncate { format, value } => self.emit(
                    block,
                    Opcode::Truncate,
                    results.first().copied(),
                    &[value],
                    Immediate::Bits(format.bits()),
                ),
                Primitive::Float { float, operands } => {
                    self.emit(
                        block,
                        Opcode::Float,
                        results.first().copied(),
                        operands,
                        Immediate::Float(float),
                    );
                }
                Primitive::Call { function, args, .. } => {
                    if let Some(symbol) = source.function(function).external() {
                        let name = source.name(symbol);
                        let result = results.first().copied();
                        if let Some(run) = Run::ALL.into_iter().find(|run| run.name() == name) {
                            self.emit(block, Opcode::Digits, result, args, Immediate::Run(run));
                        } else {
                            block = M::external(self, block, name, result, args)?;
                        }
                        continue;
                    }
                    {
                        let passed = self.passed(function, args);
                        for (slot, &value) in passed.stacked.iter().enumerate() {
                            self.emit(
                                block,
                                Opcode::StoreOutgoing,
                                None,
                                &[value],
                                stack_slot::<M>(slot)?,
                            );
                        }
                        let stacked_results =
                            results.len().saturating_sub(M::RESULT_REGISTERS.len());
                        let room = self.room[function.index()];
                        let area = u32::try_from(room + stacked_results)
                            .map_err(|_| format!("{} call area is too large", M::NAME))?;
                        let lends = if args
                            .iter()
                            .any(|&arg| source.class(arg) == Class::Frame(Slot::Own))
                        {
                            Lends::Frame
                        } else {
                            Lends::Nothing
                        };
                        self.emit(
                            block,
                            Opcode::Call,
                            results.first().copied(),
                            &passed.registers,
                            Immediate::Function(Callee {
                                function,
                                lends,
                                floats: passed.floats,
                                area,
                            }),
                        );
                        let register_results = results.len().min(M::RESULT_REGISTERS.len());
                        for (at, &value) in
                            results.iter().enumerate().take(register_results).skip(1)
                        {
                            self.emit(
                                block,
                                Opcode::CallResult,
                                Some(value),
                                &[],
                                Immediate::Integer(u64::try_from(at).expect("a few results")),
                            );
                        }
                        for (at, &value) in results.iter().skip(register_results).enumerate() {
                            let slot = room + at;
                            self.emit(
                                block,
                                Opcode::LoadOutgoing,
                                Some(value),
                                &[],
                                stack_slot::<M>(slot)?,
                            );
                        }
                    }
                }
                Primitive::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let then_params = source.values(source.region(then_region).params);
                    let else_params = source.values(source.region(else_region).params);
                    if !then_params.is_empty() || !else_params.is_empty() {
                        return Err(format!(
                            "{} if-arm parameters have no incoming values",
                            M::NAME
                        ));
                    }
                    let condition = self.vreg(condition);
                    let asked = self.take_asked(block, condition);
                    let joins = asked.as_ref().map_or(0, Asked::joins);
                    let nexts: Vec<_> = (0..joins).map(|_| self.split(block, &[])).collect();
                    let then_target = self.block(owner, then_params);
                    let else_target = self.block(owner, else_params);
                    let join = self.result_block(owner, results);
                    self.set_preheaders(join, flow.preheader, flow.loop_preheader);
                    let sides = [then_target, else_target];
                    match asked {
                        Some(asked) => self.ask(block, &nexts, &asked, sides),
                        None => self.branch(block, condition, sides),
                    }
                    self.region(
                        owner,
                        then_region,
                        then_target,
                        Flow {
                            join: Some(join),
                            ..flow
                        },
                    )?;
                    self.region(
                        owner,
                        else_region,
                        else_target,
                        Flow {
                            join: Some(join),
                            ..flow
                        },
                    )?;
                    block = join;
                }
                Primitive::Loop { initial, body } => {
                    let head = self.block(owner, source.values(source.region(body).params));
                    self.draft.blocks[head].rounds = rounds::rounds(source, body);
                    let exit = self.result_block(owner, results);
                    self.set_preheaders(exit, flow.preheader, flow.loop_preheader);
                    let args = self.edge_args(initial);
                    self.terminate(block, Terminator::Jump { target: head, args });
                    self.region(
                        owner,
                        body,
                        head,
                        Flow {
                            join: None,
                            repeat: Some(head),
                            exit: Some(exit),
                            preheader: flow.preheader.or(Some(block)),
                            loop_preheader: Some(block),
                        },
                    )?;
                    block = exit;
                }
            }
        }
        if let Some(terminator) = source.region(region).terminator {
            self.source_terminator(block, terminator, flow)
        } else {
            self.terminate(block, Terminator::Halt);
            Ok(())
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive selection of region transfers and stack results"
    )]
    fn source_terminator(
        &mut self,
        block: BlockId,
        terminator: SourceTerminator,
        flow: Flow,
    ) -> Result<(), String> {
        let values = self.source.values(terminator.values);
        match terminator.exit {
            Exit::Yield => {
                let target = flow
                    .join
                    .ok_or_else(|| format!("{} yield has no selected join", M::NAME))?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Continue => {
                let target = flow
                    .repeat
                    .ok_or_else(|| format!("{} continue has no selected loop", M::NAME))?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Break => {
                let target = flow
                    .exit
                    .ok_or_else(|| format!("{} break has no selected loop", M::NAME))?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Return => {
                let owner = self.draft.blocks[block].owner;
                let arguments = self.room[source_function(owner).index()];
                let registers: &'static [M::Reg] = if source_function(owner) == self.source.entry()
                {
                    M::EXIT_REGISTER
                } else {
                    M::RESULT_REGISTERS
                };
                let register_results = values.len().min(registers.len());
                let in_registers = self.return_values(block, &values[..register_results]);
                for (at, &value) in values.iter().skip(register_results).enumerate() {
                    self.emit(
                        block,
                        Opcode::StoreIncoming,
                        None,
                        &[value],
                        stack_slot::<M>(arguments + at)?,
                    );
                }
                self.terminate(
                    block,
                    Terminator::Return {
                        values: in_registers,
                        registers,
                        becomes: None,
                    },
                );
            }
            Exit::TailCall(function) => self.tail_call(block, function, values)?,
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct Flattened<R: 'static> {
    pub order: Vec<InstId>,
    pub block_params: Vec<VReg>,
    pub block_param_specs: Vec<OperandSpec<R>>,
    pub blocks: Pool<BlockId, Block<R>>,
}

/// Lays each block's parameters, specs and instructions end to end.
///
/// # Errors
/// Returns an error for a block without a terminator.
///
/// # Panics
/// Panics if block parameters and their specs differ in length.
pub fn flatten<R: Copy>(
    drafts: Pool<BlockId, BlockDraft<R>>,
    target: &str,
) -> Result<Flattened<R>, String> {
    let mut flattened = Flattened {
        order: Vec::new(),
        block_params: Vec::new(),
        block_param_specs: Vec::new(),
        blocks: Pool::default(),
    };
    for (at, block) in drafts.into_iter().enumerate() {
        let params = append(&mut flattened.block_params, &block.params);
        let specs = append(&mut flattened.block_param_specs, &block.param_specs);
        assert_eq!(
            params, specs,
            "block parameter values and specs stay parallel"
        );
        let instructions = append(&mut flattened.order, &block.instructions);
        let terminator = block
            .terminator
            .ok_or_else(|| format!("{target} block b{at} has no terminator"))?;
        flattened.blocks.push(Block {
            owner: block.owner,
            params,
            instructions,
            terminator,
        });
    }
    Ok(flattened)
}

/// Keep call areas within a signed 32-bit stack displacement. Frame layout
/// checks the combined outgoing area, spills and saved registers later.
fn stack_slot<M: Machine>(slot: usize) -> Result<Immediate, String> {
    u32::try_from(slot)
        .ok()
        .filter(|&slot| slot < i32::MAX.cast_unsigned() / 8)
        .map(Immediate::Slot)
        .ok_or_else(|| format!("{} call area is too large", M::NAME))
}

#[test]
fn rotate_keeps_a_shift_also_used_as_a_loop_input() {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let x = b.constant(Class::Word, 17);
        let low = b.shift(Class::Word, Direction::Up, x, 2);
        let high = b.shift(Class::Word, Direction::Down, x, 62);
        let rotated = b.binary(Binary::Or, low, high);
        b.loop_(&[low], &[], |b, _| b.break_(&[]));
        b.ret(&[rotated]);
    });
    let mut widths = vec![64; program.values_count()];
    let read = Reads::collect(&program, &mut widths);
    let low = read
        .passed
        .iter()
        .position(|&passed| passed)
        .map(ValueId::at)
        .unwrap();
    let (x, scale) = read.shifted(low).unwrap();
    assert_eq!(scale, 2);
    assert_eq!(widths[x.index()], 5);
    let plan = read.candidates.plan(64, program.use_counts());
    assert_eq!(plan.roots.len(), 1);
    assert_eq!(plan.omitted.len(), 1);
    assert!(!plan.omitted.contains(&low));
}
