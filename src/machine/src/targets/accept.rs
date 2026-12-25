//! Checks that a target can run a program before generating code for it.
//!
//! Machine IR has operations that some targets don't support. For example, the
//! 6502 has 16-bit words, so it can't run a program that contains the number
//! 70000. [`prepare`](super::prepare()) rewrites such a program into one that
//! the target can run, and then checks the result:
//!
//! ```text
//! 70000 + n       x86-64 accepts this. The 6502 rejects it.
//! popcount(n)     Only targets with an instruction for it accept this.
//! Cons(1, Nil)    Every target rejects this, because lists must become memory first.
//! ```
//!
//! The check returns an [`Accepted`] program, and [`Target::emit`] takes one.
//! Some errors only show up during code generation, such as an image that is
//! too large for the board. [`Accepted::emit`] returns those.

use std::ops::Deref;

use barb::float::{Float, Operation};

use super::{Instructions, SymbolTable, Target};
use crate::ir::block::BlockKind;
use crate::ir::natural::DIGIT_RUNS;
use crate::ir::{
    Binary, Class, Function, Layout, Op, Program, RegisterShifts, Relation, Returns, ValueId,
    validate,
};
use crate::platform::{Fused, Routine};

/// A program that `target` can run, and that target.
///
/// It can be read like any [`Program`]. To change it, take the program out with
/// [`Self::into_program`] and check it again.
#[derive(Clone, Debug)]
pub struct Accepted<'t> {
    target: &'t dyn Target,
    program: Program,
}

impl<'t> Accepted<'t> {
    /// Checks that `program` is valid and that `target` supports everything in
    /// it.
    ///
    /// # Errors
    /// Describes the first problem found.
    pub fn by(target: &'t dyn Target, program: Program) -> Result<Self, String> {
        validate(&program).map_err(|error| format!("invalid machine IR: {error}"))?;
        let check = Check {
            target,
            instructions: target.instructions(),
            program: &program,
        };
        check.run()?;
        Ok(Self { target, program })
    }

    /// Generates the program's image. The image has a symbol table if `symbols`
    /// requests one and the target supports it.
    ///
    /// # Errors
    /// Returns an error if the program is too large for the target.
    pub fn emit(self, symbols: SymbolTable) -> Result<Vec<u8>, String> {
        self.target.emit(self, symbols)
    }

    #[must_use]
    pub fn into_program(self) -> Program {
        self.program
    }
}

impl Deref for Accepted<'_> {
    type Target = Program;

    fn deref(&self) -> &Program {
        &self.program
    }
}

/// Checks that `program` was not already laid out for a different word size.
pub(super) fn check_layout(target: &dyn Target, program: &Program) -> Result<(), String> {
    let layout = Layout {
        word_bits: target.word(),
    };
    program
        .check_layout(layout)
        .map_err(|error| format!("{}: {error}", target.name()))
}

struct Check<'a> {
    target: &'a dyn Target,
    instructions: Instructions,
    program: &'a Program,
}

impl Check<'_> {
    fn run(&self) -> Result<(), String> {
        let program = self.program;
        check_layout(self.target, program)?;
        for at in 0..program.values_count() {
            self.class(program.class(ValueId::at(at)))?;
        }
        for function in program.functions() {
            self.signature(function)?;
        }
        if let Some(parameter) = program.parameter_names(program.entry()).next() {
            return Err(format!(
                "{} passes the entry nothing, and it takes `{parameter}`",
                self.target.name()
            ));
        }
        for body in program.functions().iter().filter_map(Function::body) {
            for (op, results) in program.walk_within(body) {
                self.op(op, results)?;
            }
        }
        Ok(())
    }

    fn class(&self, class: Class) -> Result<(), String> {
        let (name, widest) = (self.target.name(), self.target.widest());
        match class {
            Class::Cell(_) | Class::Buffer(_) => Err(format!(
                "{name} runs a program that holds lists or other cells only once it is prepared"
            )),
            Class::Natural => Err(format!(
                "{name} runs a program that holds unbounded naturals only once it is prepared"
            )),
            _ => match class.width() {
                Some(bits) if bits > widest => Err(format!(
                    "{name} holds numbers of up to {widest} bits, but this value needs {bits} bits"
                )),
                _ => Ok(()),
            },
        }
    }

    fn signature(&self, function: &Function) -> Result<(), String> {
        let params = self.program.signature(function.params);
        let results = self.program.signature(function.returns.classes());
        for &class in params.iter().chain(results) {
            self.class(class)?;
        }
        let budget = self.target.budget();
        for (passed, limit, what) in [
            (params, budget.params(), "parameters"),
            (results, budget.results(), "results"),
        ] {
            if passed.len() > limit {
                return Err(format!(
                    "{} passes at most {limit} {what}, and `{}` has {}",
                    self.target.name(),
                    self.program.name(function.name),
                    passed.len()
                ));
            }
        }
        Ok(())
    }

    fn op(&self, op: &Op, results: &[ValueId]) -> Result<(), String> {
        let name = self.target.name();
        if !self.runs(op) {
            return Err(format!(
                "{name} cannot run {op:?}, which preparation writes out"
            ));
        }
        match *op {
            Op::Constant { value } => {
                let bits = self.program.class(results[0]).bits(self.target.word());
                if bits < 64 && value >> bits != 0 {
                    return Err(format!(
                        "the constant {value} does not fit in {bits} bits on {name}"
                    ));
                }
                Ok(())
            }
            Op::Call { function, .. } => self.call(self.program.function(function)),
            _ => Ok(()),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one line for each operation, so that a new one is decided on"
    )]
    fn runs(&self, op: &Op) -> bool {
        let (word, has) = (self.target.word(), self.instructions);
        match *op {
            Op::Constant { .. }
            | Op::AddressOf(_)
            | Op::Shift { .. }
            | Op::Convert { .. }
            | Op::Call { .. }
            | Op::If { .. }
            | Op::Loop { .. } => true,
            Op::Binary { op, .. } => match op {
                Binary::ShiftUp | Binary::ShiftDown => has.shifts != RegisterShifts::Unavailable,
                Binary::MulHigh => has.wide_product,
                _ => true,
            },
            Op::Compare { relation, .. } => {
                has.floats || !matches!(relation, Relation::FloatNotAbove(_))
            }
            Op::Load { width, .. } | Op::Store { width, .. } => {
                width.bytes(word) * 8 <= self.target.widest()
            }
            Op::Frame { .. } => has.frame_slots,
            Op::Select { .. } => has.select,
            Op::Float { float, .. } => self.computes(float),
            Op::Count { count, .. } => has.counts.has(count.count) && count.bits <= word,
            Op::SwapBytes { bits, .. } => has.swaps_bytes && bits <= word,
            Op::Truncate { .. } => has.truncates,
            Op::Block { block, .. } => self.selects(block.kind),
            Op::NaturalConstant(_)
            | Op::Cell { .. }
            | Op::CellTag { .. }
            | Op::CellField { .. }
            | Op::Known(_)
            | Op::BufferEmpty { .. }
            | Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferReplace { .. }
            | Op::BufferMove { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferConcat { .. }
            | Op::BufferReserve { .. }
            | Op::BufferDifference { .. }
            | Op::BufferRepeat { .. }
            | Op::BufferRoom { .. }
            | Op::BufferAt { .. }
            | Op::BufferField { .. }
            | Op::Keep { .. }
            | Op::Claim { .. }
            | Op::Release { .. } => false,
        }
    }

    fn computes(&self, float: Float) -> bool {
        let has = self.instructions;
        has.floats
            && match float.operation {
                Operation::Add
                | Operation::Sub
                | Operation::Mul
                | Operation::Div
                | Operation::Sqrt => true,
                Operation::Fma | Operation::MulSub => has.fused != Fused::Software,
                // The builder already split it into a product and a `MulSub`.
                Operation::ProductError => false,
                Operation::Integral(_) => has.integral,
            }
    }

    const fn selects(&self, kind: BlockKind) -> bool {
        let blocks = self.instructions.blocks;
        match kind {
            BlockKind::Copy(_) | BlockKind::Fill => blocks.moves.is_some(),
            BlockKind::Find(_) => blocks.searches,
            BlockKind::Remainder(_) => blocks.remainders,
            BlockKind::Difference | BlockKind::Equal => false,
        }
    }

    /// Checks a call of a routine that the target provides, such as `write!`.
    fn call(&self, function: &Function) -> Result<(), String> {
        let Some(symbol) = function.external() else {
            return Ok(());
        };
        let name = self.target.name();
        let routine = self.program.name(symbol);
        let is_digit_run = self.instructions.digit_runs && DIGIT_RUNS.contains(&routine);
        if !self.target.provides(routine) && !is_digit_run {
            return Err(format!(
                "{name} does not provide a routine named `{routine}`"
            ));
        }
        // A target can provide routines of its own, whose types only its
        // package declares. Those can't be compared here.
        if let Some(known) = self.target.routines().get(routine)
            && !self.agrees(function, known)
        {
            return Err(format!(
                "{name}: external `{routine}` disagrees with its provider contract"
            ));
        }
        Ok(())
    }

    /// Whether `function` is declared with the parameters and result of
    /// `routine`.
    fn agrees(&self, function: &Function, routine: &Routine) -> bool {
        let params = self.program.signature(function.params);
        let results = self.program.signature(function.returns.classes());
        let never_returns = matches!(function.returns, Returns::Never);
        self.passed_alike(params, &routine.parameter_classes())
            && self.passed_alike(results, routine.returned_class().as_slice())
            && never_returns != routine.can_return()
    }

    /// Whether two lists of values are passed the same way in a call. On a
    /// 32-bit target, a 64-bit number in `provided` matches two words in
    /// `declared`.
    fn passed_alike(&self, declared: &[Class], provided: &[Class]) -> bool {
        let declared = declared.iter().map(|&class| self.passed_as(class));
        let provided = provided
            .iter()
            .flat_map(|&class| self.in_words(class))
            .map(|class| self.passed_as(class));
        declared.eq(provided)
    }

    fn in_words(&self, class: Class) -> impl Iterator<Item = Class> {
        let (class, count) = match class.width() {
            Some(bits) if bits > self.target.widest() => {
                (Class::Word, bits.div_ceil(self.target.word()))
            }
            _ => (class, 1),
        };
        std::iter::repeat_n(class, usize::from(count))
    }

    /// On a 32-bit target, a word and a 32-bit number are passed the same way,
    /// so both become a word here. A narrower number keeps its class.
    fn passed_as(&self, class: Class) -> Class {
        match class {
            Class::Bounded(_) if class.width() == Some(self.target.word()) => Class::Word,
            class => class,
        }
    }
}

#[cfg(test)]
mod tests {
    use barb::float::{Format, Rounding};

    use super::*;
    use crate::ir::block::{Block, Match, Native, Placement};
    use crate::ir::{Builder, Holds, Offset, Width};

    #[derive(Debug)]
    struct Spartan {
        word: u16,
        instructions: Instructions,
    }

    impl Spartan {
        fn new(word: u16) -> Self {
            Self {
                word,
                instructions: Instructions::default(),
            }
        }

        /// A target with every optional instruction.
        fn equipped() -> Self {
            Self {
                word: 64,
                instructions: Instructions {
                    shifts: RegisterShifts::Supported,
                    wide_product: true,
                    digit_runs: true,
                    select: true,
                    frame_slots: true,
                    floats: true,
                    fused: Fused::Native,
                    counts: barb::Counts::ALL,
                    swaps_bytes: true,
                    blocks: Native::moves_and_searches(Placement::Inline),
                    truncates: true,
                    integral: true,
                },
            }
        }
    }

    impl Target for Spartan {
        fn name(&self) -> &'static str {
            "spartan"
        }

        fn word(&self) -> u16 {
            self.word
        }

        fn instructions(&self) -> Instructions {
            self.instructions
        }

        fn provides(&self, routine: &str) -> bool {
            routine == "exit!"
        }

        fn emit(&self, _: Accepted<'_>, _: SymbolTable) -> Result<Vec<u8>, String> {
            Ok(Vec::new())
        }
    }

    /// A program that runs the operations that `write` adds, then exits.
    fn entry(write: impl FnOnce(&mut Builder)) -> Program {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| {
            write(b);
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        });
        program
    }

    #[track_caller]
    fn assert_rejected(program: Program, reason: &str) {
        let error = Accepted::by(&Spartan::new(32), program).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }

    #[track_caller]
    fn assert_accepted(program: Program) {
        Accepted::by(&Spartan::new(32), program).unwrap();
    }

    #[test]
    fn rejects_what_preparation_writes_out() {
        let (mut program, main) = Program::new("main");
        let cells = program.declare_type("Cells", Holds::Cells);
        program.define(main, |b, _| {
            let field = b.constant(Class::Word, 1);
            let word = b.shape(&[Class::Word]);
            b.cell(cells, 0, word, &[field]);
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        });
        assert_rejected(program, "lists or other cells");
        assert_rejected(
            entry(|b| {
                let one = b.constant(Class::Word, 1);
                b.convert(Class::Natural, one);
            }),
            "unbounded naturals",
        );
    }

    #[test]
    fn rejects_numbers_wider_than_it_holds() {
        let holding = |bits, value| {
            entry(|b| {
                b.constant(Class::fixed(bits), value);
            })
        };
        assert_accepted(holding(32, 1));
        assert_rejected(holding(33, 1), "this value needs 33 bits");
        let word = |value| {
            entry(|b| {
                b.constant(Class::Word, value);
            })
        };
        assert_accepted(word(0xFFFF_FFFF));
        assert_rejected(word(0x1_0000_0000), "does not fit in 32 bits on spartan");
    }

    /// A program that runs `write` on two words.
    fn on_two(write: impl FnOnce(&mut Builder, ValueId, ValueId)) -> Program {
        entry(|b| {
            let [left, right] = [6, 2].map(|value| b.constant(Class::Word, value));
            write(b, left, right);
        })
    }

    /// A program that runs `write` on an address and a count of bytes.
    fn on_bytes(write: impl FnOnce(&mut Builder, ValueId, ValueId)) -> Program {
        entry(|b| {
            let start = b.constant(Class::Address, 64);
            let bytes = b.constant(Class::Word, 2);
            write(b, start, bytes);
        })
    }

    /// A program that runs `write` on the patterns of two doubles.
    fn on_patterns(write: impl FnOnce(&mut Builder, ValueId, ValueId)) -> Program {
        entry(|b| {
            let [left, right] =
                [6.0f64, 2.0].map(|value| b.constant(Class::fixed(64), value.to_bits()));
            write(b, left, right);
        })
    }

    /// One program for each instruction that a target may lack.
    #[expect(clippy::too_many_lines, reason = "a list of programs")]
    fn needing_an_instruction() -> [Program; 13] {
        let double = |operation| Float {
            operation,
            format: Format::Binary64,
        };
        let block = |kind| Block {
            kind,
            unit: Width::Byte,
        };
        let float = |operation| {
            on_patterns(|b, left, right| {
                let operands = [left, right, left];
                b.float(double(operation), &operands[..operation.arity()]);
            })
        };
        [
            on_two(|b, left, right| {
                b.binary(Binary::ShiftDown, left, right);
            }),
            on_two(|b, left, right| {
                b.binary(Binary::MulHigh, left, right);
            }),
            on_two(|b, left, right| {
                let condition = b.constant(Class::fixed(1), 1);
                b.select(condition, left, right);
            }),
            on_patterns(|b, left, right| {
                b.compare(Relation::FloatNotAbove(Format::Binary64), left, right);
            }),
            on_patterns(|b, left, _| {
                let count = barb::Count::LeadingZeros;
                b.count(barb::BitCount { count, bits: 64 }, left);
            }),
            on_patterns(|b, left, _| {
                b.swap_bytes(64, left);
            }),
            on_patterns(|b, left, _| {
                b.truncate(Format::Binary64, left);
            }),
            float(Operation::Add),
            float(Operation::Fma),
            float(Operation::Integral(Rounding::Down)),
            on_bytes(|b, start, bytes| {
                let byte = b.constant(Class::fixed(8), 1);
                b.block(block(BlockKind::Fill), &[start, bytes, byte]);
            }),
            on_bytes(|b, start, bytes| {
                let byte = b.constant(Class::fixed(8), 1);
                b.block(block(BlockKind::Find(Match::Equal)), &[start, bytes, byte]);
            }),
            crate::programs::frames::lends_a_slot(),
        ]
    }

    #[test]
    fn rejects_operations_it_lacks() {
        let equipped = Spartan::equipped();
        for program in needing_an_instruction() {
            let error = Accepted::by(&Spartan::new(64), program.clone()).unwrap_err();
            assert!(error.contains("spartan cannot run"), "{error}");
            Accepted::by(&equipped, program).unwrap();
        }
    }

    #[test]
    fn rejects_operations_that_no_target_has() {
        let equal = on_bytes(|b, start, bytes| {
            let block = Block {
                kind: BlockKind::Equal,
                unit: Width::Byte,
            };
            b.block(block, &[start, start, bytes]);
        });
        let error = Accepted::by(&Spartan::equipped(), equal).unwrap_err();
        assert!(error.contains("spartan cannot run Block"), "{error}");
    }

    #[test]
    fn rejects_an_access_wider_than_it_holds() {
        let loading = |width| {
            entry(|b| {
                let address = b.constant(Class::Address, 64);
                b.load(width, address, Offset::Bytes(0));
            })
        };
        assert_accepted(loading(Width::Bits32));
        assert_rejected(loading(Width::Bits64), "cannot run Load");
    }

    #[test]
    fn rejects_an_entry_with_a_parameter() {
        let (mut program, main) = Program::new_with_params("main", &[("n", Class::Word)]);
        program.define(main, |b, args| {
            let status = b.binary(Binary::Add, args[0], args[0]);
            b.ret(&[status]);
        });
        assert_rejected(program, "passes the entry nothing");
    }

    #[test]
    fn rejects_a_malformed_program() {
        let (program, _) = Program::new("main");
        assert_rejected(program, "invalid machine IR");
    }

    #[test]
    fn rejects_a_call_of_a_routine_it_lacks() {
        let calling = |name| {
            let (mut program, main) = Program::new("main");
            let known = crate::platform::Routines::builtin();
            let called = known.declare(&mut program, name);
            program.define(main, |b, _| {
                let status = b.constant(Class::Word, 0);
                let returned = b.call(called, &[status]);
                if !returned.is_empty() {
                    b.ret(&[status]);
                }
            });
            program
        };
        assert_accepted(calling("exit!"));
        assert_rejected(calling("grow"), "does not provide a routine named `grow`");
    }
}
