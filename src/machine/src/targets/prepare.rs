//! Fit machine IR to a target, then legalize and optimize it for emission.

use super::{Accepted, CallAbi, CodeSpace, Instructions, SymbolTable, Target, Tuning, accept};
use crate::ir::block::Words;
use crate::ir::natural::{ReferenceCounts, WordAccess};
use crate::ir::{self, Budget, Layout, Optimization, Pass, Program, RegisterShifts, Report, Watch};
use crate::ir::{rewritten, swept};

/// What preparation's passes are told of a target.
#[derive(Debug)]
struct Machine {
    word: u16,
    widest: u16,
    budget: Budget,
    call_abi: CallAbi,
    code_space: CodeSpace,
    instructions: Instructions,
    tuning: Tuning,
    words: Words,
}

impl Machine {
    fn of(target: &dyn Target) -> Self {
        let word_bits = target.word();
        Self {
            word: word_bits,
            widest: target.widest(),
            budget: target.budget(),
            call_abi: target.call_abi(),
            code_space: target.code_space(),
            instructions: target.instructions(),
            tuning: target.tuning(),
            words: match target.word_access() {
                WordAccess::Anywhere => Words::Anywhere { word_bits },
                WordAccess::Aligned => Words::Aligned { word_bits },
            },
        }
    }

    /// Whether registers hold a word and what it is stepped by.
    const fn steps_in_registers(&self) -> bool {
        self.word >= 32
    }
}

/// What the target cannot hold in a word or pass at a boundary, rewritten.
const FITTING: &[Pass<Machine>] = &[
    ("shifts", |program, machine| {
        let shifts = machine.instructions.shifts;
        ir::expand_shifts(program, machine.word, machine.widest, shifts)
    }),
    ("split", |program, machine| {
        // Converting a small natural by its low word saves time and costs code.
        let quick = machine.code_space == CodeSpace::Ample;
        let written = machine.tuning.written_products;
        ir::split_owned(program, machine.word, machine.widest, quick, written)
    }),
    ("fit", |program, machine| {
        rewritten(program, |p| ir::fit_if_needed(p, machine.budget))
    }),
    // Splitting and fitting leave work on naturals that nothing reads, which
    // legalizing would write as calls that stay.
    ("fit-prune", |program, _| {
        let mut pruned = ir::prune(program);
        ir::drop_unwritten(&mut pruned);
        pruned
    }),
];

/// What the target has no instruction for, written out.
const EXPANSION: &[Pass<Machine>] = &[
    // Targets without a double-width multiply use half-word products.
    ("high-products", |program, machine| {
        if machine.instructions.wide_product {
            program
        } else {
            ir::expand_high_products(&program, machine.word)
        }
    }),
    // Targets without register shifts move natural digits one bit at a time.
    ("digit-shifts", |program, machine| {
        if machine.instructions.shifts == RegisterShifts::Supported {
            program
        } else {
            let unavailable = RegisterShifts::Unavailable;
            ir::expand_shifts(program, machine.word, machine.word, unavailable)
        }
    }),
    ("blocks", |mut program, machine| {
        let Instructions { blocks, counts, .. } = machine.instructions;
        ir::block::expand_owned(&mut program, blocks, machine.words, counts);
        program
    }),
    // Targets with no instruction that chooses write a select as a branch.
    ("selects", |program, machine| {
        if machine.instructions.select {
            program
        } else {
            ir::expand_selects(&program)
        }
    }),
];

const OPTIMIZATION: &[Pass<Machine>] = &[
    // What is one constant wherever it is passed takes no word of a block.
    ("agreed", |program, _| ir::settle_constants(program)),
    // What a call cannot answer in registers passes through a block in the
    // caller's frame.
    ("frame-calls", |program, machine| match machine.call_abi {
        CallAbi::Registers { arguments, results } => {
            rewritten(program, |p| ir::pass_in_frames(p, arguments, results))
        }
        _ => program,
    }),
    // Expose unchanged loop inputs before folding what reads a constant one
    // and sharing expressions such as a row offset.
    ("steady", |program, _| {
        rewritten(program, ir::steady_if_needed)
    }),
    ("final-simplify", |program, machine| {
        let legalized = Optimization::Legalized {
            constant_division_bits: machine.tuning.constant_division_bits,
            software_division: machine.tuning.software_division,
        };
        ir::simplify(&program, legalized)
    }),
    ("final-common", |program, _| ir::common(program)),
    // Legalization can test the same natural's tag to compute a sum and
    // again to release its operands. Merge before pruning the dead tests.
    ("final-merge-ifs", |program, machine| {
        rewritten(program, |p| {
            ir::merge_if_needed(p, machine.budget.transfers(), machine.word)
        })
    }),
    // A byte that only other arms still read is then sunk into them.
    ("joined-loads", |program, machine| {
        match machine.tuning.joined_reads {
            widest @ 16.. => {
                let swapped = machine.instructions.swaps_bytes;
                rewritten(program, |p| {
                    ir::join_loads(p, ir::Reads { widest, swapped })
                })
            }
            _ => program,
        }
    }),
    ("final-sink", |mut program, _| {
        ir::sink(&mut program);
        program
    }),
    // A machine that holds a word in registers reads the memory first either
    // way, so when it is given up does not matter.
    ("late-releases", |program, machine| {
        if machine.steps_in_registers() {
            return program;
        }
        rewritten(program, ir::late_releases)
    }),
    ("final-prune", |program, _| {
        let pruned = ir::prune(program);
        ir::report_unused(&pruned);
        pruned
    }),
    ("choices", |program, machine| {
        if machine.tuning.prefer_select && machine.instructions.select {
            rewritten(program, ir::choose_if_needed)
        } else {
            program
        }
    }),
    // A 16-bit machine decrements a count and tests it for zero in fewer
    // cycles than it compares two words: the NES `touch` kernel ran 11%
    // more cycles with one counter. Its loads take no index, so it carries
    // the address an index reaches, even past a single base.
    ("counters", |program, machine| {
        if machine.steps_in_registers() {
            ir::counters_owned(program)
        } else {
            ir::carry_addresses(program)
        }
    }),
    // What is left of an address in a loop is as little as its terms allow.
    ("bases", |program, machine| {
        if machine.steps_in_registers() {
            swept(program, ir::hoist_bases)
        } else {
            program
        }
    }),
    ("rotate", |program, _| ir::rotate(&program)),
    ("byte-lanes", |program, machine| {
        match machine.tuning.packed_bytes {
            Some(batch) if machine.instructions.select => ir::byte_lanes::widen(program, batch),
            _ => program,
        }
    }),
    ("late-steps", |program, machine| {
        if machine.steps_in_registers() {
            ir::late_steps(program)
        } else {
            program
        }
    }),
];

/// The passes [`prepare`] runs, in order.
pub fn pass_names() -> impl Iterator<Item = &'static str> {
    let named = |passes: &'static [Pass<Machine>]| passes.iter().map(|&(name, _)| name);
    named(FITTING)
        .chain(["legalize"])
        .chain(named(EXPANSION))
        .chain(named(OPTIMIZATION))
}

/// Compiles `program` to an image for `target`.
///
/// # Errors
/// Returns an error if the program is invalid, if it uses something that the
/// target can't represent, or if it is too large for the target.
pub fn compile(
    target: &dyn Target,
    program: &Program,
    symbols: SymbolTable,
) -> Result<Vec<u8>, String> {
    compile_owned(target, program.clone(), symbols)
}

/// Compiles an image, reusing the program's storage for target preparation.
///
/// # Errors
/// Returns the same errors as [`compile`].
pub fn compile_owned(
    target: &dyn Target,
    program: Program,
    symbols: SymbolTable,
) -> Result<Vec<u8>, String> {
    let watch: Watch<'_> = &mut |_, _| {};
    Legalized::of(target, program, None, &mut *watch)?
        .optimize(watch)?
        .emit(symbols)
}

/// Rewrites `program` so that `target` can run it, and optimizes it.
///
/// Lists and unbounded naturals become memory, and numbers wider than a register
/// become several words. If the target lacks an instruction, such as a count of
/// one bits, it is replaced by simpler ones. The compiled program exits with
/// status 2 if it runs out of memory.
///
/// # Errors
/// Returns an error if the program is invalid or uses something that the target
/// can't represent.
pub fn prepare<'t>(target: &'t dyn Target, program: &Program) -> Result<Accepted<'t>, String> {
    prepare_watched(target, program, &mut |_, _| {})
}

/// Like [`prepare`], but calls `watch` after each pass with its name and the
/// program so far. [`pass_names`] lists the passes.
///
/// # Errors
/// Returns the same errors as [`prepare`].
pub fn prepare_watched<'t>(
    target: &'t dyn Target,
    program: &Program,
    watch: Watch<'_>,
) -> Result<Accepted<'t>, String> {
    Legalized::of(target, program.clone(), None, &mut *watch)?.optimize(watch)
}

/// Runs [`prepare`] to fill in `report`, which describes how values are laid out
/// and how each function uses memory. The prepared program is discarded.
///
/// # Errors
/// Returns the same errors as [`prepare`].
pub fn prepare_reported(
    target: &dyn Target,
    program: &Program,
    report: &mut Report,
) -> Result<(), String> {
    report.call_abi(target.call_abi());
    let watch: Watch<'_> = &mut |_, _| {};
    Legalized::of(target, program.clone(), Some(report), &mut *watch)?.optimize(watch)?;
    Ok(())
}

/// Adds the operations that count references to `program`, for
/// `faun emit claims`. [`prepare`] does the same, after a few other passes.
#[must_use]
pub fn with_claims(target: &dyn Target, program: &Program) -> Program {
    ir::insert_claims(program, &runtime_config(target))
}

/// A program halfway through [`prepare`]. Its lists and naturals are already
/// memory, and it includes the runtime functions that manage that memory.
///
/// A census adds its counters at this point, because the optimizer can later
/// merge two allocations into one.
pub(crate) struct Legalized<'t> {
    target: &'t dyn Target,
    pub(crate) program: Program,
}

impl<'t> Legalized<'t> {
    pub(crate) fn of(
        target: &'t dyn Target,
        source: Program,
        report: Option<&mut Report>,
        watch: Watch<'_>,
    ) -> Result<Self, String> {
        ir::validate_between_passes(&source)?;
        accept::check_layout(target, &source)?;
        let fitted = ir::run(source, &Machine::of(target), FITTING, watch);
        ir::validate_between_passes(&fitted).map_err(|error| format!("after fitting: {error}"))?;
        let mut program = ir::legalize_reporting(&fitted, runtime_config(target), report)?;
        // Folding constants needs the word size, even in a program without lists.
        program.bind_layout(Layout {
            word_bits: target.word(),
        })?;
        Ok(Self { target, program })
    }

    /// Replaces instructions that the target lacks, optimizes the program and
    /// checks the result.
    pub(crate) fn optimize(self, watch: Watch<'_>) -> Result<Accepted<'t>, String> {
        let Self {
            target,
            mut program,
        } = self;
        // Remove runtime functions that nothing calls.
        ir::undefine_uncalled(&mut program);
        watch("legalize", &program);
        let machine = Machine::of(target);
        let expanded = ir::run(program, &machine, EXPANSION, &mut *watch);
        Accepted::by(target, ir::run(expanded, &machine, OPTIMIZATION, watch))
    }
}

fn runtime_config(target: &dyn Target) -> ir::natural::Config {
    let instructions = target.instructions();
    let ample = target.code_space() == CodeSpace::Ample;
    ir::natural::Config {
        word_bits: target.word(),
        heap: target.heap(),
        inline_small: ample,
        // The call for reference counts is smaller than the inline common case.
        reference_counts: if ample {
            ReferenceCounts::Inline
        } else {
            ReferenceCounts::Calls
        },
        join_routines: ample && target.budget().carries(6, 2),
        digit_runs: instructions.digit_runs,
        size_classes: ample,
        word_access: target.word_access(),
        blocks: instructions.blocks,
    }
}
