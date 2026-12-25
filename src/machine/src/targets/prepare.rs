//! Fit machine IR to a target, then legalize and optimize it for emission.

use super::{CallAbi, CodeSpace, Instructions, Target, Tuning, accepts_layout};
use crate::ir::block::Words;
use crate::ir::natural::{ReferenceCounts, WordAccess};
use crate::ir::{self, Budget, Layout, Optimization, Pass, Program, RegisterShifts, Watch};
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
    fn of(target: &(impl Target + ?Sized)) -> Self {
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
        ir::merge_ifs(&program, machine.budget.transfers(), machine.word)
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
    // Sharing a variable quotient in the digit runtime raises wasm32 fuel.
    ("remainders", |program, machine| {
        if machine.tuning.reuse_quotient {
            rewritten(program, |p| ir::remainders_if_needed(p, machine.word))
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

/// The passes [`Target::prepare`] runs, in order.
pub fn pass_names() -> impl Iterator<Item = &'static str> {
    let named = |passes: &'static [Pass<Machine>]| passes.iter().map(|&(name, _)| name);
    named(FITTING)
        .chain(["legalize"])
        .chain(named(EXPANSION))
        .chain(named(OPTIMIZATION))
}

pub(crate) fn prepare_watching<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    watch: Option<Watch<'_>>,
    report: Option<&mut ir::Report>,
    census: Option<&mut Vec<String>>,
) -> Result<Program, String> {
    let watch: Watch<'_> = match watch {
        Some(watch) => watch,
        None => &mut |_, _| {},
    };
    let machine = Machine::of(target);
    let layout = Layout {
        word_bits: machine.word,
    };
    ir::validate_between_passes(program)?;
    accepts_layout(target.name(), layout, program)?;
    let fitted = ir::run(program.clone(), &machine, FITTING, &mut *watch);
    ir::validate_between_passes(&fitted).map_err(|error| format!("after fitting: {error}"))?;
    let mut legalized = ir::legalize_reporting(&fitted, runtime_config(target), report)?;
    // Known word constants need the target width even without layout-dependent runtime objects.
    legalized.bind_layout(layout)?;
    let mut legalized = match census {
        Some(sites) => ir::census::instrument(&legalized, sites),
        None => legalized,
    };
    // The runtime has routines that only others it left out would call.
    ir::undefine_uncalled(&mut legalized);
    watch("legalize", &legalized);
    let expanded = ir::run(legalized, &machine, EXPANSION, &mut *watch);
    let prepared = ir::run(expanded, &machine, OPTIMIZATION, watch);
    ir::validate(&prepared).map_err(|error| format!("after preparing loops: {error}"))?;
    target.accepts(&prepared)?;
    Ok(prepared)
}

fn runtime_config(target: &(impl Target + ?Sized)) -> ir::natural::Config {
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
