//! Contracts and shared preparation for compiler targets.
//!
//! Each backend supplies its host contracts, acceptance limits, emission,
//! and image format through [`Target`]. Legalization is shared machine IR.
//! Targets share [`bytes`] and [`code`].

pub mod bytes;
pub mod code;

use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::ir::natural::{Heap, ReferenceCounts, WordAccess};
use crate::ir::{Budget, Class, Layout, Op, Program, RegisterShifts, Returns, ValueId, Watch};

/// How much room a target has for a program's code. Where it is scarce the
/// shared runtime calls a routine for what it otherwise does inline, and
/// leaves out what only saves time.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CodeSpace {
    #[default]
    Ample,
    Scarce,
}

/// Where an internal call transfers values.
#[derive(Clone, Copy, Debug, Default)]
pub enum CallAbi {
    #[default]
    Direct,
    Registers {
        arguments: usize,
        results: usize,
    },
    Wasm,
    ZeroPage,
}

/// A backend supplies everything below the IR.
/// Shared preparation checks representation before target-specific ABI and
/// image checks.
pub trait Target: fmt::Debug {
    fn name(&self) -> &'static str;

    /// Unbounded naturals are legalized separately from fixed widths.
    fn word(&self) -> u16;

    /// The widest number held as one value; a wider one is split into words.
    fn widest(&self) -> u16 {
        self.word()
    }

    /// The address width defaults to a word. See
    /// [`crate::platform::Routines::with_address`].
    fn address(&self) -> u16 {
        self.word()
    }

    /// Whether the target performs a routine, by its name in the target's Faun
    /// package or by one the compiler calls itself.
    fn provides(&self, routine: &str) -> bool;

    fn floats(&self) -> bool {
        false
    }

    /// Unsupported bit counts use the definition's body.
    fn counts(&self) -> barb::Counts {
        barb::Counts::NONE
    }

    fn routines(&self) -> crate::platform::Routines {
        let routines = crate::platform::Routines::builtin()
            .with_word(self.word())
            .with_address(self.address())
            .with_counts(self.counts());
        if self.floats() {
            routines.with_floats()
        } else {
            routines
        }
    }

    /// Emit an already accepted scalar program; [`Self::compile_machine_ir`]
    /// validates it first.
    fn emit(&self, program: &Program) -> Vec<u8>;

    /// Emitting symbols also enables frame pointers where the target supports
    /// them.
    fn emit_with(&self, program: &Program, symbols: SymbolTable) -> Vec<u8> {
        let _ = symbols;
        self.emit(program)
    }

    /// Write the image at the output path using the target's file layout.
    ///
    /// # Errors
    /// Reports what the filesystem refused.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, false)
    }

    /// Check ABI, logical entry, and representation limits after scalar class
    /// checks.
    ///
    /// # Errors
    /// Names an unsupported target-specific program shape.
    fn limits(&self, _program: &Program) -> Result<(), String> {
        Ok(())
    }

    fn call_abi(&self) -> CallAbi {
        CallAbi::Direct
    }

    /// Preparation packs excess values into a cell before [`Self::limits`]
    /// checks the budget.
    fn budget(&self) -> Budget {
        Budget::UNLIMITED
    }

    /// A target that owns its memory provides `heap_start` and `heap_bytes`
    /// rather than `grow`.
    fn heap(&self) -> Heap {
        Heap::Requested {
            first_bytes: 64 * 1024,
        }
    }

    fn code_space(&self) -> CodeSpace {
        CodeSpace::Ample
    }

    fn word_access(&self) -> WordAccess {
        WordAccess::Anywhere
    }

    /// Targets without register shifts use a loop of one-bit shifts.
    fn shifts_by_register(&self) -> bool {
        false
    }

    /// Targets without a wide product multiply natural digits by their halves.
    fn multiplies_wide(&self) -> bool {
        false
    }

    /// Whether a product and a difference cost less than a division.
    fn multiplies_faster_than_it_divides(&self) -> bool {
        self.multiplies_wide()
    }

    /// The largest operand width whose high product is available cheaply.
    fn cheap_high_product_bits(&self) -> u16 {
        if self.multiplies_wide() {
            self.word()
        } else {
            0
        }
    }

    /// The largest operand width where a reciprocal product pays for division.
    fn reciprocal_division_bits(&self) -> u16 {
        self.cheap_high_product_bits()
    }

    /// Which block operations the target selects; the rest are written out
    /// as loops before it reads the program.
    fn blocks(&self) -> crate::ir::block::Native {
        crate::ir::block::Native::Nothing
    }

    /// A target that keeps digit carry in its flags provides
    /// [`crate::ir::natural::DIGIT_RUNS`].
    fn runs_digits(&self) -> bool {
        false
    }

    /// Whether the target chooses between two values without a branch, as
    /// [`crate::ir::Op::Select`] asks. Preparation turns each into a branch
    /// where it does not.
    fn chooses(&self) -> bool {
        false
    }

    /// Whether a branch on loaded data is better written as a choice: where
    /// a mispredicted branch costs more than running both cheap arms. Only
    /// where the count of what runs and the estimate of cycles agree.
    fn chooses_over_branches(&self) -> bool {
        false
    }

    /// Prepare once, then accept and emit that same scalar program.
    ///
    /// # Errors
    /// Reports invalid IR, unsupported representations or target constraints.
    fn compile_machine_ir(&self, program: &Program) -> Result<Vec<u8>, String> {
        self.compile_machine_ir_with(program, SymbolTable::Omitted)
    }

    /// [`Self::compile_machine_ir`], with symbols as [`Self::emit_with`]
    /// writes them.
    ///
    /// # Errors
    /// Reports invalid IR, unsupported representations or target constraints.
    fn compile_machine_ir_with(
        &self,
        program: &Program,
        symbols: SymbolTable,
    ) -> Result<Vec<u8>, String> {
        Ok(self.emit_with(&self.prepare(program)?, symbols))
    }

    /// Show ownership operations on the supplied machine IR. Preparation uses
    /// the same passes after fitting function boundaries to the target budget.
    #[must_use]
    fn with_claims(&self, program: &Program) -> Program {
        crate::ir::insert_claims(program, self.word(), self.heap(), None)
    }

    /// Fit boundaries to [`Self::budget`] before legalizing target
    /// representations.
    /// Heap exhaustion exits with status 2. Custom runtime layouts must match
    /// the target.
    ///
    /// # Errors
    /// Reports invalid IR or an unsupported representation.
    fn prepare(&self, program: &Program) -> Result<Program, String> {
        prepare_watching(self, program, &mut |_, _| {}, None)
    }

    /// [`Self::prepare`], passing each of [`PREPARATION_PASSES`] and the
    /// program it produced to `watch`.
    ///
    /// # Errors
    /// Reports invalid IR or a representation this target cannot safely emit.
    fn prepare_watched(&self, program: &Program, watch: Watch<'_>) -> Result<Program, String> {
        prepare_watching(self, program, watch, None)
    }

    /// Fit and legalize while recording physical layouts and call contracts.
    ///
    /// # Errors
    /// Reports invalid IR or an unsupported representation.
    fn prepare_reported(
        &self,
        program: &Program,
        report: &mut crate::ir::Report,
    ) -> Result<(), String> {
        report.call_abi(self.call_abi());
        prepare_watching(self, program, &mut |_, _| {}, Some(report))?;
        Ok(())
    }

    /// Acceptance checks widths using this target's word size.
    ///
    /// # Errors
    /// Names the first unsupported value or operation.
    fn accepts(&self, program: &Program) -> Result<(), String> {
        let (name, word) = (self.name(), self.word());
        let layout = Layout { word_bits: word };
        accepts_layout(name, layout, program)?;
        let widest = self.widest();
        for at in 0..program.values_count() {
            let class = program.class(ValueId::at(at));
            accepts_class(name, widest, class)?;
        }
        for &class in signature_classes(program) {
            accepts_class(name, widest, class)?;
        }
        accepts_externals(self, program)?;
        if let Some(parameter) = program.parameter_names(program.entry()).next() {
            return Err(format!(
                "{name} passes the entry nothing, and it takes `{parameter}`"
            ));
        }
        for (op, results) in program
            .functions()
            .iter()
            .filter_map(crate::ir::Function::body)
            .flat_map(|body| program.walk_within(body))
        {
            accepts_op(self, program, op, results)?;
        }
        self.limits(program)
    }
}

fn runtime_config(target: &(impl Target + ?Sized)) -> crate::ir::natural::Config {
    let ample = target.code_space() == CodeSpace::Ample;
    crate::ir::natural::Config {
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
        digit_runs: target.runs_digits(),
        size_classes: ample,
        word_access: target.word_access(),
        blocks: target.blocks(),
    }
}

/// The passes [`Target::prepare`] runs, in order.
pub const PREPARATION_PASSES: [&str; 20] = [
    "shifts",
    "split",
    "fit",
    "merge-ifs",
    "fit-prune",
    "comparisons",
    "legalize",
    "high-products",
    "digit-shifts",
    "blocks",
    "final-fronts",
    "final-simplify",
    "final-common",
    "final-merge-ifs",
    "final-prune",
    "choices",
    "remainders",
    "steady",
    "counters",
    "rotate",
];

fn prepare_watching<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    watch: Watch<'_>,
    report: Option<&mut crate::ir::Report>,
) -> Result<Program, String> {
    let [_, _, _, _, _, _, legal, ..] = PREPARATION_PASSES;
    let [.., choices, remainders, steady, counters, rotate] = PREPARATION_PASSES;
    let program = &fitted(target, program, watch)?;
    let mut prepared = crate::ir::legalize_reporting(program, runtime_config(target), report)?;
    // Known word constants need the target width even without layout-dependent
    // runtime objects.
    let word_bits = target.word();
    prepared.bind_layout(Layout { word_bits })?;
    watch(legal, &prepared);
    let prepared = expanded(target, prepared, watch);
    let prepared = optimized(target, &prepared, watch);
    let prepared = if target.chooses_over_branches() {
        crate::ir::choose(&prepared)
    } else {
        prepared
    };
    watch(choices, &prepared);
    // Sharing a variable quotient in the digit runtime raises wasm32 fuel.
    let prepared = if target.multiplies_faster_than_it_divides() {
        crate::ir::remainders(&prepared, target.word())
    } else {
        prepared
    };
    watch(remainders, &prepared);
    let prepared = crate::ir::steady(&prepared);
    watch(steady, &prepared);
    // A 16-bit machine decrements a count and tests it for zero in fewer
    // cycles than it compares two words: the NES `touch` kernel ran 11%
    // more cycles with one counter.
    let prepared = if target.word() >= 32 {
        crate::ir::counters(&prepared)
    } else {
        prepared
    };
    watch(counters, &prepared);
    let prepared = crate::ir::rotate(&prepared);
    watch(rotate, &prepared);
    crate::ir::validate(&prepared).map_err(|error| format!("after rotating loops: {error}"))?;
    target.accepts(&prepared)?;
    Ok(prepared)
}

/// The machine tier's schedule run again over a legalized `program`.
fn optimized<T: Target + ?Sized>(target: &T, program: &Program, watch: Watch<'_>) -> Program {
    let [.., fronts, simplify, common, merge, prune, _, _, _, _, _] = PREPARATION_PASSES;
    // Legalizing tests a natural's tag for each operation on it, so a sum and
    // the release of what it consumed test one tag twice.
    let merging = crate::ir::Merging {
        name: merge,
        transfers: target.budget().transfers(),
        word_bits: target.word(),
    };
    let names = [fronts, simplify, common, prune];
    let optimization = crate::ir::Optimization::Legalized {
        constant_division_bits: target
            .cheap_high_product_bits()
            .min(target.reciprocal_division_bits()),
    };
    crate::ir::optimize_watched(program, optimization, Some(merging), names, watch)
}

/// `program` with what `target` cannot hold in a word or pass at a boundary
/// rewritten, ready to legalize.
fn fitted<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    watch: Watch<'_>,
) -> Result<Program, String> {
    let [shifts, split, fit, merge, pruned, comparisons, ..] = PREPARATION_PASSES;
    crate::ir::validate_between_passes(program)?;
    let layout = Layout {
        word_bits: target.word(),
    };
    accepts_layout(target.name(), layout, program)?;
    let (word, widest) = (target.word(), target.widest());
    let program = crate::ir::expand_shifts(program, word, widest, register_shifts(target));
    watch(shifts, &program);
    let program = crate::ir::split(&program, word, widest);
    watch(split, &program);
    crate::ir::validate_between_passes(&program)
        .map_err(|error| format!("after splitting: {error}"))?;
    let program = crate::ir::fit(&program, target.budget());
    watch(fit, &program);
    let program = crate::ir::merge_ifs(&program, target.budget().transfers(), target.word());
    watch(merge, &program);
    // Splitting and fitting leave work on naturals that nothing reads, which
    // legalizing would write as calls that stay.
    let program = crate::ir::prune(&program);
    watch(pruned, &program);
    let program = crate::ir::lower_word_comparisons(&program, target.word()).unwrap_or(program);
    watch(comparisons, &program);
    Ok(program)
}

/// `prepared` with what `target` has no instruction for written out: a
/// product's high word, a shift of a natural's digits and block operations.
fn expanded<T: Target + ?Sized>(target: &T, prepared: Program, watch: Watch<'_>) -> Program {
    let [_, _, _, _, _, _, _, products, digits, blocks, ..] = PREPARATION_PASSES;
    // Targets without a double-width multiply use half-word products.
    let prepared = if target.multiplies_wide() {
        prepared
    } else {
        crate::ir::expand_high_products(&prepared, target.word())
    };
    watch(products, &prepared);
    // Targets without register shifts move natural digits one bit at a time.
    let prepared = if target.shifts_by_register() {
        prepared
    } else {
        let word = target.word();
        crate::ir::expand_shifts(&prepared, word, word, RegisterShifts::Unavailable)
    };
    watch(digits, &prepared);
    let prepared = crate::ir::block::expand_blocks(&prepared, target.blocks(), block_words(target));
    watch(blocks, &prepared);
    // Targets with no instruction that chooses write a select as a branch.
    if target.chooses() {
        prepared
    } else {
        crate::ir::expand_selects(&prepared)
    }
}

fn block_words(target: &(impl Target + ?Sized)) -> crate::ir::block::Words {
    let word_bits = target.word();
    match target.word_access() {
        WordAccess::Anywhere => crate::ir::block::Words::Anywhere { word_bits },
        WordAccess::Aligned => crate::ir::block::Words::Aligned { word_bits },
    }
}

fn register_shifts(target: &(impl Target + ?Sized)) -> RegisterShifts {
    if target.shifts_by_register() {
        RegisterShifts::Supported
    } else {
        RegisterShifts::Unavailable
    }
}

fn accepts_op<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    op: &Op,
    results: &[ValueId],
) -> Result<(), String> {
    let (name, word) = (target.name(), target.word());
    if let Op::Binary {
        op: crate::ir::Binary::ShiftUp | crate::ir::Binary::ShiftDown,
        ..
    } = *op
        && !target.shifts_by_register()
    {
        return Err(format!("{name} shifts by a known distance only"));
    }
    if let Op::Select { .. } = *op
        && !target.chooses()
    {
        return Err(format!(
            "{name} chooses by a branch, which preparation writes for a select"
        ));
    }
    if let Op::Count { count, .. } = *op
        && (!target.counts().has(count.count) || count.bits > word)
    {
        return Err(format!("{name} works out no {count} itself"));
    }
    if let Op::Compare {
        relation: crate::ir::Relation::FloatNotAbove(_),
        ..
    } = *op
        && !target.floats()
    {
        return Err(format!("{name} compares no float itself"));
    }
    if let Op::Constant { value } = *op {
        let bits = program.class(results[0]).bits(word);
        if bits < 64 && value >> bits != 0 {
            return Err(format!(
                "the constant {value} does not fit in {bits} bits on {name}"
            ));
        }
    }
    Ok(())
}

fn supports_external<T: Target + ?Sized>(target: &T, symbol_name: &str) -> bool {
    target.provides(symbol_name)
        || (target.runs_digits() && crate::ir::natural::DIGIT_RUNS.contains(&symbol_name))
}

/// A target's word, and the widest number it holds as one value.
#[derive(Clone, Copy)]
struct Widths {
    word: u16,
    widest: u16,
}

fn is_declared_as(
    program: &Program,
    function: &crate::ir::Function,
    routine: &crate::platform::Routine,
    widths: Widths,
) -> bool {
    let classes_agree = |left: &[Class], right: &[Class]| {
        left.iter()
            .map(|&c| abi_class(c, widths.word))
            .eq(right.iter().map(|&c| abi_class(c, widths.word)))
    };
    classes_agree(
        program.signature(function.params),
        &in_words(&routine.parameter_classes(), widths),
    ) && classes_agree(
        program.signature(function.returns.classes()),
        &in_words(routine.returned_class().as_slice(), widths),
    ) && matches!(function.returns, Returns::Never) != routine.can_return()
}

fn accepts_externals<T: Target + ?Sized>(target: &T, program: &Program) -> Result<(), String> {
    let name = target.name();
    let widths = Widths {
        word: target.word(),
        widest: target.widest(),
    };
    let routines = target.routines();
    // Only reachable calls need providers. Unused declarations are metadata.
    for op in program
        .functions()
        .iter()
        .filter_map(crate::ir::Function::body)
        .flat_map(|body| program.every(body))
    {
        let Op::Call { function, .. } = *op else {
            continue;
        };
        let function = program.function(function);
        let Some(symbol) = function.external() else {
            continue;
        };
        let symbol_name = program.name(symbol);
        if !supports_external(target, symbol_name) {
            return Err(format!(
                "{name} does not provide a routine named `{symbol_name}`"
            ));
        }
        // The target's own package says what the rest are passed.
        if let Some(routine) = routines.get(symbol_name)
            && !is_declared_as(program, function, routine, widths)
        {
            return Err(format!(
                "{name}: external `{symbol_name}` disagrees with its provider contract"
            ));
        }
    }
    Ok(())
}

fn accepts_layout(name: &str, layout: Layout, program: &Program) -> Result<(), String> {
    program
        .check_layout(layout)
        .map_err(|error| format!("{name}: {error}"))
}

fn signature_classes(program: &Program) -> impl Iterator<Item = &Class> {
    program.functions().iter().flat_map(|f| {
        program
            .signature(f.params)
            .iter()
            .chain(program.signature(f.returns.classes()))
    })
}

fn in_words(classes: &[Class], Widths { word, widest }: Widths) -> Vec<Class> {
    classes
        .iter()
        .flat_map(|&class| match class.width() {
            Some(bits) if bits > widest => vec![Class::Word; usize::from(bits.div_ceil(word))],
            _ => vec![class],
        })
        .collect()
}

// Environment discovery may refine a Word result to the target's fixed width.
// Both describe the same scalar ABI here, but narrower claims must still agree.
fn abi_class(class: Class, word: u16) -> Class {
    match class {
        Class::Bounded(_) if matches!(class.width(), Some(bits) if bits == word) => Class::Word,
        class => class,
    }
}

fn accepts_class(name: &str, widest: u16, class: Class) -> Result<(), String> {
    if matches!(class, Class::Cell(_) | Class::Buffer(_)) {
        return Err(format!(
            "{name} raw emission requires legalization of algebraic cells"
        ));
    }
    if class == Class::Natural {
        return Err(format!(
            "{name} raw emission requires legalization of arbitrary-precision naturals"
        ));
    }
    if let Some(bits) = class.width()
        && bits > widest
    {
        return Err(format!(
            "{name} holds numbers of up to {widest} bits, but this value needs {bits} bits"
        ));
    }
    Ok(())
}

/// Symbols enable profiling and let supporting targets chain frame pointers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SymbolTable {
    #[default]
    Omitted,
    Written,
}

/// Write `image` to the output path with `suffix` appended.
///
/// # Errors
/// Reports what the filesystem refused.
pub fn write_image(
    output: &Path,
    suffix: &str,
    image: &[u8],
    executable: bool,
) -> io::Result<PathBuf> {
    let mut path = output.as_os_str().to_owned();
    path.push(suffix);
    let path = PathBuf::from(path);
    std::fs::write(&path, image)?;
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))?;
    }
    #[cfg(not(unix))]
    let _ = executable;
    Ok(path)
}

impl fmt::Display for dyn Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Builder;

    #[derive(Debug)]
    struct Spartan;

    impl Target for Spartan {
        fn name(&self) -> &'static str {
            "spartan"
        }

        fn word(&self) -> u16 {
            32
        }

        fn provides(&self, routine: &str) -> bool {
            routine == "exit!"
        }

        fn emit(&self, _: &Program) -> Vec<u8> {
            Vec::new()
        }
    }

    #[test]
    fn rejects_abstract_cells_during_raw_emission() {
        let (mut program, main) = Program::new("main");
        let cells = program.declare_type("Cells", crate::ir::Holds::Cells);
        program.define(main, |b, _| {
            let field = b.constant(Class::Word, 1);
            let word = b.shape(&[Class::Word]);
            b.cell(cells, 0, word, &[field]);
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        });
        assert!(
            Spartan
                .accepts(&program)
                .unwrap_err()
                .contains("legalization of algebraic cells")
        );
    }

    #[test]
    fn rejects_unsupported_bigints() {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| {
            b.natural(&(num_bigint::BigUint::from(1u8) << 100usize));
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        });
        assert!(
            Spartan
                .accepts(&program)
                .unwrap_err()
                .contains("arbitrary-precision")
        );
    }

    /// Unsupported host routines must fail by name before backend emission.
    #[test]
    fn rejects_missing_external_provider() {
        let try_emit = |routine: &str| {
            let (mut program, main) = Program::new("main");
            let called = crate::platform::Routines::builtin().declare(&mut program, routine);
            program.define(main, |b: &mut Builder, _| {
                let status = b.constant(Class::Word, 0);
                b.call(called, &[status]);
                b.ret(&[status]);
            });
            Spartan.accepts(&program)
        };

        try_emit("exit!").expect("the target must implement this routine");

        let error = try_emit("grow").unwrap_err();
        assert!(
            error.contains("spartan does not provide a routine named `grow`"),
            "{error}"
        );
    }
}
