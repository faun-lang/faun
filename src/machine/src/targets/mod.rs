//! Contracts and shared preparation for compiler targets.
//!
//! Each backend supplies its host contracts, acceptance limits, emission,
//! and image format through [`Target`]. Legalization is shared machine IR.
//! Targets share [`bytes`], [`code`] and [`jumps`].

pub mod bytes;
pub mod code;
pub mod jumps;
mod prepare;

pub use prepare::pass_names;
pub(crate) use prepare::prepare_watching;

use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::ir::RegisterShifts;
use crate::ir::natural::{Heap, WordAccess};
use crate::ir::{Budget, Class, Layout, Op, Program, Returns, ValueId, Watch};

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

/// Operations available to instruction selection. The default expands
/// unsupported operations in machine IR or uses the standard definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each instruction can be supported independently"
)]
pub struct Instructions {
    pub shifts: RegisterShifts,
    pub wide_product: bool,
    /// Carry across digits in the flags using [`crate::ir::natural::DIGIT_RUNS`].
    pub digit_runs: bool,
    pub select: bool,
    pub floats: bool,
    /// How a recognized `fma` runs, where `floats` is set.
    pub fused: crate::platform::Fused,
    pub counts: barb::Counts,
    /// Whether it puts the bytes of a word of 16, 32 or 64 bits in the
    /// opposite order.
    pub swaps_bytes: bool,
    pub blocks: crate::ir::block::Native,
    /// Whether it converts a float below 2^63 to a word, rounded toward
    /// zero, where `floats` is set and the word has 64 bits.
    pub truncates: bool,
    /// Whether it rounds a float to an integer value under each of
    /// [`barb::float::Rounding`]'s rules, where `floats` is set.
    pub integral: bool,
}

impl Default for Instructions {
    fn default() -> Self {
        Self {
            shifts: RegisterShifts::Unavailable,
            wide_product: false,
            digit_runs: false,
            select: false,
            floats: false,
            fused: crate::platform::Fused::Software,
            counts: barb::Counts::NONE,
            swaps_bytes: false,
            blocks: crate::ir::block::Native::Nothing,
            truncates: false,
            integral: false,
        }
    }
}

/// Which rewrites pay for themselves on this target.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tuning {
    /// Pack independent byte operations on targets with cheap unaligned word access.
    pub packed_bytes: Option<crate::ir::byte_lanes::Batch>,
    /// Replace cheap branches with a conditional select.
    pub prefer_select: bool,
    /// Compute a remainder from a quotient by multiplying and subtracting.
    pub reuse_quotient: bool,
    /// Largest width where multiplying by a reciprocal beats constant division.
    /// Zero keeps native division at every width.
    pub constant_division_bits: u16,
    /// Division is a routine rather than an instruction, so a number below
    /// twice a constant divisor is divided by one comparison and subtraction.
    pub software_division: bool,
    /// Widest word, in bits, read at any byte that is cheaper than joining
    /// the bytes read one by one, little-endian. Zero joins none.
    pub joined_reads: u16,
    /// The most products of words written out for one product wider than a
    /// word. One that takes more calls a routine, which saves code and costs
    /// time. Without a number, every product is written out.
    pub written_products: Option<usize>,
}

/// How to name and mark an image on disk. The suffix is added to an output
/// name that lacks it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImageFile {
    Data(&'static str),
    /// Mark the file executable.
    Executable(&'static str),
}

/// The machine and image format a backend supports.
///
/// Implement [`Self::name`], [`Self::word`], [`Self::provides`] and [`Self::emit`]
/// for a new backend.
///
/// Describe available operations in [`Self::instructions`]
/// and profitable rewrites in [`Self::tuning`]. Override layout, calling
/// convention and image defaults where the platform requires it.
pub trait Target: fmt::Debug {
    fn name(&self) -> &'static str;

    /// What a person calls the system, as documentation names it. No two
    /// targets share one.
    fn title(&self) -> &'static str {
        self.name()
    }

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

    fn instructions(&self) -> Instructions {
        Instructions::default()
    }

    /// The name of the instruction set level the target is built for, where
    /// it has levels.
    fn level(&self) -> Option<&'static str> {
        None
    }

    /// The target at each level it can be built for, lowest first, or none.
    /// A level changes how fast a program runs, never what it computes.
    fn levels(&self) -> &'static [&'static dyn Target] {
        &[]
    }

    fn tuning(&self) -> Tuning {
        Tuning::default()
    }

    fn routines(&self) -> crate::platform::Routines {
        let instructions = self.instructions();
        let routines = crate::platform::Routines::builtin()
            .with_word(self.word())
            .with_address(self.address())
            .with_counts(instructions.counts);
        if instructions.floats {
            routines
                .with_floats()
                .with_fused(instructions.fused)
                .with_truncation(instructions.truncates && self.word() == 64)
                .with_integral(instructions.integral && self.word() == 64)
        } else {
            routines
        }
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

    /// Emit an already accepted scalar program; [`Self::compile_machine_ir`]
    /// validates it first.
    fn emit(&self, program: &Program) -> Vec<u8>;

    /// Emitting symbols also enables frame pointers where the target supports
    /// them.
    fn emit_with(&self, program: &Program, symbols: SymbolTable) -> Vec<u8> {
        let _ = symbols;
        self.emit(program)
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Data("")
    }

    /// Write the image at the output path using the target's file layout.
    ///
    /// # Errors
    /// Reports what the filesystem refused.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        let (suffix, executable) = match self.image_file() {
            ImageFile::Data(suffix) => (suffix, false),
            ImageFile::Executable(suffix) => (suffix, true),
        };
        let present = output
            .extension()
            .is_some_and(|extension| extension == suffix.trim_start_matches('.'));
        let suffix = if present { "" } else { suffix };
        write_image(output, suffix, image, executable)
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
        self.with_claims_watched(program, &mut |_, _| {})
    }

    /// Inspect the placed claims and then the result of elision.
    fn with_claims_watched(&self, program: &Program, watch: Watch<'_>) -> Program {
        // Counting in place, a release gives up a cell's last field after
        // its block, in no stack; see `prepare::runtime_config`.
        let walks_borrow = self.code_space() == CodeSpace::Ample;
        crate::ir::insert_claims(program, self.word(), self.heap(), walks_borrow, watch)
    }

    /// Fit boundaries to [`Self::budget`] before legalizing target
    /// representations.
    /// Heap exhaustion exits with status 2. Custom runtime layouts must match
    /// the target.
    ///
    /// # Errors
    /// Reports invalid IR or an unsupported representation.
    fn prepare(&self, program: &Program) -> Result<Program, String> {
        prepare_watching(self, program, None, None, None)
    }

    /// [`Self::prepare`], passing the name of each of [`pass_names`] and the
    /// program it produced to `watch`. This materializes whole-program
    /// snapshots where normal preparation uses function-local buffers.
    ///
    /// # Errors
    /// Reports invalid IR or a representation this target cannot safely emit.
    fn prepare_watched(&self, program: &Program, watch: Watch<'_>) -> Result<Program, String> {
        prepare_watching(self, program, Some(watch), None, None)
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
        prepare_watching(self, program, None, Some(report), None)?;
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
        let instructions = self.instructions();
        for (op, results) in program
            .functions()
            .iter()
            .filter_map(crate::ir::Function::body)
            .flat_map(|body| program.walk_within(body))
        {
            accepts_op(name, word, instructions, program, op, results)?;
        }
        self.limits(program)
    }
}

fn accepts_op(
    name: &str,
    word: u16,
    instructions: Instructions,
    program: &Program,
    op: &Op,
    results: &[ValueId],
) -> Result<(), String> {
    if let Some(missing) = missing_instruction(name, word, instructions, op) {
        return Err(missing);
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

/// Why a target called `name` cannot run `op`, when it lacks an
/// instruction that `op` needs.
fn missing_instruction(
    name: &str,
    word: u16,
    instructions: Instructions,
    op: &Op,
) -> Option<String> {
    match *op {
        Op::Binary {
            op: crate::ir::Binary::ShiftUp | crate::ir::Binary::ShiftDown,
            ..
        } if instructions.shifts == RegisterShifts::Unavailable => {
            Some(format!("{name} shifts by a known distance only"))
        }
        Op::Select { .. } if !instructions.select => Some(format!(
            "{name} chooses by a branch, which preparation writes for a select"
        )),
        Op::Count { count, .. } if !instructions.counts.has(count.count) || count.bits > word => {
            Some(format!("{name} works out no {count} itself"))
        }
        Op::SwapBytes { bits, .. } if !instructions.swaps_bytes || bits > word => {
            Some(format!("{name} swaps no bytes itself"))
        }
        Op::Truncate { .. } if !instructions.truncates => {
            Some(format!("{name} truncates no float itself"))
        }
        Op::Compare {
            relation: crate::ir::Relation::FloatNotAbove(_),
            ..
        } if !instructions.floats => Some(format!("{name} compares no float itself")),
        _ => None,
    }
}

fn supports_external<T: Target + ?Sized>(target: &T, symbol_name: &str) -> bool {
    target.provides(symbol_name)
        || (target.instructions().digit_runs
            && crate::ir::natural::DIGIT_RUNS.contains(&symbol_name))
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

/// What performs the routine `name` in a target's table of them.
#[must_use]
pub fn find_routine<T: Copy>(table: &[(&'static str, T)], name: &str) -> Option<T> {
    table
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, performs)| performs)
}

/// Symbols enable profiling and let supporting targets chain frame pointers
/// and describe each function's site to a debugger.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SymbolTable {
    #[default]
    Omitted,
    Written,
}

/// Write `image` to the output path with `suffix` appended.
///
/// A program that is there already is replaced by another file, as it may be
/// running: Linux refuses to write to it, and macOS stops the program next
/// started from a file that changed.
///
/// # Errors
/// Reports what the filesystem refused.
pub fn write_image(
    output: &Path,
    suffix: &str,
    image: &[u8],
    executable: bool,
) -> io::Result<PathBuf> {
    let path = append(output, suffix);
    // A device or a link stays what it is.
    let is_replaced =
        executable && std::fs::symlink_metadata(&path).map_or(true, |existing| existing.is_file());
    if !is_replaced {
        write_file(&path, image, executable)?;
        return Ok(path);
    }
    let unfinished = append(&path, &format!(".{}.tmp", std::process::id()));
    let result = write_file(&unfinished, image, executable)
        .and_then(|()| std::fs::rename(&unfinished, &path));
    if result.is_err() {
        // What went wrong first is the error to report.
        let _ = std::fs::remove_file(&unfinished);
    }
    result.map(|()| path)
}

fn append(path: &Path, suffix: &str) -> PathBuf {
    let mut path = path.as_os_str().to_owned();
    path.push(suffix);
    PathBuf::from(path)
}

fn write_file(path: &Path, image: &[u8], executable: bool) -> io::Result<()> {
    std::fs::write(path, image)?;
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))?;
    }
    #[cfg(not(unix))]
    let _ = executable;
    Ok(())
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

    #[cfg(unix)]
    #[test]
    fn a_program_that_may_run_is_replaced_and_a_link_is_written_through() {
        use std::io::Read;

        let directory = std::env::temp_dir().join(format!("faun-image-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let program = write_image(&directory.join("program"), "", b"old", true).unwrap();
        let mut running = std::fs::File::open(&program).unwrap();
        write_image(&program, "", b"new", true).unwrap();
        let mut before = String::new();
        running.read_to_string(&mut before).unwrap();
        assert_eq!(before, "old");
        assert_eq!(std::fs::read(&program).unwrap(), b"new");

        let link = directory.join("link");
        std::os::unix::fs::symlink(&program, &link).unwrap();
        write_image(&link, "", b"through", true).unwrap();
        assert_eq!(std::fs::read(&program).unwrap(), b"through");

        // Nothing unfinished is left, also where the program cannot be put in place.
        let blocked = directory.join("missing").join("program");
        write_image(&blocked, "", b"new", true).unwrap_err();
        assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 2);
        std::fs::remove_dir_all(&directory).unwrap();
    }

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
