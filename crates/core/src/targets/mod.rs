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
use crate::ir::{Budget, Class, Layout, Op, Program, RegisterShifts, Returns, ValueId};

/// Check that entry parameters match the process startup convention.
///
/// # Errors
/// Names the first parameter that startup cannot supply.
pub fn startup_parameters(program: &Program, machine: &str) -> Result<(), String> {
    let entry = program.entry();
    for (at, name) in program.parameter_names(entry).enumerate() {
        if ![(0, "argc"), (1, "argv")].contains(&(at, name)) {
            return Err(format!(
                "{machine} cannot supply entry parameter {at} `{name}`"
            ));
        }
    }
    Ok(())
}

/// Choose speed or size where a build can trade one for the other.
/// Size builds compare the images with and without a sequence join routine.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Favour {
    #[default]
    Speed,
    Size,
}

/// The routines a host's streams, files, exit, heap and arguments take,
/// whether the machine has a kernel to ask or a simulator's hooks: what a
/// target provides unless it says otherwise.
pub const STREAMS: &[&str] = &[
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
    "stop",
    "write_fd!",
    "read_fd!",
    "open_at!",
    "write!",
    "read_byte!",
    "grow",
    "argc",
    "argv",
];

/// The streams' routines, the generator's and the clocks': what a target
/// with an operating system to ask for cryptographically secure bytes and
/// the time provides.
pub const HOSTED: &[&str] = &[
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
    "stop",
    "write_fd!",
    "read_fd!",
    "open_at!",
    "write!",
    "read_byte!",
    "grow",
    "argc",
    "argv",
    "random_fill!",
    "random!",
    "clock_now!",
    "clock_sleep!",
];

/// What a hosted target provides, with the command line as Windows passes it
/// in place of separate arguments.
pub const WINDOWS: &[&str] = &[
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
    "stop",
    "write_fd!",
    "read_fd!",
    "open_at!",
    "write!",
    "read_byte!",
    "grow",
    "random_fill!",
    "random!",
    "clock_now!",
    "clock_sleep!",
    "command_line",
    "command_line!",
    "console_read!",
    "read_console!",
];

/// What a hosted target provides, and Linux's sockets and poller.
pub const LINUX: &[&str] = &[
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
    "stop",
    "write_fd!",
    "read_fd!",
    "open_at!",
    "write!",
    "read_byte!",
    "grow",
    "argc",
    "argv",
    "random_fill!",
    "random!",
    "clock_now!",
    "clock_sleep!",
    "socket_open!",
    "socket_listen!",
    "socket_accept!",
    "fd_control!",
    "socket_option!",
    "socket_bind!",
    "socket_send!",
    "poller_open!",
    "poller_control!",
    "poller_wait!",
    "socket_close!",
    "listener_close!",
    "poller_close!",
    "stream_held!",
    "listener_held!",
    "setsockopt!",
    "bind!",
    "sendto!",
    "epoll_ctl!",
    "epoll_wait!",
    "signal_mask!",
    "signal_fd!",
    "signal_action!",
    "rt_sigprocmask!",
    "signalfd4!",
    "sigaction!",
];

/// A backend supplies everything below the IR.
/// Shared preparation checks representation before target-specific ABI and
/// image checks.
pub trait Target: fmt::Debug {
    fn name(&self) -> &'static str;

    /// Unbounded naturals are legalized separately from fixed widths.
    fn word(&self) -> u16;

    /// The address width defaults to a word. See
    /// [`crate::platform::Routines::with_address`].
    fn address(&self) -> u16 {
        self.word()
    }

    fn provides(&self) -> &'static [&'static str] {
        STREAMS
    }

    fn floats(&self) -> bool {
        false
    }

    /// Unsupported bit counts use the definition's body.
    fn counts(&self) -> barb::Counts {
        barb::Counts::NONE
    }

    fn routines(&self) -> crate::platform::Routines {
        let runs = self.runs_digits().then_some(crate::ir::natural::DIGIT_RUNS);
        let names: Vec<&str> = self
            .provides()
            .iter()
            .copied()
            .chain(runs.into_iter().flatten())
            .collect();
        let routines = crate::platform::Routines::builtin()
            .only(&names)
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
    fn emit_with(&self, program: &Program, favour: Favour, symbols: SymbolTable) -> Vec<u8> {
        let _ = (favour, symbols);
        self.emit(program)
    }

    /// Write the image at the output path using the target's file layout.
    ///
    /// # Errors
    /// Reports what the filesystem refused.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, false)
    }

    /// Render the prepared machine IR if the target has no readable image
    /// format.
    fn render(&self, program: &Program) -> String {
        program.render()
    }

    /// Check ABI, logical entry, and representation limits after scalar class
    /// checks.
    ///
    /// # Errors
    /// Names an unsupported target-specific program shape.
    fn limits(&self, _program: &Program) -> Result<(), String> {
        Ok(())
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

    /// What to favour in the shared runtime when a build asks for `asked`. A
    /// target short of room for code always favours size.
    fn runtime_favour(&self, asked: Favour) -> Favour {
        asked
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

    /// A target that keeps digit carry in its flags provides
    /// [`crate::ir::natural::DIGIT_RUNS`].
    fn runs_digits(&self) -> bool {
        false
    }

    /// Prepare once, then accept and emit that same scalar program.
    ///
    /// # Errors
    /// Reports invalid IR, unsupported representations or target constraints.
    fn compile_machine_ir(&self, program: &Program) -> Result<Vec<u8>, String> {
        self.compile_machine_ir_with(program, Favour::Speed, SymbolTable::Omitted)
    }

    /// [`Self::compile_machine_ir`], favouring speed or size where they
    /// pull apart, with symbols as [`Self::emit_with`] writes them.
    ///
    /// # Errors
    /// Reports invalid IR, unsupported representations or target constraints.
    fn compile_machine_ir_with(
        &self,
        program: &Program,
        favour: Favour,
        symbols: SymbolTable,
    ) -> Result<Vec<u8>, String> {
        let image = self.emit_with(&self.prepare_favouring(program, favour)?, favour, symbols);
        if favour == Favour::Speed {
            return Ok(image);
        }
        // The smaller sequence join strategy depends on how often a program
        // joins.
        let faster = self.emit_with(
            &prepare_counting(self, program, Favour::Speed, ReferenceCounts::Calls)?,
            Favour::Size,
            symbols,
        );
        Ok(if faster.len() < image.len() {
            faster
        } else {
            image
        })
    }

    /// Fit boundaries to [`Self::budget`] before legalizing target
    /// representations.
    /// Heap exhaustion exits with status 2. Custom runtime layouts must match
    /// the target.
    ///
    /// # Errors
    /// Reports invalid IR or an unsupported representation.
    fn prepare(&self, program: &Program) -> Result<Program, String> {
        self.prepare_favouring(program, Favour::Speed)
    }

    /// [`Self::prepare`], favouring speed or size where they pull apart.
    ///
    /// # Errors
    /// Reports invalid IR or a representation this target cannot safely emit.
    fn prepare_favouring(&self, program: &Program, favour: Favour) -> Result<Program, String> {
        let reference_counts = if favour == Favour::Speed {
            ReferenceCounts::Inline
        } else {
            ReferenceCounts::Calls
        };
        prepare_counting(self, program, favour, reference_counts)
    }

    /// Acceptance checks widths using this target's word size.
    ///
    /// # Errors
    /// Names the first unsupported value or operation.
    fn accepts(&self, program: &Program) -> Result<(), String> {
        let (name, word) = (self.name(), self.word());
        let layout = Layout { word_bits: word };
        accepts_layout(name, layout, program)?;
        for at in 0..program.values_count() {
            let class = program.class(ValueId::at(at));
            accepts_class(name, word, class)?;
        }
        for &class in signature_classes(program) {
            accepts_class(name, word, class)?;
        }
        accepts_externals(self, program)?;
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

fn runtime_config(
    target: &(impl Target + ?Sized),
    favour: Favour,
    reference_counts: ReferenceCounts,
) -> crate::ir::natural::Config {
    let speed = target.runtime_favour(favour) == Favour::Speed;
    crate::ir::natural::Config {
        word_bits: target.word(),
        heap: target.heap(),
        inline_small: speed,
        // The call for reference counts is smaller than the inline common case.
        reference_counts: if speed {
            reference_counts
        } else {
            ReferenceCounts::Calls
        },
        join_routines: speed && target.budget().carries(6, 2),
        digit_runs: target.runs_digits(),
        size_classes: speed,
        word_access: target.word_access(),
    }
}

fn prepare_counting<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    favour: Favour,
    reference_counts: ReferenceCounts,
) -> Result<Program, String> {
    crate::ir::validate(program)?;
    let register_shifts = if target.shifts_by_register() {
        RegisterShifts::Supported
    } else {
        RegisterShifts::Unavailable
    };
    let program = &crate::ir::expand_shifts(program, target.word(), register_shifts);
    let program = &crate::ir::split(program, target.word());
    crate::ir::validate(program).map_err(|error| format!("after splitting: {error}"))?;
    let program = &crate::ir::fit(program, target.budget());
    let program = &crate::ir::merge_ifs(program, target.budget().transfers());
    let compared = crate::ir::lower_word_comparisons(program, target.word());
    let mut prepared = crate::ir::legalize(
        compared.as_ref().unwrap_or(program),
        runtime_config(target, favour, reference_counts),
    )?;
    // Known word constants need the target width even without layout-dependent
    // runtime objects.
    let word_bits = target.word();
    prepared.bind_layout(Layout { word_bits })?;
    // Targets without a double-width multiply use half-word products.
    let prepared = if target.multiplies_wide() {
        prepared
    } else {
        crate::ir::expand_high_products(&prepared, target.word())
    };
    // Targets without register shifts move natural digits one bit at a time.
    let prepared = if target.shifts_by_register() {
        prepared
    } else {
        crate::ir::expand_shifts(&prepared, target.word(), RegisterShifts::Unavailable)
    };
    let prepared = crate::ir::optimize(&prepared);
    let prepared = crate::ir::steady(&prepared);
    let prepared = crate::ir::rotate(&prepared);
    crate::ir::validate(&prepared).map_err(|error| format!("after rotating loops: {error}"))?;
    target.accepts(&prepared)?;
    Ok(prepared)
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
    target.provides().contains(&symbol_name)
        || (target.runs_digits() && crate::ir::natural::DIGIT_RUNS.contains(&symbol_name))
}

fn accepts_externals<T: Target + ?Sized>(target: &T, program: &Program) -> Result<(), String> {
    let (name, word) = (target.name(), target.word());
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
        let routine = routines
            .get(symbol_name)
            .filter(|_| supports_external(target, symbol_name))
            .ok_or_else(|| format!("{name} does not provide a routine named `{symbol_name}`"))?;
        let classes_agree = |left: &[Class], right: &[Class]| {
            left.iter()
                .map(|&c| abi_class(c, word))
                .eq(right.iter().map(|&c| abi_class(c, word)))
        };
        if !classes_agree(
            program.signature(function.params),
            &in_words(&routine.parameter_classes(), word),
        ) || !classes_agree(
            program.signature(function.returns.classes()),
            &in_words(routine.result_class().as_slice(), word),
        ) || matches!(function.returns, Returns::Never) == routine.can_return()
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

fn in_words(classes: &[Class], word: u16) -> Vec<Class> {
    classes
        .iter()
        .flat_map(|&class| match class.width() {
            Some(bits) if bits > word => vec![Class::Word; usize::from(bits.div_ceil(word))],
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

fn accepts_class(name: &str, word: u16, class: Class) -> Result<(), String> {
    if matches!(class, Class::Cell | Class::Buffer) {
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
        && bits > word
    {
        return Err(format!(
            "{name} requires a single {word}-bit word here, but this value needs {bits} bits"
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

/// A program can reach only the routines offered by its own target.
#[cfg(test)]
mod reading {
    use super::*;

    #[test]
    fn checks_external_contracts_against_target() {
        let spartan = tests::Spartan.routines();
        assert!(spartan.get("exit!").is_some());
        assert!(
            spartan.get("write!").is_none(),
            "one it does not answer for"
        );
        assert!(
            crate::platform::Routines::builtin().get("write!").is_some(),
            "which something else does"
        );
    }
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
    pub(super) struct Spartan;

    impl Target for Spartan {
        fn name(&self) -> &'static str {
            "spartan"
        }

        fn word(&self) -> u16 {
            32
        }

        fn provides(&self) -> &'static [&'static str] {
            &["exit!"]
        }

        fn emit(&self, _: &Program) -> Vec<u8> {
            Vec::new()
        }
    }

    #[test]
    fn rejects_abstract_cells_during_raw_emission() {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| {
            let field = b.constant(Class::Word, 1);
            let word = b.shape(&[Class::Word]);
            b.cell(0, word, &[field]);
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

        let error = try_emit("write!").unwrap_err();
        assert!(
            error.contains("spartan does not provide a routine named `write!`"),
            "{error}"
        );
    }
}
