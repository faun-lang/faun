//! The `faun` command: check, build, run, test, or print a stage of a Faun
//! program for one of the targets this binary contains.
//!
//! This crate only parses arguments, knows which targets exist, and writes
//! the compiler's output. The compiler itself is the `faun-frontend` library
//! and the backends it passes Barb to.

mod args;
mod bundle;
mod fetch;

use std::fs;
use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::{Command as Process, ExitCode};

use args::{Color, Command, Invocation, OnWarnings, Reports, Stage};
use faun_aarch64_macos::Aarch64Macos;
use faun_armv6m_mkr1010::Armv6mMkr1010;
use faun_core::targets::{Favour, SymbolTable, Target};
use faun_frontend::diagnostic::Diagnostic;
use faun_frontend::packages::{DependencyScope, Packages};
use faun_frontend::platform::DebugMode;
use faun_frontend::{Comparison, Failure, Package, Reporting, Side, WithWarnings};
use faun_mos6502_sim65::{Mos6502Nes, Mos6502Sim65};
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64Linux;
use faun_x86_64_windows::X86_64Windows;
use fetch::Fetcher;

/// mimalloc takes a seventh fewer instructions than the system's allocator
/// for the whole compile. Its transparent huge pages are off: on a busy
/// machine the kernel spends longer compacting memory than the compile takes.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const TARGETS: [&dyn Target; 7] = [
    &X86_64Linux,
    &X86_64Windows,
    &Wasm32Wasi,
    &Mos6502Sim65,
    &Mos6502Nes,
    &Aarch64Macos,
    &Armv6mMkr1010,
];

const NATIVE: Option<&dyn Target> = if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
    Some(&X86_64Linux)
} else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
    Some(&Aarch64Macos)
} else if cfg!(all(target_arch = "x86_64", target_os = "windows")) {
    Some(&X86_64Windows)
} else {
    None
};

/// The passes recurse as deep as a program nests, and the main thread's few
/// megabytes would crash on a program nested thousands deep. The space is
/// only reserved: what recursion never reaches is never used.
const STACK: usize = 512 << 20;

static STANDARD: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/standard.snapshot"));

fn main() -> ExitCode {
    faun_frontend::use_standard_snapshot(STANDARD);
    std::thread::Builder::new()
        .name("faun".to_owned())
        .stack_size(STACK)
        .spawn(|| {
            let Invocation { command, reports } = args::parse();
            run_command(command, reports).unwrap_or_else(|diagnostic| {
                report_diagnostic(diagnostic, reports.color);
                ExitCode::FAILURE
            })
        })
        .expect("the compiler's thread starts")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

fn run_command(command: Command, reports: Reports) -> Result<ExitCode, Diagnostic> {
    match command {
        Command::Check { target, source } => {
            check(&source, target, reports).map(|()| ExitCode::SUCCESS)
        }
        Command::Build {
            target,
            source,
            output,
            favour,
            symbols,
            debug,
        } => check_package(&source, target, debug, reports)
            .and_then(|package| build(&source, package, target, &output, favour, symbols))
            .map(|()| ExitCode::SUCCESS),
        Command::Run {
            target,
            source,
            debug,
            args,
        } => run(&source, target, debug, &args, reports),
        Command::Test {
            target,
            source,
            debug,
        } => test(&source, target, debug, reports).map(|()| ExitCode::SUCCESS),
        Command::Emit {
            target,
            stage,
            source,
        } => emit(stage, &source, target).map(|()| ExitCode::SUCCESS),
        Command::Bundle {
            target,
            source,
            output,
        } => write_bundle(&source, &output, target).map(|()| ExitCode::SUCCESS),
        Command::Fetch { source } => fetch(&source).map(|()| ExitCode::SUCCESS),
        Command::Uses { source } => print_uses(&source).map(|()| ExitCode::SUCCESS),
    }
}

fn write_bundle(source: &Path, output: &Path, target: &dyn Target) -> Result<(), Diagnostic> {
    let written = bundle::bundle(source, output, target)?;
    println!("wrote {}", written.display());
    Ok(())
}

fn report_diagnostic(diagnostic: Diagnostic, color: Color) {
    let here = std::env::current_dir().and_then(fs::canonicalize);
    let diagnostic = match here {
        Ok(here) => diagnostic.relative_to(&here),
        Err(_) => diagnostic,
    };
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    let stderr = if io::stderr().is_terminal() {
        Stderr::Terminal
    } else {
        Stderr::Elsewhere
    };
    if is_colored(color, variable, stderr) {
        eprintln!("{}", diagnostic.colored());
    } else {
        eprintln!("{diagnostic}");
    }
}

/// `variable` returns only variables set to something. The precedence of
/// `CLICOLOR_FORCE` and `FORCE_COLOR` over `NO_COLOR` follows the `anstream`
/// crate, which cargo uses.
fn is_colored(
    color: Color,
    variable: impl Fn(&str) -> Option<std::ffi::OsString>,
    stderr: Stderr,
) -> bool {
    match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            let forced = ["CLICOLOR_FORCE", "FORCE_COLOR"]
                .into_iter()
                .any(|name| variable(name).is_some_and(|value| value != "0"));
            forced || (variable("NO_COLOR").is_none() && stderr == Stderr::Terminal)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stderr {
    Terminal,
    Elsewhere,
}

/// Reports the warnings before anything the output goes on to print.
fn report_warnings<T>(checked: WithWarnings<T>, reports: Reports) -> Result<T, Diagnostic> {
    let WithWarnings { output, warnings } = checked;
    let denied = reports.on_warnings == OnWarnings::Fail && !warnings.is_empty();
    for warning in warnings {
        report_diagnostic(warning, reports.color);
        eprintln!();
    }
    if denied {
        return Err(Diagnostic::new("the package has warnings")
            .note("`--deny-warnings` makes a warning a failure"));
    }
    Ok(output)
}

fn check_package(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    reports: Reports,
) -> Result<Package, Diagnostic> {
    let checked = faun_frontend::check_package_using(
        source,
        &faun_driver::platform(target).with_debug(debug),
        &resolve_packages(source)?,
    )?;
    report_warnings(checked, reports)
}

fn check(source: &Path, target: &dyn Target, reports: Reports) -> Result<(), Diagnostic> {
    check_package(source, target, DebugMode::Disabled, reports)?;
    println!("checked {}", source.display());
    Ok(())
}

fn build(
    source: &Path,
    package: Package,
    target: &dyn Target,
    output: &Path,
    favour: Favour,
    symbols: SymbolTable,
) -> Result<(), Diagnostic> {
    let Package::Application(barb) = package else {
        println!(
            "checked {}, a library with no `main!` to build",
            source.display()
        );
        return Ok(());
    };
    let image = faun_driver::compile_barb(*barb, target, favour, symbols)?;
    let written = write(target, &image, output)?;
    println!("wrote {}", written.display());
    Ok(())
}

/// A program stopped by a signal exits as a shell reports it: 128 plus the
/// signal's number.
fn run(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    args: &[std::ffi::OsString],
    reports: Reports,
) -> Result<ExitCode, Diagnostic> {
    let runner = find_runner(target)?;
    let checked = faun_frontend::lower_to_barb_using(
        source,
        &faun_driver::platform(target).with_debug(debug),
        &resolve_packages(source)?,
    )?;
    let barb = report_warnings(checked, reports)?;
    let image = faun_driver::compile_barb(barb, target, Favour::Speed, SymbolTable::Omitted)?;
    let name = image_name(source);
    let status = execute(target, runner, &Image::new(&name, &image), |program| {
        program.args(args).status()
    })?;
    if let Some(signal) = stopping_signal(status) {
        eprintln!("signal {signal} stopped the program");
        let shell = 128 + signal;
        let byte = u8::try_from(shell).unwrap_or(u8::MAX);
        return Ok(ExitCode::from(byte));
    }
    let code = status.code();
    let byte = code.and_then(|code| u8::try_from(code).ok());
    let exit = byte.map_or(ExitCode::FAILURE, ExitCode::from);
    Ok(exit)
}

#[cfg(unix)]
fn stopping_signal(status: std::process::ExitStatus) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    status.signal()
}

#[cfg(not(unix))]
fn stopping_signal(_status: std::process::ExitStatus) -> Option<i32> {
    None
}

fn test(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    reports: Reports,
) -> Result<(), Diagnostic> {
    let runner = find_runner(target)?;
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_tests_to_barb_using(
        source,
        &faun_driver::platform(target).with_debug(debug),
        &packages,
        Reporting::Each,
    )?;
    let mut tests = report_warnings(checked, reports)?;
    let count = tests.expectations.len();
    if count == 0 {
        println!("no expectations");
        return Ok(());
    }
    let barb = std::mem::take(&mut tests.barb);
    let image = faun_driver::compile_barb(barb, target, Favour::Speed, SymbolTable::Omitted)?;
    let name = image_name(source);
    let output = execute(target, runner, &Image::new(&name, &image), Process::output)?;
    // Standard output carries the expectations' records, so what the `dbg`s
    // wrote is on standard error, passed on unchanged.
    io::stderr().write_all(&output.stderr).ok();
    let results = tests
        .parse_output(&output.stdout)
        .map_err(Diagnostic::new)?;
    if !output.status.success() {
        report_failures(&results.failed, reports.color);
        // Each record is printed as its expectation ends, so the one after the
        // last record is the one that stopped.
        let status = format!("the program ended with {}", output.status);
        return Err(match tests.expectations.get(results.completed) {
            Some(running) => Diagnostic::new("this expectation stops the program")
                .at_location(running.location.clone())
                .note(status),
            None => Diagnostic::new("the expectations stop the program").note(status),
        });
    }
    report_summary(&results.failed, count, reports.color)
}

fn report_failures(failed: &[Failure<'_>], color: Color) {
    for failure in failed {
        let diagnostic = Diagnostic::new("this expectation is false");
        let expectation = failure.expectation;
        let mut diagnostic = diagnostic.at_location(expectation.location.clone());
        if let Some(definition) = &expectation.example_of {
            diagnostic = diagnostic.note(format!("it is an example of `{definition}`"));
        }
        match &failure.sides {
            Some(Comparison {
                left: Side::Shown(left),
                right: Side::Shown(right),
            }) => {
                diagnostic = diagnostic
                    .note(format!("left:  {left}"))
                    .note(format!("right: {right}"));
            }
            Some(
                Comparison {
                    left: Side::Unshown(ty),
                    ..
                }
                | Comparison {
                    right: Side::Unshown(ty),
                    ..
                },
            ) => {
                diagnostic =
                    diagnostic.note(format!("`{ty}` has no `to_str`, so neither side is shown"));
            }
            None => {}
        }
        report_diagnostic(diagnostic, color);
        eprintln!();
    }
}

fn report_summary(failed: &[Failure<'_>], count: usize, color: Color) -> Result<(), Diagnostic> {
    report_failures(failed, color);
    let counted = if count == 1 {
        "1 expectation".to_owned()
    } else {
        format!("{count} expectations")
    };
    let failures = failed.len();
    if failures == 0 {
        let verb = if count == 1 { "passes" } else { "pass" };
        println!("{counted} {verb}");
        return Ok(());
    }
    let verb = if failures == 1 { "fails" } else { "fail" };
    let message = format!("{failures} of {counted} {verb}");
    Err(Diagnostic::new(message))
}

/// An empty runner means the image runs natively.
fn find_runner(target: &dyn Target) -> Result<&'static [&'static str], Diagnostic> {
    if NATIVE.is_some_and(|native| native.name() == target.name()) {
        return Ok(&[]);
    }
    match target.name() {
        "x86_64-windows" => Ok(&["wine"]),
        "wasm32-wasi" => Ok(&["wasmtime", "run", "--dir", "."]),
        "mos6502-sim65" => Ok(&["sim65"]),
        "mos6502-nes" => Ok(&["Mesen"]),
        name => Err(
            Diagnostic::new(format!("{name} programs cannot run on this machine")).help(format!(
                "build the program instead: `faun build --target {name}`"
            )),
        ),
    }
}

struct Image<'a> {
    name: &'a str,
    bytes: &'a [u8],
}

impl<'a> Image<'a> {
    const fn new(name: &'a str, bytes: &'a [u8]) -> Self {
        Self { name, bytes }
    }
}

/// The package's name as a file name: its folder's where the entry is
/// `main.fn`, the entry's stem otherwise. A process list and the kernel's log
/// show a running program by this name.
fn image_name(source: &Path) -> String {
    let stem = source.file_stem().unwrap_or_default();
    let folder = (source.file_name() == Some("main.fn".as_ref()))
        .then(|| fs::canonicalize(source).ok())
        .flatten()
        .and_then(|entry| Some(entry.parent()?.file_name()?.to_owned()));
    let name = folder.as_deref().unwrap_or(stem).to_string_lossy();
    let safe: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.') {
                c
            } else {
                '-'
            }
        })
        .collect();
    if safe.trim_matches(['-', '.']).is_empty() {
        "program".to_owned()
    } else {
        safe.trim_start_matches(['-', '.']).to_owned()
    }
}

fn execute<T>(
    target: &dyn Target,
    runner: &[&str],
    image: &Image<'_>,
    start: impl FnOnce(&mut Process) -> io::Result<T>,
) -> Result<T, Diagnostic> {
    let directory = std::env::temp_dir().join(format!("faun-run-{}", std::process::id()));
    fs::create_dir_all(&directory).map_err(|error| file_error("create", &directory, &error))?;
    let outcome = write(target, image.bytes, &directory.join(image.name)).and_then(|program| {
        let (command, options) = runner
            .split_first()
            .map_or((program.as_path(), &[][..]), |(bin, flags)| {
                (Path::new(bin), flags)
            });
        let mut process = Process::new(command);
        if !runner.is_empty() {
            process.args(options).arg(&program);
        }
        start(&mut process).map_err(|error| {
            let diagnostic = file_error("run", command, &error);
            // A missing runner is the likeliest failure, and its name alone
            // does not say what it was for.
            if runner.is_empty() || error.kind() != io::ErrorKind::NotFound {
                return diagnostic;
            }
            let runner = command.display();
            diagnostic
                .note(format!("{} programs run in `{runner}`", target.name()))
                .help(format!("install `{runner}`, and add it to the `PATH`"))
        })
    });
    fs::remove_dir_all(&directory).map_err(|error| file_error("remove", &directory, &error))?;
    outcome
}

fn emit(stage: Stage, source: &Path, target: &dyn Target) -> Result<(), Diagnostic> {
    let barb = faun_frontend::lower_to_barb_using(
        source,
        &faun_driver::platform(target),
        &resolve_packages(source)?,
    )?
    .output;
    let barb = faun_driver::optimize(barb, target);
    let machine = || faun_driver::lower_to_machine_ir(&barb, target);
    let text = match stage {
        Stage::Barb => barb.render(),
        Stage::Machine => machine()?.render(),
        Stage::Claims => faun_core::ir::elide_claims(
            &faun_core::ir::place_claims(&machine()?, target.word(), target.heap()),
            target.word(),
        )
        .render(),
        Stage::Target => target.render(&target.prepare(&machine()?).map_err(Diagnostic::new)?),
    };
    print!("{text}");
    Ok(())
}

fn resolve_packages(source: &Path) -> Result<Packages, Diagnostic> {
    Fetcher::new()?.resolve(source)
}

fn fetch(source: &Path) -> Result<(), Diagnostic> {
    let mut fetcher = Fetcher::new()?;
    let packages = fetcher.resolve(source)?;
    let urls = packages
        .tree
        .iter()
        .filter(|used| !used.shown && faun_frontend::packages::PackageUrl::is_url(&used.written))
        .count();
    println!("{urls} URL dependencies, {} downloaded", fetcher.downloaded);
    Ok(())
}

fn print_uses(source: &Path) -> Result<(), Diagnostic> {
    let packages = resolve_packages(source)?;
    println!("{}", source.display());
    for used in &packages.tree {
        let indent = "  ".repeat(used.depth + 1);
        let tests = if used.scope == DependencyScope::Tests {
            " (tests)"
        } else {
            ""
        };
        let chosen = used
            .chosen
            .map(|version| format!(" (uses {version})"))
            .unwrap_or_default();
        let shown = if used.shown { " (shown above)" } else { "" };
        println!(
            "{indent}{}: {}{tests}{chosen}{shown}",
            used.name, used.written
        );
    }
    Ok(())
}

fn write(target: &dyn Target, image: &[u8], output: &Path) -> Result<PathBuf, Diagnostic> {
    target
        .write(image, output)
        .map_err(|error| file_error("write", output, &error))
}

fn file_error(action: &str, path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot {action} `{}`: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::{Color, Stderr, image_name, is_colored};
    use std::ffi::OsString;
    use std::path::Path;

    #[test]
    fn image_is_named_after_its_package() {
        let folder = std::env::temp_dir().join(format!("tree map {}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let entry = folder.join("main.fn");
        std::fs::write(&entry, "").unwrap();
        let named = format!("tree-map-{}", std::process::id());
        assert_eq!(image_name(&entry), named);
        std::fs::remove_dir_all(&folder).unwrap();

        for (source, name) in [
            ("examples/nbody.fn", "nbody"),
            ("a b/sum of $x.fn", "sum-of--x"),
            ("../.hidden.fn", "hidden"),
            ("-.fn", "program"),
            ("missing/main.fn", "main"),
        ] {
            assert_eq!(image_name(Path::new(source)), name, "{source}");
        }
    }

    #[test]
    fn flag_and_env_set_colour() {
        let set = |names: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                names
                    .iter()
                    .find(|(set, _)| *set == name)
                    .map(|(_, value)| OsString::from(value))
            }
        };
        assert!(is_colored(Color::Auto, set(&[]), Stderr::Terminal));
        assert!(!is_colored(Color::Auto, set(&[]), Stderr::Elsewhere));
        assert!(!is_colored(
            Color::Auto,
            set(&[("NO_COLOR", "1")]),
            Stderr::Terminal
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("CLICOLOR_FORCE", "1")]),
            Stderr::Elsewhere
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")]),
            Stderr::Elsewhere
        ));
        assert!(!is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "0")]),
            Stderr::Elsewhere
        ));
        assert!(is_colored(
            Color::Always,
            set(&[("NO_COLOR", "1")]),
            Stderr::Elsewhere
        ));
        assert!(!is_colored(
            Color::Never,
            set(&[("FORCE_COLOR", "1")]),
            Stderr::Terminal
        ));
    }
}
