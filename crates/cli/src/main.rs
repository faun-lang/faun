//! Dispatch Faun commands and handle their inputs and outputs.

#![warn(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "`println!` panics where nothing reads it: use `output`"
)]

mod args;
mod bundle;
#[cfg(target_os = "linux")]
mod census;
#[cfg(not(target_os = "linux"))]
mod census {
    pub(crate) fn run(
        _: &crate::args::CensusCommand,
        _: crate::Reports,
    ) -> Result<(), faun_frontend::Diagnostic> {
        Err(faun_frontend::Diagnostic::new(
            "census requires x86_64-linux",
        ))
    }
}
mod diagnostics;
mod docs;
mod emit;
mod fetch;
mod output;
mod runner;
mod stack;
mod targets;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use args::{Command, Invocation, Reports};
use diagnostics::{report_diagnostic, report_tests, report_warnings};
use faun_frontend::diagnostic::Diagnostic;
use faun_frontend::packages::Packages;
use faun_frontend::platform::{DebugMode, Platform};
use faun_frontend::{Package, Reporting, Selection};
use faun_machine::targets::{SymbolTable, Target};
use fetch::Fetcher;
use output::print_line;
use runner::Runner;

/// mimalloc takes a seventh fewer instructions than the system's allocator
/// for the whole compile. Its transparent huge pages are off: on a busy
/// machine the kernel spends longer compacting memory than the compile takes.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> ExitCode {
    faun_driver::load_standard();
    stack::run(run_cli)
}

fn run_cli() -> ExitCode {
    let Invocation { command, reports } = args::parse();
    let result = run_command(command, reports);
    result.unwrap_or_else(|diagnostic| {
        report_diagnostic(diagnostic, reports.color);
        ExitCode::FAILURE
    })
}

fn run_command(command: Command, reports: Reports) -> Result<ExitCode, Diagnostic> {
    match command {
        Command::Check { target, source } => check(&source, target, reports)?,
        Command::Build {
            target,
            source,
            output,
            symbols,
            debug,
        } => build(&source, target, debug, &output, symbols, reports)?,
        Command::Census(options) => census::run(&options, reports)?,
        Command::Run {
            target,
            source,
            debug,
            args,
        } => return run(&source, target, debug, &args, reports),
        Command::Test {
            target,
            source,
            only,
            debug,
        } => test(&source, only.as_ref(), target, debug, reports)?,
        Command::ListPasses => emit::list_passes()?,
        Command::Emit(command) => emit::emit(&command)?,
        Command::Bundle {
            target,
            source,
            output,
        } => write_bundle(&source, &output, target)?,
        Command::Docs(command) => write_docs(&command, reports)?,
        Command::Fetch { source } => fetch(&source)?,
    }
    Ok(ExitCode::SUCCESS)
}

fn write_bundle(source: &Path, output: &Path, target: &dyn Target) -> Result<(), Diagnostic> {
    let written = bundle::bundle(source, output, target)?;
    print_line(format_args!("wrote {}", written.display()))
}

fn write_docs(command: &args::DocsCommand, reports: Reports) -> Result<(), Diagnostic> {
    let args::DocsCommand {
        target,
        source,
        output,
        source_url,
        home_url,
    } = command;
    let platform = faun_driver::platform(*target);
    let resolved = faun_frontend::resolve_package(source, &platform, resolve_packages(source)?)?;
    let checked = faun_frontend::check_resolved(resolved)?;
    let inferred = docs::inferred(&checked);
    report_warnings(faun_frontend::lower_checked(checked, &platform)?, reports)?;
    let program = faun_frontend::load_program(source, &platform, resolve_packages(source)?)?;
    let root = source
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let sources = source_url.as_deref().map_or_else(
        || docs::SourceLinks::derived(root),
        |url| Some(docs::SourceLinks::given(root, url)),
    );
    let warnings = docs::write(
        &program,
        &inferred,
        output,
        sources.as_ref(),
        home_url.as_deref(),
    )?;
    report_warnings(
        faun_frontend::WithWarnings {
            output: (),
            warnings,
        },
        reports,
    )?;
    print_line(format_args!(
        "wrote {}",
        output.join("index.html").display()
    ))
}

fn check_package(
    source: &Path,
    platform: &Platform,
    reports: Reports,
) -> Result<Package, Diagnostic> {
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::check_package_using(source, platform, packages)?;
    report_warnings(checked, reports)
}

fn check(source: &Path, target: &dyn Target, reports: Reports) -> Result<(), Diagnostic> {
    check_package(source, &faun_driver::platform(target), reports)?;
    print_line(format_args!("checked {}", source.display()))
}

fn build(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    output: &Path,
    symbols: SymbolTable,
    reports: Reports,
) -> Result<(), Diagnostic> {
    runner::keep_sources(source, output)?;
    let platform = faun_driver::platform(target).with_debug(debug);
    // The debug information a target writes with symbols says where source
    // defines each function.
    let platform = match symbols {
        SymbolTable::Written => platform.with_source_locations(),
        SymbolTable::Omitted => platform,
    };
    let package = check_package(source, &platform, reports)?;
    let Package::Application(barb) = package else {
        return print_line(format_args!(
            "checked {}, a library with no `main!` to build",
            source.display()
        ));
    };
    let image = faun_driver::compile_barb(*barb, target, symbols)?;
    let written = runner::write(target, &image, output)?;
    print_line(format_args!("wrote {}", written.display()))
}

fn run(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    args: &[std::ffi::OsString],
    reports: Reports,
) -> Result<ExitCode, Diagnostic> {
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target).with_debug(debug);
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_to_barb_using(source, &platform, packages)?;
    let barb = report_warnings(checked, reports)?;
    let image = faun_driver::compile_barb(barb, target, SymbolTable::Omitted)?;
    runner.run(source, &image, args)
}

fn test(
    source: &Path,
    only: Option<&Selection>,
    target: &dyn Target,
    debug: DebugMode,
    reports: Reports,
) -> Result<(), Diagnostic> {
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target).with_debug(debug);
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_tests_to_barb_using(
        source,
        &platform,
        packages,
        only,
        Reporting::Each,
    )?;
    let mut tests = report_warnings(checked, reports)?;
    if tests.expectations.is_empty() {
        return print_line("no expectations");
    }
    let barb = std::mem::take(&mut tests.barb);
    let image = faun_driver::compile_barb(barb, target, SymbolTable::Omitted)?;
    let output = runner.output(source, &image)?;
    report_tests(tests, &output, reports.color, |tests, failed| {
        let mut explained = tests.explain(failed, &platform)?;
        let barb = std::mem::take(&mut explained.barb);
        let image = faun_driver::compile_barb(barb, target, SymbolTable::Omitted)?;
        // An `inspect` may stop the program, so read what there is.
        let output = runner.output(source, &image)?;
        Ok(explained.read(&output.stdout))
    })
}

fn resolve_packages(source: &Path) -> Result<Packages, Diagnostic> {
    Fetcher::new()?
        .resolve(source)
        .map_err(|error| match file_with_suffix(source) {
            Some(file) => error.help(format!("did you mean `{}`?", file.display())),
            None => error,
        })
}

/// `hello.fn` where the path given is `hello` and only the file is there.
fn file_with_suffix(source: &Path) -> Option<PathBuf> {
    let mut path = source.as_os_str().to_owned();
    path.push(".fn");
    let file = PathBuf::from(path);
    (!source.exists() && file.is_file()).then_some(file)
}

fn fetch(source: &Path) -> Result<(), Diagnostic> {
    let mut fetcher = Fetcher::new()?;
    let packages = fetcher.resolve(source)?;
    print_line(source.display())?;
    for used in &packages.tree {
        let indent = "  ".repeat(used.depth + 1);
        let chosen = used
            .chosen
            .map(|version| format!(" (uses {version})"))
            .unwrap_or_default();
        let shown = if used.shown { " (shown above)" } else { "" };
        print_line(format_args!(
            "{indent}{}: {}{chosen}{shown}",
            used.name, used.written
        ))?;
    }
    print_line(format_args!("{} downloaded", fetcher.downloaded))
}
