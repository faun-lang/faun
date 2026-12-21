//! Dispatch Faun commands and handle their inputs and outputs.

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
mod diff;
mod docs;
mod emit;
mod fetch;
mod report;
mod runner;
mod stack;
mod targets;
mod timing;

use std::path::Path;
use std::process::ExitCode;

use args::{Command, Invocation, Reports};
use diagnostics::{report_diagnostic, report_tests, report_warnings};
use faun_frontend::diagnostic::Diagnostic;
use faun_frontend::packages::{DependencyScope, Packages};
use faun_frontend::platform::{DebugMode, Platform};
use faun_frontend::{Package, Reporting};
use faun_machine::targets::{SymbolTable, Target};
use fetch::Fetcher;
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
            debug,
        } => test(&source, target, debug, reports)?,
        Command::Diff(command) => diff::diff(&command)?,
        Command::Time { source, target } => timing::time(&source, target, reports)?,
        Command::ListPasses => emit::list_passes(),
        Command::Emit(command) => emit::emit(&command)?,
        Command::Report(command) => return report::report(command, reports),
        Command::Bundle {
            target,
            source,
            output,
        } => write_bundle(&source, &output, target)?,
        Command::Docs(command) => write_docs(&command, reports)?,
        Command::Fetch { source } => fetch(&source)?,
        Command::Uses { source } => print_uses(&source)?,
    }
    Ok(ExitCode::SUCCESS)
}

fn write_bundle(source: &Path, output: &Path, target: &dyn Target) -> Result<(), Diagnostic> {
    let written = bundle::bundle(source, output, target)?;
    println!("wrote {}", written.display());
    Ok(())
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
    println!("wrote {}", output.join("index.html").display());
    Ok(())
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
    println!("checked {}", source.display());
    Ok(())
}

fn build(
    source: &Path,
    target: &dyn Target,
    debug: DebugMode,
    output: &Path,
    symbols: SymbolTable,
    reports: Reports,
) -> Result<(), Diagnostic> {
    let platform = faun_driver::platform(target).with_debug(debug);
    // The debug information a target writes with symbols says where source
    // defines each function.
    let platform = match symbols {
        SymbolTable::Written => platform.with_source_locations(),
        SymbolTable::Omitted => platform,
    };
    let package = check_package(source, &platform, reports)?;
    let Package::Application(barb) = package else {
        println!(
            "checked {}, a library with no `main!` to build",
            source.display()
        );
        return Ok(());
    };
    let image = faun_driver::compile_barb(*barb, target, symbols)?;
    let written = runner::write(target, &image, output)?;
    println!("wrote {}", written.display());
    Ok(())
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
    target: &dyn Target,
    debug: DebugMode,
    reports: Reports,
) -> Result<(), Diagnostic> {
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target).with_debug(debug);
    let packages = resolve_packages(source)?;
    let checked =
        faun_frontend::lower_tests_to_barb_using(source, &platform, packages, Reporting::Each)?;
    let mut tests = report_warnings(checked, reports)?;
    if tests.expectations.is_empty() {
        println!("no expectations");
        return Ok(());
    }
    let barb = std::mem::take(&mut tests.barb);
    let image = faun_driver::compile_barb(barb, target, SymbolTable::Omitted)?;
    let output = runner.output(source, &image)?;
    report_tests(&tests, &output, reports.color)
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
