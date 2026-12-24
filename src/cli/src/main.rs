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
        _: crate::OnWarnings,
    ) -> Result<(), faun_diagnostics::Diagnostic> {
        Err(faun_diagnostics::commands::no_census())
    }
}
mod diagnostics;
mod docs;
mod emit;
mod output;
mod runner;
mod stack;
mod targets;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use args::{Command, Invocation, OnWarnings};
use diagnostics::{report_diagnostic, report_tests, report_warnings};
use faun_diagnostics::Diagnostic;
use faun_diagnostics::commands::mistyped_file;
use faun_driver::Ran;
use faun_fetch::Fetcher;
use faun_frontend::packages::Packages;
use faun_frontend::platform::Platform;
use faun_frontend::{Package, Reporting, Selection};
use faun_machine::targets::{SymbolTable, Target};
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
    let Invocation {
        command,
        on_warnings,
    } = args::parse();
    let result = run_command(command, on_warnings);
    result.unwrap_or_else(|diagnostic| {
        report_diagnostic(diagnostic);
        ExitCode::FAILURE
    })
}

fn run_command(command: Command, on_warnings: OnWarnings) -> Result<ExitCode, Diagnostic> {
    match command {
        Command::Check { target, source } => check(&source, target, on_warnings)?,
        Command::Build {
            target,
            source,
            output,
            symbols,
        } => build(&source, target, &output, symbols, on_warnings)?,
        Command::Census(options) => census::run(&options, on_warnings)?,
        Command::Run {
            target,
            source,
            args,
        } => return run(&source, target, &args, on_warnings),
        Command::Test {
            target,
            source,
            only,
        } => test(&source, only.as_ref(), target, on_warnings)?,
        Command::ListPasses => emit::list_passes()?,
        Command::Emit(command) => emit::emit(&command)?,
        Command::Bundle {
            target,
            source,
            output,
        } => write_bundle(&source, &output, target)?,
        Command::Docs(command) => write_docs(&command, on_warnings)?,
        Command::Fetch { source } => fetch(&source)?,
    }
    Ok(ExitCode::SUCCESS)
}

fn write_bundle(source: &Path, output: &Path, target: &dyn Target) -> Result<(), Diagnostic> {
    let written = bundle::bundle(source, output, target)?;
    print_line(format_args!("wrote {}", written.display()))
}

fn write_docs(command: &args::DocsCommand, on_warnings: OnWarnings) -> Result<(), Diagnostic> {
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
    report_warnings(
        faun_frontend::lower_checked(checked, &platform)?,
        on_warnings,
    )?;
    let program = faun_frontend::load_program(source, &platform, resolve_packages(source)?)?;
    let sources = source_links(source, source_url.as_deref());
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
        on_warnings,
    )?;
    print_line(format_args!(
        "wrote {}",
        output.join("index.html").display()
    ))
}

fn source_links(source: &Path, url: Option<&str>) -> Option<docs::SourceLinks> {
    let root = source
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    url.map_or_else(
        || docs::SourceLinks::derived(root),
        |url| Some(docs::SourceLinks::given(root, url)),
    )
}

fn check_package(
    source: &Path,
    platform: &Platform,
    on_warnings: OnWarnings,
) -> Result<Package, Diagnostic> {
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::check_package_using(source, platform, packages)?;
    report_warnings(checked, on_warnings)
}

fn check(source: &Path, target: &dyn Target, on_warnings: OnWarnings) -> Result<(), Diagnostic> {
    check_package(source, &faun_driver::platform(target), on_warnings)?;
    print_line(format_args!("checked {}", source.display()))
}

fn build(
    source: &Path,
    target: &dyn Target,
    output: &Path,
    symbols: SymbolTable,
    on_warnings: OnWarnings,
) -> Result<(), Diagnostic> {
    runner::keep_sources(source, output)?;
    let platform = faun_driver::platform(target);
    // The debug information a target writes with symbols says where source
    // defines each function.
    let platform = match symbols {
        SymbolTable::Written => platform.with_source_locations(),
        SymbolTable::Omitted => platform,
    };
    let package = check_package(source, &platform, on_warnings)?;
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
    args: &[std::ffi::OsString],
    on_warnings: OnWarnings,
) -> Result<ExitCode, Diagnostic> {
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target).with_debug();
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_to_barb_using(source, &platform, packages)?;
    let barb = report_warnings(checked, on_warnings)?;
    let image = faun_driver::compile_barb(barb, target, SymbolTable::Omitted)?;
    runner.run(source, &image, args)
}

fn test(
    source: &Path,
    only: Option<&Selection>,
    target: &dyn Target,
    on_warnings: OnWarnings,
) -> Result<(), Diagnostic> {
    let runner = Runner::for_target(target)?;
    let platform = faun_driver::platform(target).with_debug();
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_tests_to_barb_using(
        source,
        &platform,
        packages,
        only,
        Reporting::Each,
    )?;
    let tests = report_warnings(checked, on_warnings)?;
    let report = faun_driver::test(tests, &platform, target, |image| {
        let output = runner.output(source, image)?;
        let failed = !output.status.success();
        Ok(Ran {
            stdout: output.stdout,
            stderr: output.stderr,
            failed_with: failed.then(|| output.status.to_string()),
        })
    })?;
    report_tests(report)
}

fn resolve_packages(source: &Path) -> Result<Packages, Diagnostic> {
    Fetcher::new()?
        .resolve(source)
        .map_err(|error| match file_with_suffix(source) {
            Some(file) => mistyped_file(error, &file),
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
