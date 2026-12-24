//! The frontend checks packages and lowers applications and tests to Barb.
//!
//! Start with [`check_package`] or [`lower_tests_to_barb`].
//! To inspect intermediate results, use [`resolve_package`], [`check_resolved`]
//! and [`lower_checked`] in order. For single-file tools, [`parse`] needs no package.
//! The standard package never imports the host, so every target can share
//! its checked state.

use std::path::{Path, PathBuf};

use context::Context;
use faun_diagnostics::programs;
use faun_diagnostics::standard::no_host_package;
use library::{LoadedWithLibrary, Names};
pub use library::{standard_snapshot, use_standard_snapshot};
use modules::LoadedProgram;
use packages::Packages;
use platform::DebugMode;
use resolve::uses::Recorder;
use warnings::Warnings;

mod analysis;
pub mod ast;
mod barb_lower;
pub mod blessed;
mod callbacks;
pub mod check;
mod circular_values;
pub mod context;
mod debug;
pub mod declarations;
mod derive;
mod diagram;
pub mod examples;
mod exhaustive;
mod expectations;
mod first_order;
pub mod hir;
pub mod host;
mod ignored_results;
pub mod lex;
mod library;
mod linearity;
pub mod literal;
mod lower;
pub mod modules;
mod narrow;
mod observe;
mod package_names;
pub mod packages;
mod parse;
mod pattern_compile;
pub mod platform;
pub mod resolve;
#[cfg(test)]
mod scratch;
mod second_class;
mod sorted;
pub mod source;
mod specialize;
mod spelling;
mod standard;
pub mod survey;
pub mod symbol;
pub mod typed;
mod unimported;
mod unused_definitions;
mod warnings;

pub use analysis::{
    CheckedProgram, ResolvedPackage, analyze_package, check_resolved, checked, resolve_package,
};
pub use diagram::Failure;
pub use expectations::{Reporting, Selection};
pub use faun_diagnostics::{Diagnostic, diagnostic};
pub use faun_syntax::highlight;
pub use modules::ModuleId;
pub use parse::{ParseError, parse, parse_in, parse_module};
pub use platform::Platform;
pub use resolve::uses;
pub use source::{Source, SourceId, Sources};
pub use standard::built_in_shown;
pub use symbol::{Symbol, Symbols};

/// `FAUN_LIBRARY` can override the root of the built-in standard package.
#[must_use]
pub fn standard_path() -> &'static Path {
    standard::root_module()
}

/// What compiling gives, with the warnings of the package's own modules.
#[derive(Debug)]
pub struct WithWarnings<T> {
    pub output: T,
    pub warnings: Vec<Diagnostic>,
}

#[derive(Debug)]
pub enum Package {
    /// A library has no `main!`.
    Library,
    /// An application defines `main!` and has unoptimized Barb.
    Application(Box<barb::Program>),
}

/// Checks standalone definitions and expectations even when unused.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package(source: &Path, platform: &Platform) -> Result<Package, Diagnostic> {
    Ok(check_package_using(source, platform, Packages::default())?.output)
}

/// Supplies [`check_package`] with resolved URL dependencies, and gives its
/// warnings.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package_using(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<WithWarnings<Package>, Diagnostic> {
    let resolved = resolve_package(source, platform, packages)?;
    let checked = check_resolved(resolved)?;
    lower_checked(checked, platform)
}

/// Specialize and lower a checked application to unoptimized Barb.
/// Libraries run the same checks and return [`Package::Library`].
/// Use the same platform as for [`resolve_package`].
///
/// # Errors
/// Reports specialization, resource and lowering errors.
pub fn lower_checked(
    checked: CheckedProgram,
    platform: &Platform,
) -> Result<WithWarnings<Package>, Diagnostic> {
    let prepared = lower::prepare(checked, platform)?;
    prepared.package(platform.source_locations())
}

/// Lowers an application to unoptimized Barb.
///
/// # Errors
/// Reports a missing `main!` or a frontend error.
pub fn lower_to_barb(source: &Path, platform: &Platform) -> Result<barb::Program, Diagnostic> {
    Ok(lower_to_barb_using(source, platform, Packages::default())?.output)
}

/// Supplies [`lower_to_barb`] with resolved URL dependencies, and gives its
/// warnings.
///
/// # Errors
/// Reports a missing `main!` or a frontend error.
pub fn lower_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<WithWarnings<barb::Program>, Diagnostic> {
    let WithWarnings { output, warnings } = check_package_using(source, platform, packages)?;
    match output {
        Package::Application(barb) => Ok(WithWarnings {
            output: *barb,
            warnings,
        }),
        Package::Library => Err(programs::library_without_main(source)),
    }
}

#[derive(Debug)]
pub struct Tests {
    /// The runner prints records that [`Self::parse_output`] can read.
    pub barb: barb::Program,
    /// The runner numbers these expectations starting at one.
    pub expectations: Vec<Expectation>,
    symbols: Vec<Symbol>,
    checked: CheckedProgram,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub location: diagnostic::Location,
    /// The expectation as written.
    pub source: String,
    /// Where `source` starts in its file, in bytes.
    start: u32,
    /// A definition uses its caller-facing name, such as `trim` or `Str.trim`.
    pub example_of: Option<String>,
}

impl Expectation {
    fn lines(&self) -> std::ops::Range<usize> {
        let first = self.location.line;
        first..first + self.source.lines().count()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestResults {
    /// With [`Reporting::Each`], this counts completed expectations.
    pub completed: usize,
    /// Indexes into [`Tests::expectations`].
    pub failed: Vec<usize>,
}

impl Tests {
    /// Reads complete records.
    ///
    /// # Errors
    /// Rejects records missing a valid expectation number or a status marker.
    pub fn parse_output(&self, printed: &[u8]) -> Result<TestResults, Diagnostic> {
        let mut results = TestResults {
            completed: 0,
            failed: Vec::new(),
        };
        for record in expectations::records(printed) {
            let invalid_record = || programs::unknown_record(&record);
            let (number, passed) = match record.strip_suffix('+') {
                Some(number) => (number, true),
                None => (record.strip_suffix('-').ok_or_else(invalid_record)?, false),
            };
            let index = number
                .parse::<usize>()
                .ok()
                .and_then(|number| number.checked_sub(1))
                .filter(|&index| index < self.expectations.len())
                .ok_or_else(invalid_record)?;
            results.completed += 1;
            if !passed {
                results.failed.push(index);
            }
        }
        Ok(results)
    }

    /// Builds a program that evaluates only the `failed` expectations again
    /// and prints what their parts were. Use the platform they were built for.
    ///
    /// # Errors
    /// Reports lowering errors.
    pub fn explain(
        mut self,
        failed: Vec<usize>,
        platform: &Platform,
    ) -> Result<Explained, Diagnostic> {
        let rewritten: Vec<_> = failed
            .iter()
            .map(|&index| observe::Failed {
                symbol: self.symbols[index],
                number: index + 1,
            })
            .collect();
        let marks = observe::rewrite(&mut self.checked, &rewritten);
        let prepared = lower::prepare(self.checked, platform)?;
        let WithWarnings { output: barb, .. } = prepared.emit(platform.source_locations())?;
        let failures = failed
            .into_iter()
            .map(|index| Failure::of(self.expectations[index].clone()))
            .collect();
        Ok(Explained {
            barb,
            marks,
            failures,
        })
    }
}

/// A program that prints what the parts of failed expectations were.
#[derive(Debug)]
pub struct Explained {
    pub barb: barb::Program,
    marks: Vec<observe::Mark>,
    failures: Vec<Failure>,
}

impl Explained {
    /// Adds what the program printed to each failure. One whose record is
    /// missing shows only its source.
    #[must_use]
    pub fn read(self, printed: &[u8]) -> Vec<Failure> {
        let mut failures = self.failures;
        for (failure, record) in failures.iter_mut().zip(expectations::records(printed)) {
            failure.read(&record, &self.marks);
        }
        failures
    }
}

/// The runner replaces `main!` and reports only failed expectations.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb(source: &Path, platform: &Platform) -> Result<Tests, Diagnostic> {
    let packages = Packages::default();
    let reporting = Reporting::Failures;
    Ok(lower_tests_to_barb_using(source, platform, packages, None, reporting)?.output)
}

/// Builds the runner with resolved URL dependencies, for `only` the selected
/// expectations or else all of them, and gives the package's warnings.
///
/// # Errors
/// Reports a selection of nothing, and loading, resolution, checking or
/// lowering errors.
pub fn lower_tests_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: Packages,
    only: Option<&Selection>,
    reporting: Reporting,
) -> Result<WithWarnings<Tests>, Diagnostic> {
    let mut package = load_package(source, platform, packages)?;
    let runner = expectations::main(&mut package.loaded);
    let resolved = analysis::resolve_loaded(package, platform.debug())?;
    let (tests, indexed) = expectations::add_runner(resolved, runner, only, reporting)?;
    let checked = check_resolved(tests)?;
    let prepared = lower::prepare(checked.clone(), platform)?;
    let (symbols, expectations) = (indexed.into_iter())
        .map(|indexed| (indexed.symbol, indexed.expectation))
        .unzip();
    let WithWarnings {
        output: barb,
        warnings,
    } = prepared.emit(platform.source_locations())?;
    Ok(WithWarnings {
        output: Tests {
            barb,
            expectations,
            symbols,
            checked,
        },
        warnings,
    })
}

/// Load and link the module graph without resolving expressions or checking types.
///
/// # Errors
/// Reports source, declaration and import errors.
pub fn load_program(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<LoadedProgram, Diagnostic> {
    let host = host_path(platform)?;
    modules::load_program_using(source, standard_path(), &host, packages)
}

fn load_package(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<LoadedWithLibrary, Diagnostic> {
    let host = host_path(platform)?;
    library::load_package(source, &host, packages)
}

#[derive(Debug)]
pub struct ResolvedProgram {
    pub program: hir::Program,
    pub context: Context,
}

/// Resolves names.
///
/// # Errors
/// Reports missing declarations, duplicate declarations or unresolved names.
pub fn resolve(loaded: LoadedProgram) -> Result<ResolvedProgram, Diagnostic> {
    resolve_after(loaded, Names::default(), DebugMode::Disabled, None)
}

fn resolve_after(
    mut loaded: LoadedProgram,
    mut names: Names,
    debug: DebugMode,
    recorders: Option<&mut Vec<Recorder>>,
) -> Result<ResolvedProgram, Diagnostic> {
    let prelude = match names.prelude {
        Some(prelude) => prelude,
        None => blessed::PreludeIds::find_in(&loaded)?,
    };
    let host = host::HostIds::find_in(&loaded);
    let (implicit, dbg) = debug::prelude(&mut loaded, debug);
    let mut warnings = Warnings::default();
    let input = modules::LoadedSources {
        modules: &loaded.modules,
        sources: &loaded.sources,
        symbols: &mut loaded.symbols,
    };
    let mut program = names.resolution.resolve(
        input,
        &loaded.package,
        &implicit,
        &mut names.sites,
        &mut warnings,
        recorders,
    )?;
    let mut cx = Context {
        sources: loaded.sources,
        symbols: loaded.symbols,
        sites: names.sites,
        module_sources: loaded.modules.iter().map(|module| module.source).collect(),
        discarded: discarded_lines(&loaded.modules),
        package: loaded.package,
        target: loaded.target,
        prelude,
        host: Some(host),
        warnings,
    };
    if let Some(dbg) = dbg {
        debug::locate(&mut program, dbg, debug, &mut cx);
    }
    Ok(ResolvedProgram {
        program,
        context: cx,
    })
}

/// The errors of lines whose value is not used, which are reported last.
fn discarded_lines(modules: &[modules::LoadedModule]) -> Vec<diagnostic::PassError> {
    let lines = modules.iter().zip(0..).flat_map(|(module, index)| {
        let lines = module.syntax.discarded.iter();
        lines.map(move |line| line.message.clone().at(ModuleId::new(index), line.span))
    });
    lines.collect()
}

#[cfg(test)]
fn test_host() -> PathBuf {
    standard_path().with_file_name("targets/x86_64-linux/host.fn")
}

#[cfg(test)]
fn test_platform() -> Platform {
    Platform::new("x86_64-linux")
}

#[cfg(test)]
pub(crate) struct Checked {
    pub(crate) program: typed::Program,
    pub(crate) cx: Context,
}

#[cfg(test)]
pub(crate) fn checked_for_test(entry: &Path) -> Checked {
    let loaded = modules::load_program(entry, standard_path(), &test_host()).unwrap();
    let main = host::Main::find_in(&loaded).unwrap();
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve(loaded).unwrap();
    let program = host::sign_main(program, &cx, main.as_ref());
    let program = checked(program, &mut cx).unwrap();
    Checked { program, cx }
}

fn host_path(platform: &Platform) -> Result<PathBuf, Diagnostic> {
    let path = standard_path().with_file_name(format!("targets/{}/host.fn", platform.name()));
    if !standard::is_module(&path) {
        return Err(no_host_package(platform.name()));
    }
    Ok(path)
}

#[cfg(test)]
mod tests;
