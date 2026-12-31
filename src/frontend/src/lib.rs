//! The frontend checks packages and lowers applications and tests to Barb.
//!
//! Start with [`check_package`] or [`lower_tests_to_barb`].
//!
//! To run one stage at a time, call [`resolve_package`], [`check_resolved`] and
//! [`lower_checked`] in that order. [`parse`] reads a single file without a
//! package.
//!
//! The standard package and a target's host never import a program. Every
//! program for the target can therefore share their checked state.

use std::path::{Path, PathBuf};

use context::Context;
use faun_diagnostics::programs;
use faun_diagnostics::standard::no_host_package;
use library::Names;
pub use library::{Snapshot, snapshots, use_snapshots};
use modules::LoadedProgram;
use packages::Packages;
use platform::DebugMode;
use resolve::uses::Recording;
use warnings::Warnings;

mod analysis;
pub mod ast;
mod barb_lower;
pub mod blessed;
mod blocking;
mod callbacks;
pub mod check;
mod circular_values;
pub mod context;
mod coverage;
mod debug;
pub mod declarations;
mod derive;
mod diagram;
pub mod examples;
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
mod pointless;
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
mod tasks;
pub mod typed;
mod unimported;
mod unused_definitions;
mod warnings;
mod workers;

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
pub use spelling::closest;
pub use standard::built_in_shown;
pub use symbol::{Symbol, Symbols};

/// The root module of the standard package. It is built in, unless
/// `FAUN_LIBRARY` names a directory to read it from.
#[must_use]
pub fn standard_path() -> &'static Path {
    standard::root_module()
}

/// The output of compiling a package, with the warnings for its own modules.
#[derive(Debug)]
pub struct WithWarnings<T> {
    pub output: T,
    pub warnings: Vec<Diagnostic>,
}

#[derive(Debug)]
pub enum Package {
    /// A library has no `main!`.
    Library,
    /// The unoptimized Barb of an application, which defines `main!`.
    Application(Box<barb::Program>),
}

/// Checks a package, including the definitions and expectations that nothing
/// uses.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package(source: &Path, platform: &Platform) -> Result<Package, Diagnostic> {
    Ok(check_package_using(source, platform, Packages::default())?.output)
}

/// Does the same as [`check_package`], with the packages that URL imports need.
/// Also returns the warnings.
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

/// Specializes a checked application and lowers it to unoptimized Barb.
///
/// A library gets the same checks and returns [`Package::Library`]. Pass the
/// platform that you gave to [`resolve_package`].
///
/// # Errors
/// Reports specialization, resource and lowering errors.
pub fn lower_checked(
    checked: CheckedProgram,
    platform: &Platform,
) -> Result<WithWarnings<Package>, Diagnostic> {
    let prepared = lower::prepare(checked, platform)?;
    prepared.package()
}

/// Lowers an application to unoptimized Barb.
///
/// # Errors
/// Reports a missing `main!` or a frontend error.
pub fn lower_to_barb(source: &Path, platform: &Platform) -> Result<barb::Program, Diagnostic> {
    Ok(lower_to_barb_using(source, platform, Packages::default())?.output)
}

/// Does the same as [`lower_to_barb`], with the packages that URL imports need.
/// Also returns the warnings.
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
    /// A program that prints records, which [`Self::parse_output`] reads.
    pub barb: barb::Program,
    /// The expectations in the order of their numbers in the records. The
    /// numbers start at one.
    pub expectations: Vec<Expectation>,
    symbols: Vec<Symbol>,
    checked: CheckedProgram,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub location: diagnostic::Location,
    pub source: String,
    /// The byte offset of `source` in its file.
    start: u32,
    /// The definition that this is an example of, as a caller writes it, such
    /// as `trim` or `Str.trim`.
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
    /// The number of records read. It counts every expectation that ran only
    /// with [`Reporting::Each`], since [`Reporting::Failures`] prints no record
    /// for a success.
    pub completed: usize,
    /// Indexes into [`Tests::expectations`].
    pub failed: Vec<usize>,
}

impl Tests {
    /// Reads the records that the runner printed, and ignores a record that was
    /// cut short.
    ///
    /// # Errors
    /// Rejects a record without a valid expectation number or a status marker.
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

    /// Builds a program that evaluates only the `failed` expectations again and
    /// prints the values of their parts. Use the platform that the tests were
    /// built for.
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
        let WithWarnings { output: barb, .. } = prepared.emit()?;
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

/// A program that prints the values of the parts of failed expectations.
#[derive(Debug)]
pub struct Explained {
    pub barb: barb::Program,
    marks: Vec<observe::Mark>,
    failures: Vec<Failure>,
}

impl Explained {
    /// Adds the printed values to each failure. If a failure has no record, it
    /// shows only its source.
    #[must_use]
    pub fn read(self, printed: &[u8]) -> Vec<Failure> {
        let mut failures = self.failures;
        for (failure, record) in failures.iter_mut().zip(expectations::records(printed)) {
            failure.read(&record, &self.marks);
        }
        failures
    }
}

/// Builds a program whose `main!` runs the expectations of a package and
/// reports only those that fail.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb(source: &Path, platform: &Platform) -> Result<Tests, Diagnostic> {
    let packages = Packages::default();
    let reporting = Reporting::Failures;
    Ok(lower_tests_to_barb_using(source, platform, packages, None, reporting)?.output)
}

/// Builds the test runner with the packages that URL imports need. Also returns
/// the warnings.
///
/// It runs the expectations that `only` selects, or all of them if `only` is
/// `None`.
///
/// # Errors
/// Reports a selection without expectations, and loading, resolution, checking
/// or lowering errors.
pub fn lower_tests_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: Packages,
    only: Option<&Selection>,
    reporting: Reporting,
) -> Result<WithWarnings<Tests>, Diagnostic> {
    let mut package = library::load_package(source, platform.name(), packages)?;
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
    } = prepared.emit()?;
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

/// Loads and links the modules without resolving expressions or checking types.
///
/// # Errors
/// Reports source, declaration and import errors.
pub fn load_program(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<LoadedProgram, Diagnostic> {
    let standard = standard_path();
    let host = host_path(standard, platform.name())?;
    modules::load_program_using(source, standard, &host, packages)
}

#[derive(Debug)]
pub struct ResolvedProgram {
    pub program: hir::Program,
    pub context: Context,
}

/// Resolves the names in a loaded program, expands aliases and desugars.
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
    recording: Option<&mut Recording>,
) -> Result<ResolvedProgram, Diagnostic> {
    let find_prelude = || blessed::PreludeIds::find_in(&loaded);
    let prelude = names.prelude.map_or_else(find_prelude, Ok)?;
    let (implicit, dbg) = debug::prelude(&mut loaded, debug);
    let mut warnings = Warnings::default();
    let input = modules::LoadedSources {
        modules: &loaded.modules,
        host: Some(loaded.host),
        sources: &loaded.sources,
        symbols: &mut loaded.symbols,
    };
    let mut program = names.resolution.resolve(
        input,
        &loaded.package,
        &implicit,
        &mut names.sites,
        &mut warnings,
        recording,
    )?;
    let find_host = || host::HostIds::resolved_in(&loaded, &program);
    let host = names.host.unwrap_or_else(find_host);
    let mut context = Context {
        sources: loaded.sources,
        symbols: loaded.symbols,
        sites: names.sites,
        module_sources: loaded.modules.iter().map(|module| module.source).collect(),
        discarded: discarded_lines(&loaded.modules),
        package: loaded.package,
        target: loaded.target,
        library: loaded.library,
        prelude,
        host: Some(host),
        warnings,
        marked: rustc_hash::FxHashMap::default(),
    };
    if let Some(dbg) = dbg {
        let located = debug::locate(&mut program, dbg, debug, &mut context);
        context.report(located)?;
    }
    Ok(ResolvedProgram { program, context })
}

/// The errors for lines whose value is unused. They are reported last.
fn discarded_lines(modules: &[modules::LoadedModule]) -> Vec<diagnostic::PassError> {
    let lines = modules.iter().zip(0..).flat_map(|(module, index)| {
        let lines = module.syntax.discarded.iter();
        lines.map(move |line| line.message.clone().at(ModuleId::new(index), line.span))
    });
    lines.collect()
}

#[cfg(test)]
fn test_host() -> PathBuf {
    standard::host(standard_path(), "x86_64-linux")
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

fn host_path(standard: &Path, target: &str) -> Result<PathBuf, Diagnostic> {
    let path = standard::host(standard, target);
    if !standard::is_module(&path) {
        return Err(no_host_package(target));
    }
    Ok(path)
}

#[cfg(test)]
mod tests;
