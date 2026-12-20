//! The frontend checks packages and lowers applications and tests to Barb.
//!
//! Start with [`check_package`] or [`lower_tests_to_barb`].
//! To inspect intermediate results, use [`resolve_package`], [`check_resolved`]
//! and [`lower_checked`] in order. For single-file tools, [`parse`] needs no package.
//! The standard package never imports the host, so every target can share
//! its checked state.

use std::path::{Path, PathBuf};

use context::Context;
use library::{LoadedWithLibrary, Names};
pub use library::{standard_snapshot, use_standard_snapshot};
use modules::LoadedProgram;
use packages::Packages;
use platform::DebugMode;
use warnings::Warnings;

mod analysis;
pub mod ast;
mod barb_lower;
pub mod blessed;
mod callbacks;
pub mod check;
pub mod context;
mod debug;
pub mod declarations;
mod derive;
pub mod diagnostic;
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
mod package_names;
pub mod packages;
mod parse;
mod pass_errors;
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
pub mod symbol;
mod test_uses;
mod timing;
pub use timing::{Timings, lower_to_barb_timed};
pub mod typed;
mod unimported;
mod unused_definitions;
mod warnings;

pub use analysis::{
    CheckedProgram, ResolvedPackage, analyze_package, check_resolved, checked, resolve_package,
};
pub use diagnostic::Diagnostic;
pub use expectations::Reporting;
pub use modules::ModuleId;
pub use parse::{ParseError, parse, parse_in};
pub use platform::Platform;
pub use source::{Source, SourceId, Sources};
pub use symbol::{Symbol, Symbols};

/// `FAUN_STD` can override the root of the built-in standard package.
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
    application(check_package_using(source, platform, packages)?)
}

fn application(checked: WithWarnings<Package>) -> Result<WithWarnings<barb::Program>, Diagnostic> {
    let WithWarnings { output, warnings } = checked;
    match output {
        Package::Application(barb) => Ok(WithWarnings {
            output: *barb,
            warnings,
        }),
        Package::Library => Err(Diagnostic::new("a library has no `main!` to build")
            .help("write `main! : Host => []` and a clause `main!(host) -> ...`")),
    }
}

#[derive(Debug)]
pub struct Tests {
    /// The runner prints records that [`Self::parse_output`] can read.
    pub barb: barb::Program,
    /// The runner numbers these expectations starting at one.
    pub expectations: Vec<Expectation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub location: diagnostic::Location,
    /// A definition uses its caller-facing name, such as `trim` or `Str.trim`.
    pub example_of: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestResults<'a> {
    /// With [`Reporting::Each`], this counts completed expectations.
    pub completed: usize,
    pub failed: Vec<Failure<'a>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure<'a> {
    pub expectation: &'a Expectation,
    /// Both sides are available when the expectation ends in a comparison.
    pub sides: Option<Comparison>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comparison {
    pub left: Side,
    pub right: Side,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Side {
    /// The operand has an `inspect` representation.
    Shown(String),
    /// The operand's type or one of its components has no `inspect`.
    Unshown(String),
}

impl Tests {
    /// Reads complete records and finds their expectation sites.
    ///
    /// # Errors
    /// Rejects records missing a valid expectation number or a status marker.
    pub fn parse_output(&self, printed: &[u8]) -> Result<TestResults<'_>, String> {
        let mut results = TestResults {
            completed: 0,
            failed: Vec::new(),
        };
        let mut records: Vec<&[u8]> = printed
            .split(|&byte| byte == expectations::RECORD)
            .collect();
        // A record without its final separator was cut short.
        records.pop();
        for record in records {
            let text = String::from_utf8_lossy(record);
            let mut units = text.split(char::from(expectations::UNIT));
            let opening = units.next().unwrap_or_default();
            let invalid_record = || format!("the expectations answered `{}`", text.escape_debug());
            let (number, passed) = match opening.strip_suffix('+') {
                Some(number) => (number, true),
                None => (opening.strip_suffix('-').ok_or_else(invalid_record)?, false),
            };
            let expectation = number
                .parse::<usize>()
                .ok()
                .and_then(|number| number.checked_sub(1))
                .and_then(|index| self.expectations.get(index))
                .ok_or_else(invalid_record)?;
            results.completed += 1;
            if passed {
                continue;
            }
            let sides = parse_comparison(&mut units);
            results.failed.push(Failure { expectation, sides });
        }
        Ok(results)
    }
}

fn parse_comparison<'a>(units: &mut impl Iterator<Item = &'a str>) -> Option<Comparison> {
    let side = |unit: &str| {
        unit.strip_prefix('\0').map_or_else(
            || Side::Shown(unit.to_owned()),
            |named| Side::Unshown(named.to_owned()),
        )
    };
    match (units.next(), units.next()) {
        (Some(left), Some(right)) => Some(Comparison {
            left: side(left),
            right: side(right),
        }),
        _ => None,
    }
}

/// The runner replaces `main!` and reports only failed expectations.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb(source: &Path, platform: &Platform) -> Result<Tests, Diagnostic> {
    let packages = Packages::default();
    let reporting = Reporting::Failures;
    Ok(lower_tests_to_barb_using(source, platform, packages, reporting)?.output)
}

/// Builds the runner with resolved URL dependencies and a reporting mode, and
/// gives the package's warnings.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: Packages,
    reporting: Reporting,
) -> Result<WithWarnings<Tests>, Diagnostic> {
    let mut package = load_package(source, platform, packages)?;
    let runner = expectations::main(&mut package.loaded);
    let resolved = analysis::resolve_loaded(package, platform.debug())?;
    let (tests, expectations) = expectations::add_runner(resolved, runner, reporting);
    let checked = check_resolved(tests)?;
    let prepared = lower::prepare(checked, platform)?;
    let WithWarnings {
        output: barb,
        warnings,
    } = prepared.emit(platform.source_locations())?;
    Ok(WithWarnings {
        output: Tests { barb, expectations },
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
    library::load_package(source, &host, packages, &mut parse::parse_module)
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
    resolve_after(loaded, Names::default(), DebugMode::Disabled)
}

fn resolve_after(
    mut loaded: LoadedProgram,
    mut names: Names,
    debug: DebugMode,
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
    )?;
    let mut cx = Context {
        sources: loaded.sources,
        symbols: loaded.symbols,
        sites: names.sites,
        module_sources: loaded.modules.iter().map(|module| module.source).collect(),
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
        return Err(Diagnostic::new(format!(
            "no Faun package for target `{}`",
            platform.name()
        )));
    }
    Ok(path)
}

#[cfg(test)]
mod tests;
