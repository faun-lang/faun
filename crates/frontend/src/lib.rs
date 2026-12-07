//! The frontend checks packages and lowers applications and tests to Barb.
//!
//! Start with [`check_package`] or [`lower_tests_to_barb`].
//! The standard package never imports the host, so every target can share
//! its checked state.

use std::path::{Path, PathBuf};

use context::Context;
use host::Main;
use library::{Earlier, Library, LoadedWithLibrary};
use modules::{LoadedProgram, Loader};
use packages::Packages;
use platform::DebugMode;
use warnings::Warnings;

pub mod ast;
mod barb_lower;
pub mod blessed;
mod builders;
mod callbacks;
pub mod check;
pub mod context;
mod debug;
pub mod declarations;
mod derive;
pub mod diagnostic;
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
pub mod typed;
mod unimported;
mod unused_definitions;
mod warnings;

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

/// Builds the snapshot from the built-in sources regardless of `FAUN_STD`.
///
/// # Errors
/// Reports errors loading or checking the standard package.
pub fn standard_snapshot() -> Result<Vec<u8>, Diagnostic> {
    Ok(Library::check(Loader::standard(&standard::built_in_root())?)?.write())
}

/// Uses [`standard_snapshot`]'s bytes unless `FAUN_STD` selects other sources.
pub fn use_standard_snapshot(snapshot: &'static [u8]) {
    standard::set_snapshot(snapshot);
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
    Ok(check_package_using(source, platform, &Packages::default())?.output)
}

/// Supplies [`check_package`] with resolved URL dependencies, and gives its
/// warnings.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<WithWarnings<Package>, Diagnostic> {
    check_package_from(source, platform, packages, standard::snapshot())
}

fn check_package_from(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    snapshot: Option<&[u8]>,
) -> Result<WithWarnings<Package>, Diagnostic> {
    let LoadedWithLibrary {
        loaded,
        mut earlier,
    } = load_after_library_from(source, platform, packages, snapshot)?;
    let main = Main::find_in(&loaded)?;
    let facts = test_uses::Facts::of(&loaded);
    let entrances = unused_definitions::Entrances::of(&loaded);
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve_after(loaded, &mut earlier, platform.debug())?;
    test_uses::check(&program, &cx, &facts)?;
    unused_definitions::warn(&program, &entrances, &mut cx);
    let program = host::sign_main(program, &cx, main.as_ref());
    lower(program, cx, earlier, main.as_ref(), platform)
}

/// Lowers an application to unoptimized Barb.
///
/// # Errors
/// Reports a missing `main!` or a frontend error.
pub fn lower_to_barb(source: &Path, platform: &Platform) -> Result<barb::Program, Diagnostic> {
    Ok(lower_to_barb_using(source, platform, &Packages::default())?.output)
}

/// Supplies [`lower_to_barb`] with resolved URL dependencies, and gives its
/// warnings.
///
/// # Errors
/// Reports a missing `main!` or a frontend error.
pub fn lower_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<WithWarnings<barb::Program>, Diagnostic> {
    let WithWarnings { output, warnings } = check_package_using(source, platform, packages)?;
    match output {
        Package::Application(barb) => Ok(WithWarnings {
            output: *barb,
            warnings,
        }),
        Package::Library => Err(Diagnostic::new("a library has no `main!` to build")
            .help("write `main! : Host -> []` and a clause `main!(host) -> ...`")),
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
    /// The operand has a `to_str` representation.
    Shown(String),
    /// The operand's type or one of its components has no `to_str`.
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
    Ok(lower_tests_to_barb_using(source, platform, &packages, reporting)?.output)
}

/// Builds the runner with resolved URL dependencies and a reporting mode, and
/// gives the package's warnings.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    reporting: Reporting,
) -> Result<WithWarnings<Tests>, Diagnostic> {
    let LoadedWithLibrary {
        mut loaded,
        mut earlier,
    } = load_after_library(source, platform, packages)?;
    let application = Main::find_in(&loaded)?;
    let main = expectations::main(&mut loaded);
    let facts = test_uses::Facts::of(&loaded);
    let entrances = unused_definitions::Entrances::of(&loaded);
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve_after(loaded, &mut earlier, platform.debug())?;
    test_uses::check(&program, &cx, &facts)?;
    unused_definitions::warn(&program, &entrances, &mut cx);
    let program = host::sign_main(program, &cx, application.as_ref());
    let expectations::TestProgram {
        program,
        expectations,
    } = expectations::enter(program, &mut cx, &main, reporting);
    let WithWarnings { output, warnings } = lower(program, cx, earlier, Some(&main), platform)?;
    let Package::Application(barb) = output else {
        unreachable!("the expectations' runner is an application")
    };
    Ok(WithWarnings {
        output: Tests {
            barb: *barb,
            expectations,
        },
        warnings,
    })
}

fn load(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<LoadedProgram, Diagnostic> {
    modules::load_program_using(source, standard_path(), &host_path(platform)?, packages)
}

fn load_after_library(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<LoadedWithLibrary, Diagnostic> {
    load_after_library_from(source, platform, packages, standard::snapshot())
}

fn load_after_library_from(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    snapshot: Option<&[u8]>,
) -> Result<LoadedWithLibrary, Diagnostic> {
    let host = host_path(platform)?;
    if let Some(snapshot) = snapshot {
        let library = Library::read(snapshot)?;
        // A package within the library is checked with the library from text.
        if !library.contains(source) {
            return library.load_package(source, &host, packages);
        }
    }
    let loader = Loader::standard(standard_path())?;
    if loader.contains(source) {
        return Ok(LoadedWithLibrary {
            loaded: loader.load_package(source, &host, packages)?,
            earlier: Earlier::default(),
        });
    }
    Library::check(loader)?.load_package(source, &host, packages)
}

#[derive(Debug)]
pub struct ModuleSource {
    pub path: PathBuf,
    pub text: String,
}

/// Lists the modules for bundling, with the root first.
///
/// # Errors
/// Reports loading errors.
///
/// # Panics
/// Panics if a loaded module has no source.
pub fn package_modules(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<Vec<ModuleSource>, Diagnostic> {
    let loaded = load(source, platform, packages)?;
    let mut modules = vec![loaded.entry];
    modules.extend(loaded.package.iter().filter(|&&id| id != loaded.entry));
    Ok(modules
        .into_iter()
        .map(|id| {
            let module = loaded.module(id);
            let text = loaded
                .sources
                .get(module.source)
                .expect("a loaded module has its source")
                .text()
                .to_owned();
            ModuleSource {
                path: module.path.clone(),
                text,
            }
        })
        .collect())
}

#[derive(Debug)]
pub struct ResolvedProgram {
    pub program: hir::Program,
    pub context: Context,
}

/// Resolves names and expands record builders.
///
/// # Errors
/// Reports missing declarations, duplicate declarations or unresolved names.
pub fn resolve(loaded: LoadedProgram) -> Result<ResolvedProgram, Diagnostic> {
    resolve_after(loaded, &mut Earlier::default(), DebugMode::Disabled)
}

fn resolve_after(
    mut loaded: LoadedProgram,
    earlier: &mut Earlier,
    debug: DebugMode,
) -> Result<ResolvedProgram, Diagnostic> {
    let prelude = match earlier.prelude.take() {
        Some(prelude) => prelude,
        None => blessed::PreludeIds::find_in(&loaded)?,
    };
    let host = host::HostIds::find_in(&loaded)?;
    let dbg = debug::written_as(&loaded, debug);
    let mut sites = std::mem::take(&mut earlier.sites);
    let mut warnings = Warnings::default();
    let modules = earlier.resolution.resolve(resolve::ResolutionInput {
        modules: &loaded.modules,
        from: earlier.modules,
        package: &loaded.package,
        prelude: loaded.prelude,
        dbg,
        sources: &loaded.sources,
        symbols: &mut loaded.symbols,
        sites: &mut sites,
        warnings: &mut warnings,
    })?;
    earlier.modules = loaded.modules.len();
    let mut cx = Context {
        sources: loaded.sources,
        symbols: loaded.symbols,
        sites,
        module_sources: loaded.modules.iter().map(|module| module.source).collect(),
        package: loaded.package,
        host_module: Some(loaded.host),
        prelude,
        host: Some(host),
        warnings,
    };
    let mut program = hir::Program { modules };
    if let Some(dbg) = dbg {
        debug::locate(&mut program, dbg, debug, &mut cx);
    }
    let program = builders::desugar(program, &mut cx, &mut earlier.pairings);
    Ok(ResolvedProgram {
        program,
        context: cx,
    })
}

fn lower(
    program: hir::Program,
    mut cx: Context,
    mut earlier: Earlier,
    main: Option<&Main>,
    platform: &Platform,
) -> Result<WithWarnings<Package>, Diagnostic> {
    checked_after(program, &mut cx, &mut earlier)?;
    let typed = earlier.typed;
    if let Some(main) = main {
        host::check_application_abi(&typed, &cx, main)?;
    }
    let program = specialize::monomorphize_package(&typed, &cx, main)
        .map_err(|error| cx.to_diagnostic(error))?;
    ignored_results::warn(&typed, &program, &mut cx);
    let to_diagnostic = |error| cx.to_diagnostic(error);
    second_class::check(&program, &cx).map_err(to_diagnostic)?;
    let program = callbacks::lower(program).map_err(to_diagnostic)?;
    linearity::check(&program, &typed, &cx, platform)?;
    let program = pattern_compile::compile(program, &cx).map_err(to_diagnostic)?;
    let output = if main.is_some() {
        let barb =
            barb_lower::lower_package_to_barb(program, &cx, platform).map_err(to_diagnostic)?;
        Package::Application(Box::new(barb))
    } else {
        Package::Library
    };
    Ok(WithWarnings {
        output,
        warnings: cx.take_warnings(),
    })
}

/// Checks types and pattern coverage.
///
/// # Errors
/// Reports type errors and non-exhaustive clauses.
pub fn checked(program: hir::Program, cx: &mut Context) -> Result<typed::Program, Diagnostic> {
    let mut earlier = Earlier::default();
    checked_after(program, cx, &mut earlier)?;
    Ok(earlier.typed)
}

fn checked_after(
    program: hir::Program,
    cx: &mut Context,
    earlier: &mut Earlier,
) -> Result<(), Diagnostic> {
    let program = declarations::normalize(program);
    let program = derive::requested(program, cx)?;
    let visible_constructors = program.visible_constructors.clone();
    let typed =
        check::type_check_after(program, cx, &mut earlier.environment, &earlier.typed.data)?;
    let whole = &mut earlier.typed;
    let from = whole.functions.len();
    whole.functions.extend(typed.functions);
    whole.data.extend(typed.data);
    whole.members.extend(typed.members);
    whole.narrowed.extend(typed.narrowed);
    exhaustive::check(whole, from, &visible_constructors, cx)
}

#[cfg(test)]
fn test_host() -> PathBuf {
    standard_path().with_file_name("hosts/x86_64-linux.fn")
}

#[cfg(test)]
const TEST_ROUTINES: [&str; 30] = [
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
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
];

#[cfg(test)]
fn test_platform() -> Platform {
    let routine = |name: &str| platform::Routine {
        name: name.to_owned(),
        effect: if matches!(
            name,
            "fd_close!"
                | "socket_close!"
                | "listener_close!"
                | "poller_close!"
                | "stream_held!"
                | "listener_held!"
        ) {
            platform::ResourceEffect::Consume
        } else {
            platform::ResourceEffect::Retain
        },
    };
    let names = TEST_ROUTINES;
    Platform::new("x86_64-linux", names.map(routine))
}

#[cfg(test)]
pub(crate) struct Checked {
    pub(crate) program: typed::Program,
    pub(crate) cx: Context,
}

#[cfg(test)]
pub(crate) fn checked_for_test(entry: &Path) -> Checked {
    let loaded = modules::load_program(entry, standard_path(), &test_host()).unwrap();
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve(loaded).unwrap();
    let program = checked(program, &mut cx).unwrap();
    Checked { program, cx }
}

fn host_path(platform: &Platform) -> Result<PathBuf, Diagnostic> {
    let path = standard_path().with_file_name(format!("hosts/{}.fn", platform.name()));
    if !standard::is_module(&path) {
        return Err(Diagnostic::new(format!(
            "no Faun host module for target `{}`",
            platform.name()
        )));
    }
    Ok(path)
}

#[cfg(test)]
mod tests;
