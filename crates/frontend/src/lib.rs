//! The Faun compiler as a library.
//!
//! [`check_package`] checks a package against a target's host. An entry that
//! defines `main!` makes it an application, lowered to Barb starting there;
//! one that does not is a library, which the frontend's checks are all of.
//! [`lower_to_barb`] is the same for an application alone, and
//! [`lower_tests_to_barb`] lowers a package whose entry asks its `expect`s
//! instead. The target is read as a [`Platform`]: its host module and the
//! routines it answers for. Which targets exist, and what becomes of Barb
//! after this, is the driver's to say.
//!
//! The frontend is a line of stages, each taking the program as one tree and
//! answering the next, beside a [`Context`] holding what the trees point
//! into: source text, symbols, and the standard and host identities.
//! [`lower_to_barb`] and [`lower_tests_to_barb`] write the line out, and
//! differ only in their entry:
//!
//! 1. Loading reads each module's syntax, with compact source spans.
//! 2. [`resolve()`] names every global and local, as HIR.
//! 3. [`checked()`] groups each function's signature and clauses, writes the
//!    members a type asks for, infers types (Hindley–Milner, with
//!    receiver-directed methods and literal elaboration) and checks that
//!    patterns cover what they take apart, as typed HIR.
//! 4. Specialization makes each definition concrete at the types it is used
//!    at; functions are then checked to be second class.
//! 5. Callback lowering makes a definition for each set of callbacks, so no
//!    value is a function; resources are then checked to be used up once.
//! 6. Pattern compilation turns clauses into decisions and bindings into
//!    ordered unpacks, which Barb emission reads.
//!
//! Stages 1 to 3 run twice: on the standard package alone, which never
//! imports the host and so is the same for every program and target, and
//! then on the host and the entry's package, against what the first left
//! and numbering on from it (`library`). From specialization on, the stages
//! see one program. A package within the standard package is the library
//! itself, and is taken through them once.

use std::path::{Path, PathBuf};

use context::Context;
use host::Main;
use library::{Earlier, Library, LoadedWithLibrary};
use modules::{LoadedProgram, Loader};
use packages::Packages;
use platform::DebugMode;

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
pub mod lex;
mod library;
mod linearity;
pub mod literal;
pub mod modules;
mod narrow;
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
mod standard;
pub mod symbol;
mod test_uses;
pub mod typed;

pub use diagnostic::Diagnostic;
pub use expectations::Reporting;
pub use modules::ModuleId;
pub use parse::{ParseError, parse, parse_in};
pub use platform::Platform;
pub use source::{Source, SourceId, Sources};
pub use symbol::{Symbol, Symbols};

/// The primary standard package's root module: built into the compiler,
/// or read from the directory `FAUN_STD` names where it is set.
#[must_use]
pub fn standard_path() -> &'static Path {
    standard::root_module()
}

/// The built-in standard package, checked alone, as a snapshot: what the
/// command's build writes, to hand back with [`use_standard_snapshot`].
/// It is the built-in text's, whatever `FAUN_STD` says.
///
/// # Errors
/// Reports what loading or checking the standard package refuses.
pub fn standard_snapshot() -> Result<Vec<u8>, Diagnostic> {
    Ok(Library::check(Loader::standard(&standard::built_in_root())?)?.write())
}

/// Read the built-in standard package from `snapshot`, which
/// [`standard_snapshot`] wrote, in place of checking it in each compile.
///
/// Where `FAUN_STD` names the library's text, the snapshot is not read. A
/// compile never handed one checks the library from its text.
pub fn use_standard_snapshot(snapshot: &'static [u8]) {
    standard::set_snapshot(snapshot);
}

/// A checked package.
#[derive(Debug)]
pub enum Package {
    /// A package with no `main!`. The frontend's checks are all a library
    /// has: nothing enters it, so it has no Barb.
    Library,
    /// A package whose entry defines `main!`, and its Barb, before any
    /// optimization, starting there.
    Application(Box<barb::Program>),
}

/// Check the Faun package at `source` against `platform`'s host, and lower it
/// to Barb where it is an application.
///
/// Every definition the package writes that can stand on its own is
/// checked, whether or not anything calls it, and so is every `expect`.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package(source: &Path, platform: &Platform) -> Result<Package, Diagnostic> {
    check_package_using(source, platform, &Packages::default())
}

/// [`check_package`], reading each URL dependency from where `packages`
/// says.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn check_package_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<Package, Diagnostic> {
    check_package_from(source, platform, packages, standard::snapshot())
}

/// [`check_package_using`], reading the standard library from `snapshot`
/// where there is one, and otherwise checking it from its text.
fn check_package_from(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    snapshot: Option<&[u8]>,
) -> Result<Package, Diagnostic> {
    let LoadedWithLibrary {
        loaded,
        mut earlier,
    } = load_after_library_from(source, platform, packages, snapshot)?;
    let main = Main::find_in(&loaded)?;
    let facts = test_uses::Facts::of(&loaded);
    let ResolvedProgram {
        program,
        context: cx,
    } = resolve_after(loaded, &mut earlier, platform.debug())?;
    test_uses::check(&program, &cx, &facts)?;
    let program = host::sign_main(program, &cx, main.as_ref());
    lower(program, cx, earlier, main.as_ref(), platform)
}

/// Check the Faun application at `source` against `platform`'s host and lower
/// it to Barb, before any optimization.
///
/// # Errors
/// Reports a library, which has no `main!` to lower, and loading,
/// resolution, checking or lowering errors.
pub fn lower_to_barb(source: &Path, platform: &Platform) -> Result<barb::Program, Diagnostic> {
    lower_to_barb_using(source, platform, &Packages::default())
}

/// [`lower_to_barb`], reading each URL dependency from where `packages`
/// says.
///
/// # Errors
/// Reports a library, which has no `main!` to lower, and loading,
/// resolution, checking or lowering errors.
pub fn lower_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<barb::Program, Diagnostic> {
    match check_package_using(source, platform, packages)? {
        Package::Application(barb) => Ok(*barb),
        Package::Library => Err(Diagnostic::new("a library has no `main!` to build")
            .help("write `main! : Host -> []` and a clause `main!(host) -> ...`")),
    }
}

/// A package's expectations, built to be run.
#[derive(Debug)]
pub struct Tests {
    /// An application whose `main!` prints a record of each expectation
    /// it asks, as its [`Reporting`] says, and exits with status nought:
    /// [`Self::parse_output`] reads what it prints.
    pub barb: barb::Program,
    /// Each expectation, the first numbered one.
    pub expectations: Vec<Expectation>,
}

/// An expectation of a package: where it was written, and the definition
/// it is an example of, where it is written directly beneath one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub location: diagnostic::Location,
    /// As a caller names it: `trim`, or `Str.trim`.
    pub example_of: Option<String>,
}

/// What the expectations' records say: how many were asked, and each that
/// does not hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestResults<'a> {
    /// How many records were whole: under [`Reporting::Each`], how many
    /// expectations were asked to the end, in order.
    pub completed: usize,
    pub failed: Vec<Failure<'a>>,
}

/// An expectation that does not hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure<'a> {
    pub expectation: &'a Expectation,
    /// Both sides, where its last line is a comparison.
    pub sides: Option<Comparison>,
}

/// The two operands of a failed comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comparison {
    pub left: Side,
    pub right: Side,
}

/// A side of a comparison that does not hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Side {
    /// Written by its `to_str`.
    Shown(String),
    /// Of the named type, which has no `to_str` (or holds one that has
    /// none).
    Unshown(String),
}

impl Tests {
    /// Read what the expectations printed: each whole record, and where
    /// the expectation it numbers was written.
    ///
    /// # Errors
    /// A record that does not number an expectation, or does not say
    /// whether it held.
    pub fn parse_output(&self, printed: &[u8]) -> Result<TestResults<'_>, String> {
        let mut results = TestResults {
            completed: 0,
            failed: Vec::new(),
        };
        let mut records: Vec<&[u8]> = printed
            .split(|&byte| byte == expectations::RECORD)
            .collect();
        // What follows the last separator was cut short.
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

/// Check the Faun package at `source` as [`lower_to_barb`] does, and lower it
/// to Barb whose entry asks every `expect` in the package, printing a
/// record only of each that does not hold.
///
/// The entry takes the place of the package's `main!`, if it has one, which
/// is checked all the same.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb(source: &Path, platform: &Platform) -> Result<Tests, Diagnostic> {
    lower_tests_to_barb_using(source, platform, &Packages::default(), Reporting::Failures)
}

/// [`lower_tests_to_barb`], reading each URL dependency from where
/// `packages` says, and printing the records `reporting` asks for.
///
/// # Errors
/// Reports loading, resolution, checking or lowering errors.
pub fn lower_tests_to_barb_using(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    reporting: Reporting,
) -> Result<Tests, Diagnostic> {
    let LoadedWithLibrary {
        mut loaded,
        mut earlier,
    } = load_after_library(source, platform, packages)?;
    let application = Main::find_in(&loaded)?;
    let main = expectations::main(&mut loaded);
    let facts = test_uses::Facts::of(&loaded);
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve_after(loaded, &mut earlier, platform.debug())?;
    test_uses::check(&program, &cx, &facts)?;
    let program = host::sign_main(program, &cx, application.as_ref());
    let expectations::TestProgram {
        program,
        expectations,
    } = expectations::enter(program, &mut cx, &main, reporting);
    let Package::Application(barb) = lower(program, cx, earlier, Some(&main), platform)? else {
        unreachable!("the expectations' runner is an application")
    };
    Ok(Tests {
        barb: *barb,
        expectations,
    })
}

/// Read the package at `source`, beside the standard package and `platform`'s
/// host.
fn load(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<LoadedProgram, Diagnostic> {
    modules::load_program_using(source, standard_path(), &host_path(platform)?, packages)
}

/// The standard package checked alone, then `platform`'s host and the package
/// at `source` loaded after it: the whole program, and what checking the
/// library left for the rest to be checked against. A package within the
/// standard package is the library itself, loaded with the host, to be
/// checked in one step.
fn load_after_library(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
) -> Result<LoadedWithLibrary, Diagnostic> {
    load_after_library_from(source, platform, packages, standard::snapshot())
}

/// [`load_after_library`], reading the library from `snapshot` where there
/// is one, and otherwise checking it from its text.
fn load_after_library_from(
    source: &Path,
    platform: &Platform,
    packages: &Packages,
    snapshot: Option<&[u8]>,
) -> Result<LoadedWithLibrary, Diagnostic> {
    let host = host_path(platform)?;
    if let Some(snapshot) = snapshot {
        let library = Library::read(snapshot)?;
        // A package within the library is checked with it, from its text.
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

/// A source module and the text to write when bundling it.
#[derive(Debug)]
pub struct ModuleSource {
    pub path: PathBuf,
    pub text: String,
}

/// The modules of the package at `source`, its root first, each with its
/// text: what `faun bundle` writes.
///
/// # Errors
/// Reports loading errors.
///
/// # Panics
/// Never: every loaded module has its source.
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

/// Resolved HIR and the context its symbols and source sites refer to.
#[derive(Debug)]
pub struct ResolvedProgram {
    pub program: hir::Program,
    pub context: Context,
}

/// Name every global and local `loaded` writes, and write its record
/// builders out: the program as HIR, and the context every later stage
/// reads.
///
/// # Errors
/// Reports a standard package or host missing what literals and the entry
/// are made of, and a name nothing declares or two declarations share.
pub fn resolve(loaded: LoadedProgram) -> Result<ResolvedProgram, Diagnostic> {
    resolve_after(loaded, &mut Earlier::default(), DebugMode::Disabled)
}

/// [`resolve()`] the modules of `loaded` after those `earlier` holds, which
/// are already checked: the HIR of the rest alone, and the context of the
/// whole, numbering on from what `earlier` numbered.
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
    let modules = earlier.resolution.resolve(resolve::ResolutionInput {
        modules: &loaded.modules,
        from: earlier.modules,
        prelude: loaded.prelude,
        dbg,
        sources: &loaded.sources,
        symbols: &mut loaded.symbols,
        sites: &mut sites,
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
    };
    let mut program = hir::Program { modules };
    if let Some(dbg) = dbg {
        debug::locate(&mut program, dbg, &mut cx);
    }
    let program = builders::desugar(program, &mut cx, &mut earlier.pairings);
    Ok(ResolvedProgram {
        program,
        context: cx,
    })
}

/// Check `program`, after what `earlier` holds, and lower the whole to
/// Barb, entering by `main`.
fn lower(
    program: hir::Program,
    mut cx: Context,
    mut earlier: Earlier,
    main: Option<&Main>,
    platform: &Platform,
) -> Result<Package, Diagnostic> {
    checked_after(program, &mut cx, &mut earlier)?;
    let typed = earlier.typed;
    if let Some(main) = main {
        host::check_application_abi(&typed, &cx, main)?;
    }
    let program = specialize::monomorphize_package(&typed, &cx, main)?;
    second_class::check(&program, &cx)?;
    let program = callbacks::lower(program, &cx)?;
    linearity::check(&program, &typed, &cx, platform)?;
    let program = pattern_compile::compile(program, &cx)?;
    if main.is_none() {
        return Ok(Package::Library);
    }
    barb_lower::lower_package_to_barb(program, &cx, platform)
        .map(|barb| Package::Application(Box::new(barb)))
}

/// `program` with each function's signature and clauses grouped, the
/// members it asks for written, its types inferred, and its patterns
/// known to cover what they take apart: typed HIR.
///
/// # Errors
/// Reports what checking refuses, and clauses that leave a case unmatched.
pub fn checked(program: hir::Program, cx: &mut Context) -> Result<typed::Program, Diagnostic> {
    let mut earlier = Earlier::default();
    checked_after(program, cx, &mut earlier)?;
    Ok(earlier.typed)
}

/// [`checked()`] `program`, the modules after those `earlier` holds, which
/// it may use: its definitions are added to `earlier`'s typed program, and
/// what checking them leaves to its environment.
///
/// # Errors
/// As [`checked()`].
fn checked_after(
    program: hir::Program,
    cx: &mut Context,
    earlier: &mut Earlier,
) -> Result<(), Diagnostic> {
    let program = declarations::normalize(program);
    let program = derive::requested(program, cx)?;
    let typed =
        check::type_check_after(program, cx, &mut earlier.environment, &earlier.typed.data)?;
    let whole = &mut earlier.typed;
    let from = whole.functions.len();
    whole.functions.extend(typed.functions);
    whole.data.extend(typed.data);
    whole.members.extend(typed.members);
    whole.narrowed.extend(typed.narrowed);
    exhaustive::check(whole, from, cx)
}

/// The x86-64 Linux host, which frontend tests load their programs with.
#[cfg(test)]
fn test_host() -> PathBuf {
    standard_path().with_file_name("hosts/x86_64-linux.fn")
}

/// Every routine a compiler knows, by name, as the frontend's tests read
/// the x86-64 Linux target.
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

/// The x86-64 Linux target as the frontend reads it, which frontend tests
/// lower their programs for: every routine a compiler knows, as that
/// target answers for each.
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

/// A package checked as [`lower_to_barb`] checks one, for a test to read a
/// later stage of.
#[cfg(test)]
pub(crate) struct Checked {
    pub(crate) program: typed::Program,
    pub(crate) cx: Context,
}

/// The package at `entry`, beside the standard package and the x86-64 Linux
/// host, checked.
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

/// The host module mounted at `std.host` for `platform`.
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
