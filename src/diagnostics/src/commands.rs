//! Errors of the `faun` command itself: its arguments, the files it reads and
//! writes, and what it runs or downloads.

use std::fmt::Display;
use std::io;
use std::path::{Path, PathBuf};

use crate::Diagnostic;
use crate::diagnostic::{Location, counted};

/// `usage` is `faun emit`'s own usage line.
#[must_use]
pub fn missing_stage(usage: &str) -> String {
    format!(
        "error: `faun emit` needs a stage to print: barb, machine, claims, target or storage\n\n{usage}\n\nFor more, try `faun emit --help`"
    )
}

#[must_use]
pub const fn no_source_file() -> &'static str {
    "this folder has no `main.fn`, so a source file is needed"
}

/// `module` is a source file in the folder that has the folder's name.
#[must_use]
pub fn no_source_file_in(folder: &Path, module: Option<&Path>) -> String {
    let error = format!("folder `{}` has no `main.fn`", folder.display());
    match module {
        Some(module) => format!("{error}, did you mean `{}`?", module.display()),
        None => error,
    }
}

/// Rewords the argument parser's `message` about an argument to `command`.
#[must_use]
pub fn misused(message: &str, command: &str) -> String {
    // The parser adds text of its own before the message that
    // `no_source_file_in` returns, so remove that text.
    let message = message
        .split_once(": folder ")
        .map_or(message, |(prefix, _)| &message[prefix.len() + 2..]);
    let Some(argument) = message.strip_suffix(" is not expected in this context") else {
        return format!("error: {message}");
    };
    let kind = if argument.starts_with("`-") {
        "option"
    } else {
        "argument"
    };
    format!(
        "error: `faun {command}` takes no {kind} {argument}\n  = help: see what it takes with `faun {command} --help`"
    )
}

/// `file` was given where a command goes.
#[must_use]
pub fn file_as_command(file: &Path) -> String {
    let file = file.display();
    format!("error: `{file}` is a file, not a command\n  = help: did you mean `faun run {file}`?")
}

/// `meant` is a command, or an option in place of one.
#[must_use]
pub fn unknown_command(written: &str, meant: Option<&str>) -> String {
    let help = meant.map_or_else(
        || "see every command with `faun --help`".to_owned(),
        |meant| format!("did you mean `faun {meant}`?"),
    );
    format!("error: unknown command `{written}`\n  = help: {help}")
}

/// An option's value is none of `choices`.
///
/// # Panics
/// Panics if there are no choices.
#[must_use]
pub fn unknown_choice(choices: &[&str]) -> String {
    let (last, others) = choices.split_last().expect("an option has a value");
    format!("expected {} or {last}", others.join(", "))
}

/// A package has one root module for each target.
#[must_use]
pub fn roots_of_one_target(target: &str) -> String {
    format!("two root modules are for {target}, and each needs a `--target` of its own before it")
}

#[must_use]
pub const fn no_native_target() -> &'static str {
    "this machine is not a target, so `--target` is needed"
}

/// `leveled` are the targets that do have levels.
#[must_use]
pub fn no_levels(target: &str, leveled: &[&str]) -> String {
    format!(
        "{target} has no levels, and `--level` is for {}",
        leveled.join(" and ")
    )
}

#[must_use]
pub const fn no_native_level() -> &'static str {
    "`native` is this machine's level, and it is not x86-64"
}

/// `message` is the target's own description of what it cannot represent.
#[must_use]
pub fn refused_by_target(message: String) -> Diagnostic {
    Diagnostic::new(message)
}

#[must_use]
pub fn mistyped_file(error: Diagnostic, file: &Path) -> Diagnostic {
    error.help(format!("did you mean `{}`?", file.display()))
}

#[must_use]
pub fn cannot_print(error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot write standard output: {error}"))
}

#[must_use]
pub fn cannot_create(path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot create `{}`: {error}", path.display()))
}

#[must_use]
pub fn cannot_write(path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot write `{}`: {error}", path.display()))
}

#[must_use]
pub fn cannot_remove(path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot remove `{}`: {error}", path.display()))
}

/// `free` is a path that has no file yet, to suggest in place of `output`.
#[must_use]
pub fn output_is_source(output: &Path, free: Option<&Path>) -> Diagnostic {
    let error = Diagnostic::new(format!("output `{}` is a source file", output.display()));
    match free {
        Some(free) => error.help(format!("write to another path: `-o {}`", free.display())),
        None => error.help("write to another path"),
    }
}

/// `free` is a path inside that folder, to suggest in place of `output`.
#[must_use]
pub fn output_is_folder(output: &Path, free: &Path) -> Diagnostic {
    Diagnostic::new(format!("output `{}` is a folder", output.display()))
        .help(format!("write to another path: `-o {}`", free.display()))
}

#[must_use]
pub fn cannot_run(program: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot run `{}`: {error}", program.display()))
}

#[must_use]
pub fn missing_runner(target: &str, runner: &Path, error: &io::Error) -> Diagnostic {
    let name = runner.display();
    cannot_run(runner, error)
        .note(format!("{target} programs run in `{name}`"))
        .help(format!("install `{name}`, and add it to the `PATH`"))
}

#[must_use]
pub fn no_runner(target: &str) -> Diagnostic {
    Diagnostic::new(format!("{target} programs cannot run on this machine")).help(format!(
        "build the program instead: `faun build --target {target}`"
    ))
}

#[must_use]
pub fn denied_warnings() -> Diagnostic {
    Diagnostic::new("the package has warnings").note("`--deny-warnings` makes a warning a failure")
}

/// Some expectations are false. A second program evaluates their parts to show
/// the values, and `error` prevented that.
#[must_use]
pub fn unexplained_failures(error: Diagnostic) -> Diagnostic {
    error.note("so no values are shown")
}

/// The line that `faun test` prints for a program that has nothing to test.
#[must_use]
pub const fn no_expectations() -> &'static str {
    "no expectations: write one on a line of its own, such as `expect add(1, 2) == 3`"
}

/// `running` is the expectation that was evaluated last, where that is known.
#[must_use]
pub fn stopped_expectations(running: Option<Location>, status: &str) -> Diagnostic {
    let error = running.map_or_else(
        || Diagnostic::new("the expectations stop the program"),
        |location| Diagnostic::new("this expectation stops the program").at_location(location),
    );
    error.note(format!("the program ended with {status}"))
}

#[must_use]
pub fn passed_expectations(count: usize) -> String {
    let verb = if count == 1 { "passes" } else { "pass" };
    format!("{} {verb}", counted(count, "expectation"))
}

#[must_use]
pub fn failed_expectations(failures: usize, count: usize) -> Diagnostic {
    let expectations = counted(count, "expectation");
    Diagnostic::new(if failures == 1 {
        format!("1 of {expectations} fails")
    } else {
        format!("{failures} of {expectations} fail")
    })
}

#[must_use]
pub fn facts_of_unfinished_barb(source: &Path) -> Diagnostic {
    Diagnostic::new("`--facts` needs the Barb that the last pass returns")
        .help(format!("run `faun emit barb {} --facts`", source.display()))
}

#[must_use]
pub fn unknown_pass(pass: &str, stage: &str, passes: &[&str]) -> Diagnostic {
    Diagnostic::new(format!("no pass named `{pass}` in {stage}"))
        .help(format!("choose from `{}`", passes.join("`, `")))
}

#[must_use]
pub fn unknown_definition(name: &str, defined: &[&str]) -> Diagnostic {
    Diagnostic::new(format!("this stage has no definition named `{name}`"))
        .note("a definition called in one place is written into its caller, and a copy made for one use is named for that use")
        .help(format!("it has: {}", defined.join(", ")))
}

#[must_use]
pub fn storage_of_one_pass() -> Diagnostic {
    Diagnostic::new("`faun emit storage` cannot use `--after`")
        .note("it describes the whole compilation, not one pass")
}

#[must_use]
pub fn unknown_storage(name: &str, source: &Path) -> Diagnostic {
    Diagnostic::new(format!("no type or function named `{name}`")).help(format!(
        "list every name: `faun emit storage {}`",
        source.display()
    ))
}

#[must_use]
pub fn bundled_path_dependency(name: &str, location: Location) -> Diagnostic {
    Diagnostic::new(format!("dependency `{name}` is a path, not a URL"))
        .at_location(location)
        .note("a bundle contains one package")
        .help("bundle that package too, and depend on its URL")
}

#[must_use]
pub fn module_outside_package(module: &Path) -> Diagnostic {
    Diagnostic::new(format!(
        "module `{}` is outside the package's directory",
        module.display()
    ))
}

#[must_use]
pub fn second_root_module() -> Diagnostic {
    Diagnostic::new("module `main.fn` is not the root of this package")
        .note("a bundle stores the root module as `main.fn`")
        .help("rename the module, or bundle it as the root")
}

#[must_use]
pub fn cannot_bundle(error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot write the bundle: {error}"))
}

#[must_use]
pub fn no_cache_directory() -> Diagnostic {
    Diagnostic::new("unknown cache directory")
        .note(if cfg!(windows) {
            "`LOCALAPPDATA` is not set"
        } else {
            "neither `XDG_CACHE_HOME` nor `HOME` is set"
        })
        .help("set `FAUN_CACHE` to a directory")
}

/// The package at `url` is not in the cache, and this command does not download
/// packages.
#[must_use]
pub fn not_downloaded(url: &str) -> Diagnostic {
    Diagnostic::new(format!("package `{url}` is not downloaded"))
        .help("run `faun check` to download it")
}

#[must_use]
pub fn no_network_in_playground(url: &str) -> Diagnostic {
    Diagnostic::new(format!("cannot download `{url}`")).note("the playground has no network")
}

#[derive(Debug)]
pub enum DownloadError {
    /// The HTTP client's description of a failed request or response.
    Request(String),
    Status(String),
    RedirectWithoutLocation,
    InsecureRedirect {
        to: String,
    },
    Redirects {
        limit: usize,
    },
    TooLarge,
}

#[must_use]
pub fn cannot_download(url: &str, error: &DownloadError) -> Diagnostic {
    use DownloadError as E;
    Diagnostic::new(match error {
        E::Request(error) => format!("cannot download `{url}`: {error}"),
        E::Status(status) => format!("cannot download `{url}`: the server returned {status}"),
        E::RedirectWithoutLocation => {
            format!("cannot download `{url}`: a redirect with no location")
        }
        E::InsecureRedirect { to } => {
            format!("cannot download `{url}`: it redirects to `{to}`, which is not `https`")
        }
        E::Redirects { limit } => {
            format!("cannot download `{url}`: it redirects more than {limit} times")
        }
        E::TooLarge => format!("cannot download `{url}`: it is larger than 10 megabytes"),
    })
}

#[derive(Debug)]
pub enum BundleError {
    WrongHash {
        found: String,
    },
    Unpacking(io::Error),
    OutsideRoot {
        path: PathBuf,
    },
    NeitherFileNorDirectory {
        path: PathBuf,
    },
    TooLarge,
    NoRootModule,
    /// The unpacked package could not be renamed into the cache.
    Unmovable,
}

#[must_use]
pub fn unusable_bundle(url: &str, error: &BundleError) -> Diagnostic {
    use BundleError as E;
    let message = match error {
        E::WrongHash { found } => {
            return Diagnostic::new(format!("bundle `{url}` does not match the hash in its URL"))
                .note(format!("its hash is `{found}`"));
        }
        E::Unpacking(error) => format!("bundle `{url}` cannot be unpacked: {error}"),
        E::OutsideRoot { path } => format!(
            "bundle `{url}` contains `{}`, outside its root",
            path.display()
        ),
        E::NeitherFileNorDirectory { path } => format!(
            "bundle `{url}` contains `{}`, which is neither a file nor a directory",
            path.display()
        ),
        E::TooLarge => format!("bundle `{url}` unpacks to more than 10 megabytes"),
        E::NoRootModule => format!("bundle `{url}` has no root module `main.fn`"),
        E::Unmovable => format!("bundle `{url}` cannot be moved into the cache"),
    };
    Diagnostic::new(message)
}

#[must_use]
pub fn packages_too_large() -> Diagnostic {
    Diagnostic::new("these packages unpack to more than 100 megabytes")
}

#[must_use]
pub fn no_census() -> Diagnostic {
    Diagnostic::new("`faun census` runs only on x86_64-linux")
}

/// `error` is the system's description of what it could not set up for a
/// census.
pub fn cannot_count(error: impl Display) -> Diagnostic {
    Diagnostic::new(error.to_string())
}

pub fn cannot_write_census(error: impl Display) -> Diagnostic {
    Diagnostic::new(format!("cannot write the census: {error}"))
}
