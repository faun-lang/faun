//! The `faun` command line, parsed into a [`Command`].

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use bpaf::{
    Args, Doc, OptionParser, ParseFailure, Parser, choice, construct, long, positional, short,
};
use faun_diagnostics::commands;
use faun_frontend::{Selection, closest};
use faun_machine::targets::{SymbolTable, Target};

use crate::diagnostics::report_diagnostic;
use crate::output::{print_line, report_line};
use crate::targets;

#[derive(Clone, Debug)]
pub(crate) struct EmitCommand {
    pub target: &'static dyn Target,
    pub stage: Stage,
    pub source: PathBuf,
    pub only: Option<String>,
    pub after: Option<String>,
    pub facts: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct DocsCommand {
    /// At least one, in the order of [`targets::place`].
    pub roots: Vec<DocsRoot>,
    pub output: PathBuf,
    pub source_url: Option<String>,
    pub home_url: Option<String>,
}

/// A package's root module for one target.
#[derive(Clone, Debug)]
pub(crate) struct DocsRoot {
    pub target: &'static dyn Target,
    pub source: PathBuf,
}

#[derive(Clone, Debug)]
pub(crate) enum Command {
    Check {
        target: &'static dyn Target,
        source: PathBuf,
    },
    Build {
        target: &'static dyn Target,
        source: PathBuf,
        output: Option<PathBuf>,
        symbols: SymbolTable,
    },
    Census(CensusCommand),
    Run {
        target: &'static dyn Target,
        source: PathBuf,
        /// The program's arguments, after its own name.
        args: Vec<OsString>,
    },
    Test {
        target: &'static dyn Target,
        source: PathBuf,
        only: Option<Selection>,
    },
    Emit(EmitCommand),
    Bundle {
        target: &'static dyn Target,
        source: PathBuf,
        output: PathBuf,
    },
    Docs(DocsCommand),
}

#[derive(Clone, Debug)]
pub(crate) struct Invocation {
    pub(crate) command: Command,
    pub(crate) on_warnings: OnWarnings,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OnWarnings {
    Continue,
    Fail,
}

/// A stage that `emit` prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stage {
    Barb,
    Machine,
    /// Machine IR with its claims to managed values, as legalization reads it.
    Claims,
    /// The target's own rendering of what it encodes.
    Target,
    /// Data layouts, function contracts and memory decisions.
    Storage,
}

/// Parses this process's arguments, exiting on help, the version or an error.
pub(crate) fn parse() -> Invocation {
    let given: Vec<OsString> = std::env::args_os().skip(1).collect();
    match parse_arguments(&given) {
        ParseOutcome::Command(invocation) => invocation,
        ParseOutcome::Out(text) => {
            let Err(error) = print_line(text) else {
                std::process::exit(0)
            };
            report_diagnostic(error);
            std::process::exit(1)
        }
        ParseOutcome::Misused(text) => {
            report_line(text);
            std::process::exit(MISUSED)
        }
    }
}

/// The exit status for wrong arguments. Cargo, go and tools built with clap use
/// it too. A program that fails to compile exits with 1.
const MISUSED: i32 = 2;

enum ParseOutcome {
    Command(Invocation),
    Out(String),
    Misused(String),
}

fn parse_arguments(given: &[OsString]) -> ParseOutcome {
    let parser = parser();
    if given.is_empty() {
        return ParseOutcome::Misused(help(&parser, &["--help"]));
    }
    let separated = help_asked(given).unwrap_or_else(|| separate_program_arguments(given));
    if let Some(command) = separated.first().and_then(|first| unknown_command(first)) {
        return ParseOutcome::Misused(command);
    }
    match parser.run_inner(Args::from(&separated[..]).set_name("faun")) {
        Ok(invocation) => ParseOutcome::Command(invocation),
        Err(ParseFailure::Stdout(doc, full)) => {
            let text = doc.monochrome(full);
            let text = text.trim_end();
            if text == concat!("Version: ", env!("CARGO_PKG_VERSION")) {
                return ParseOutcome::Out(concat!("faun ", env!("CARGO_PKG_VERSION")).to_owned());
            }
            ParseOutcome::Out(text.to_owned())
        }
        Err(ParseFailure::Completion(text)) => ParseOutcome::Out(text),
        Err(ParseFailure::Stderr(doc)) => {
            let message = doc.monochrome(true);
            let message = message.trim_end();
            ParseOutcome::Misused(
                describe_missing_stage(&parser, message)
                    .unwrap_or_else(|| commands::misused(message, &given[0].to_string_lossy())),
            )
        }
    }
}

/// Reads `faun help run` as `faun run --help`.
fn help_asked(given: &[OsString]) -> Option<Vec<OsString>> {
    let (first, about) = given.split_first()?;
    (first == "help").then(|| [about, &["--help".into()]].concat())
}

const ROOT_MODULE: &str = "main.fn";

/// The options of `run` and `census` whose value is the next argument.
const VALUED: [&str; 4] = ["--target", "--level", "--output", "-o"];

/// Marks what follows the source file of `run` and `census` as the program's
/// own arguments, by inserting `--` before it. If the arguments start with
/// `--`, inserts `main.fn` as the source file.
fn separate_program_arguments(given: &[OsString]) -> Vec<OsString> {
    let mut separated = given.to_vec();
    if !given
        .first()
        .is_some_and(|command| command == "run" || command == "census")
    {
        return separated;
    }
    let mut at = 1;
    while let Some(option) = given.get(at).filter(|given| is_option(given)) {
        at += if VALUED.iter().any(|valued| option == valued) {
            2
        } else {
            1
        };
    }
    if given.get(at).is_some_and(|given| given == "--") {
        separated.insert(at, ROOT_MODULE.into());
    } else if given.get(at + 1).is_some_and(|next| next != "--") {
        separated.insert(at + 1, "--".into());
    }
    separated
}

fn is_option(given: &OsStr) -> bool {
    given != "--" && given.as_encoded_bytes().starts_with(b"-")
}

fn parser() -> OptionParser<Invocation> {
    let everyday = choice([
        run().boxed(),
        build().boxed(),
        test().boxed(),
        check().boxed(),
    ])
    .group_help("Work on a program:");
    let publishing = choice([docs().boxed(), bundle().boxed()]).group_help("Publish a package:");
    // Commands for work on the compiler, which `docs/architecture.md`
    // describes.
    let internal = choice([emit().boxed(), census().boxed()]).hide();
    construct!([everyday, publishing, internal])
        .to_options()
        .descr("The Faun compiler")
        .version(env!("CARGO_PKG_VERSION"))
        .footer(examples())
}

const EXAMPLES: [Example; 6] = [
    Example {
        invocation: "faun run hello.fn",
        what: "Compile hello.fn and run it",
    },
    Example {
        invocation: "faun build hello.fn",
        what: "Compile hello.fn into ./hello",
    },
    Example {
        invocation: "faun check hello.fn",
        what: "Check hello.fn for errors",
    },
    Example {
        invocation: "faun test main.fn",
        what: "Run the expectations in main.fn's package",
    },
    Example {
        invocation: "faun build --target wasm32-wasi hello.fn",
        what: "Compile hello.fn for WebAssembly",
    },
    Example {
        invocation: "faun emit storage hello.fn",
        what: "Show where hello.fn uses memory",
    },
];

struct Example {
    invocation: &'static str,
    what: &'static str,
}

fn examples() -> Doc {
    let width = EXAMPLES
        .iter()
        .map(|example| example.invocation.len())
        .max()
        .unwrap_or(0);
    let mut doc = Doc::default();
    doc.emphasis("Examples:");
    for Example { invocation, what } in EXAMPLES {
        // For bpaf, a newline and one space make a line break. With four spaces
        // it would be a code block, which the short help leaves out.
        doc.text("\n ");
        doc.literal(&format!("    {invocation:width$}  "));
        doc.text(what);
    }
    doc
}

fn help(parser: &OptionParser<Invocation>, args: &[&str]) -> String {
    match parser.run_inner(Args::from(args).set_name("faun")) {
        Err(ParseFailure::Stdout(doc, full)) => doc.monochrome(full).trim_end().to_owned(),
        _ => unreachable!("--help must return the help action"),
    }
}

fn describe_missing_stage(parser: &OptionParser<Invocation>, message: &str) -> Option<String> {
    message.starts_with("expected `STAGE`").then(|| {
        let help = help(parser, &["emit", "--help"]);
        let usage = help
            .lines()
            .find(|line| line.starts_with("Usage:"))
            .expect("help shows the usage");
        commands::missing_stage(usage)
    })
}

const COMMANDS: [&str; 8] = [
    "run", "build", "test", "check", "docs", "bundle", "emit", "census",
];

/// The error of a first argument that is neither a command nor an option.
fn unknown_command(first: &OsStr) -> Option<String> {
    let written = first.to_string_lossy();
    if written.starts_with('-') || COMMANDS.contains(&&*written) {
        return None;
    }
    if let Some(file) = given_file(first) {
        return Some(commands::file_as_command(file));
    }
    let meant = match &*written {
        "compile" => Some("build"),
        "exec" => Some("run"),
        "version" => Some("--version"),
        _ => closest(&written, COMMANDS),
    };
    Some(commands::unknown_command(&written, meant))
}

/// Returns `first` as a path if it's a source file rather than a command, as in
/// `faun hello.fn`.
fn given_file(first: &OsStr) -> Option<&Path> {
    let path = Path::new(first);
    let is_file = path.extension().is_some_and(|extension| extension == "fn") || path.is_file();
    is_file.then_some(path)
}

fn check() -> impl Parser<Invocation> {
    let target = target();
    let source = source("The source file to check");
    with_warnings(construct!(Command::Check { target, source }))
        .to_options()
        .descr("Check a program for errors without building it")
        .command("check")
}

fn build() -> impl Parser<Invocation> {
    let target = target_at_level();
    let source = source("The source file to compile");
    let output = short('o')
        .long("output")
        .help("Where to write the program; by default a file here, named after the source file, or after its folder for a `main.fn`")
        .argument::<PathBuf>("PATH")
        .optional();
    let symbols = long("symbols")
        .help("Name each function in the image with its source line and chain their frames, for a profiler or a debugger")
        .switch()
        .map(|named| {
            if named {
                SymbolTable::Written
            } else {
                SymbolTable::Omitted
            }
        });
    with_warnings(construct!(Command::Build {
        output,
        symbols,
        target,
        source,
    }))
    .to_options()
    .descr("Compile a program into an executable")
    .command("build")
}

fn run() -> impl Parser<Invocation> {
    let target = target_at_level();
    let source = source("The source file to compile and run");
    let args = positional::<OsString>("ARGS")
        .help("The program's own arguments: all that follows PATH")
        .many();
    with_warnings(construct!(Command::Run {
        target,
        source,
        args
    }))
    .to_options()
    .descr("Compile a program and run it")
    .command("run")
}

fn test() -> impl Parser<Invocation> {
    let target = target_at_level();
    let source = source("The source file whose package to test");
    let only = long("only")
        .help("Run only this module's expectations, or only the one at `MODULE:LINE`, as a failure shows it")
        .argument::<PathBuf>("MODULE")
        .map(selection)
        .optional();
    with_warnings(construct!(Command::Test {
        target,
        only,
        source
    }))
    .to_options()
    .descr("Run the expectations in a program's package")
    .command("test")
}

/// Reads the source file from `PATH`. For a folder, this is its `main.fn`.
/// Without a `PATH`, it's the `main.fn` in the current folder.
fn source(role: &str) -> impl Parser<PathBuf> {
    let help = format!("{role}, or a folder with a `main.fn`; by default the folder you are in");
    positional::<PathBuf>("PATH")
        .help(&help[..])
        .parse(|path| {
            if !path.is_dir() {
                return Ok(path);
            }
            let root = path.join(ROOT_MODULE);
            if root.is_file() {
                return Ok(root);
            }
            let folder = path
                .file_name()
                .map(|name| path.join(name).with_extension("fn"));
            let module = folder.filter(|module| module.is_file());
            Err(commands::no_source_file_in(&path, module.as_deref()))
        })
        .fallback_with(|| {
            let root = PathBuf::from(ROOT_MODULE);
            root.is_file()
                .then_some(root)
                .ok_or_else(commands::no_source_file)
        })
}

/// Reads `MODULE`, `MODULE:LINE` or `MODULE:LINE:COLUMN`.
fn selection(given: PathBuf) -> Selection {
    fn numbered(text: &str) -> Option<(&str, usize)> {
        let (before, number) = text.rsplit_once(':')?;
        Some((before, number.parse().ok()?))
    }
    let Some((before, last)) = given.to_str().and_then(numbered) else {
        return Selection {
            module: given,
            line: None,
        };
    };
    let (module, line) = numbered(before).unwrap_or((before, last));
    Selection {
        module: PathBuf::from(module),
        line: Some(line),
    }
}

fn stage(written: &str) -> Result<Stage, String> {
    match written {
        "barb" => Ok(Stage::Barb),
        "machine" => Ok(Stage::Machine),
        "claims" => Ok(Stage::Claims),
        "target" => Ok(Stage::Target),
        "storage" => Ok(Stage::Storage),
        _ => Err(commands::unknown_choice(&[
            "barb", "machine", "claims", "target", "storage",
        ])),
    }
}

fn emit() -> impl Parser<Invocation> {
    let target = target_at_level();
    let stage = positional::<String>("STAGE")
        .help("The stage to print: barb, machine, claims, target or storage, which is what each function and type does with memory")
        .parse(|written| stage(&written));
    let source = source("The source file to compile");
    let only = long("only")
        .help("Print one definition, by name, in place of the whole program")
        .argument::<String>("NAME")
        .optional();
    let after = long("after")
        .help("Show the result of a named pass in this stage; an unknown name lists them")
        .argument::<String>("PASS")
        .optional();
    let facts = long("facts")
        .help("Annotate final Barb with inferred bounds and storage facts, or print the layouts and contracts behind `storage`")
        .switch();
    let command = construct!(EmitCommand {
        facts,
        after,
        target,
        only,
        stage,
        source,
    })
    .map(Command::Emit);
    without_warnings(command)
        .to_options()
        .descr("Print a stage of a program's compilation")
        .command("emit")
}

fn bundle() -> impl Parser<Invocation> {
    let target = target();
    let output = short('o')
        .long("output")
        .help("The directory to write the bundle into")
        .argument::<PathBuf>("DIR")
        .fallback(PathBuf::from("."))
        .debug_fallback();
    let source = source("The root module of the package to bundle");
    without_warnings(construct!(Command::Bundle {
        target,
        output,
        source,
    }))
    .to_options()
    .descr("Write a package as a hash-named bundle for URL dependencies")
    .command("bundle")
}

/// Sorts the root modules of one package by target. Each target can have only
/// one.
fn one_for_each_target(mut roots: Vec<DocsRoot>) -> Result<Vec<DocsRoot>, String> {
    roots.sort_by_key(|root| targets::place(root.target));
    let twice = roots
        .windows(2)
        .find(|pair| pair[0].target.name() == pair[1].target.name());
    if let Some(pair) = twice {
        return Err(commands::roots_of_one_target(pair[0].target.name()));
    }
    Ok(roots)
}

fn docs() -> impl Parser<Invocation> {
    let output = short('o')
        .long("output")
        .help("The directory to write the website into")
        .argument::<PathBuf>("DIR")
        .fallback(PathBuf::from("site"))
        .debug_fallback();
    let source_url = long("source-url")
        .help("The package's directory online, or the one that all its root modules are under, to link each definition to its source; by default its GitHub repository at the checked-out tag")
        .argument::<String>("URL")
        .optional();
    let home_url = long("home-url")
        .help("A site to link to from each page's header, such as the project's own")
        .argument::<String>("URL")
        .optional();
    let target = target();
    let source = source(
        "The root module of the package to document. Where each target has one of its own, as `faun.host` does, give each after its `--target`: they become one website, which says what is only on some",
    );
    let roots = construct!(DocsRoot { target, source })
        .some(commands::no_source_file())
        .parse(one_for_each_target);
    with_warnings(
        construct!(DocsCommand {
            output,
            source_url,
            home_url,
            roots,
        })
        .map(Command::Docs),
    )
    .to_options()
    .descr("Write a package's documentation as a static website")
    .command("docs")
}

fn with_warnings(command: impl Parser<Command>) -> impl Parser<Invocation> {
    let on_warnings = long("deny-warnings")
        .help("Fail if the package has warnings")
        .switch()
        .map(|deny| {
            if deny {
                OnWarnings::Fail
            } else {
                OnWarnings::Continue
            }
        });
    // bpaf needs options to come before positional arguments.
    construct!(Invocation {
        on_warnings,
        command
    })
}

fn without_warnings(command: impl Parser<Command>) -> impl Parser<Invocation> {
    command.map(|command| Invocation {
        command,
        on_warnings: OnWarnings::Continue,
    })
}

fn target() -> impl Parser<&'static dyn Target> {
    long("target")
        .help("Machine to compile for")
        .argument::<String>("TARGET")
        .parse(|name| targets::named(&name))
        .fallback_with(|| targets::NATIVE.ok_or_else(commands::no_native_target))
        .debug_fallback()
}

fn target_at_level() -> impl Parser<&'static dyn Target> {
    let target = target();
    let level = long("level")
        .help("Instructions to assume the processor has, which change speed, never results: x86-64-v1, which every x86-64 processor runs, to x86-64-v4, or native for this machine's. The default is x86-64-v3")
        .argument::<String>("LEVEL")
        .optional()
        // This would make the usage line wrap. `--help` still lists it.
        .hide_usage();
    construct!(target, level).parse(|(target, level)| {
        level.map_or(Ok(target), |level| targets::at_level(target, &level))
    })
}

#[derive(Clone, Debug)]
pub(crate) struct CensusCommand {
    pub code: bool,
    pub source: PathBuf,
    pub output: Option<PathBuf>,
    pub args: Vec<OsString>,
}

fn census() -> impl Parser<Invocation> {
    let code = long("code")
        .help("Count executed target IR instructions instead of heap events")
        .switch();
    let source = source("The source file to compile and run");
    let output = short('o')
        .long("output")
        .help("Write the JSON report here (default stderr)")
        .argument::<PathBuf>("FILE")
        .optional();
    let args = positional::<OsString>("ARGS")
        .help("The program's own arguments: all that follows PATH")
        .many();
    with_warnings(
        construct!(CensusCommand {
            code,
            output,
            source,
            args
        })
        .map(Command::Census),
    )
    .to_options()
    .descr("Count allocations and lifetimes or executed code on x86-64 Linux")
    .command("census")
}
