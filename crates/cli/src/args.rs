//! The `faun` command line: what each subcommand takes, parsed into a
//! [`Command`].

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use bpaf::{
    Args, Doc, OptionParser, ParseFailure, Parser, choice, construct, long, positional, short,
};
use faun_core::targets::{Favour, SymbolTable, Target};

use crate::{NATIVE, TARGETS};

#[derive(Clone, Debug)]
pub(crate) enum Command {
    Check {
        target: &'static dyn Target,
        source: PathBuf,
    },
    Build {
        target: &'static dyn Target,
        source: PathBuf,
        output: PathBuf,
        favour: Favour,
        symbols: SymbolTable,
        debug: bool,
    },
    Run {
        target: &'static dyn Target,
        source: PathBuf,
        debug: bool,
        /// What the program is run with, after its own name.
        args: Vec<String>,
    },
    Test {
        target: &'static dyn Target,
        source: PathBuf,
        debug: bool,
    },
    Emit {
        target: &'static dyn Target,
        stage: Stage,
        source: PathBuf,
    },
    Bundle {
        target: &'static dyn Target,
        source: PathBuf,
        output: PathBuf,
    },
    Fetch {
        source: PathBuf,
    },
    Uses {
        source: PathBuf,
    },
}

/// A command, and how its diagnostics are coloured.
#[derive(Clone, Debug)]
pub(crate) struct Invocation {
    pub(crate) command: Command,
    pub(crate) color: Color,
}

/// Whether diagnostics are coloured, as `--color` says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Color {
    /// Where standard error is a terminal, unless the environment says.
    Auto,
    Always,
    Never,
}

/// An intermediate stage `emit` prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stage {
    Barb,
    Machine,
    /// Machine IR with every claim to a managed value written where it is
    /// taken and given up, as legalization reads it.
    Claims,
    /// The target's own rendering of what it encodes.
    Target,
}

/// Parse this process's arguments, printing help, the version or an error
/// and exiting where they ask for no command.
pub(crate) fn parse() -> Invocation {
    let given: Vec<OsString> = std::env::args_os().skip(1).collect();
    match parse_arguments(&given) {
        ParseOutcome::Command(invocation) => invocation,
        ParseOutcome::Out(text) => {
            println!("{text}");
            std::process::exit(0)
        }
        ParseOutcome::Misused(text) => {
            eprintln!("{text}");
            std::process::exit(MISUSED)
        }
    }
}

/// How `faun` exits when its arguments ask for nothing it can do, as
/// cargo, go and clap's tools do, apart from a program that fails to
/// compile, which exits 1.
const MISUSED: i32 = 2;

/// What arguments ask for.
enum ParseOutcome {
    Command(Invocation),
    /// Help or the version, asked for: written to standard output.
    Out(String),
    /// No command, or one missing what it needs: written to standard error.
    Misused(String),
}

/// What `given`, the arguments after the program's name, ask for.
fn parse_arguments(given: &[OsString]) -> ParseOutcome {
    let parser = parser();
    if given.is_empty() {
        return ParseOutcome::Misused(help(&parser, &["--help"]));
    }
    match parser.run_inner(Args::from(given).set_name("faun")) {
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
            let first = given[0].to_string_lossy();
            ParseOutcome::Misused(
                describe_missing_argument(&parser, &first, message)
                    .unwrap_or_else(|| format!("Error: {message}{}", file_hint(&given[0]))),
            )
        }
    }
}

/// Every command, parsed into a [`Command`] and its `--color`.
fn parser() -> OptionParser<Invocation> {
    choice([
        check().boxed(),
        build().boxed(),
        run().boxed(),
        test().boxed(),
        emit().boxed(),
        bundle().boxed(),
        fetch().boxed(),
        uses().boxed(),
    ])
    .to_options()
    .descr("The Faun compiler")
    .version(env!("CARGO_PKG_VERSION"))
    .footer(examples())
}

/// The examples closing the help, each a real invocation and what it does.
const EXAMPLES: [Example; 5] = [
    Example {
        invocation: "faun run hello.fn",
        what: "Compile hello.fn and run it",
    },
    Example {
        invocation: "faun build -o hello hello.fn",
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
];

/// An invocation shown in the help, and what it does.
struct Example {
    invocation: &'static str,
    what: &'static str,
}

/// [`EXAMPLES`] as a section of help, a column each, indented as bpaf
/// indents its own sections.
fn examples() -> Doc {
    let width = EXAMPLES
        .iter()
        .map(|example| example.invocation.len())
        .max()
        .unwrap_or(0);
    let mut doc = Doc::default();
    doc.emphasis("Examples:");
    for Example { invocation, what } in EXAMPLES {
        // A newline then a space is a line break to bpaf, which a newline
        // then four spaces would make a code block, left out of short help.
        doc.text("\n ");
        doc.literal(&format!("    {invocation:width$}  "));
        doc.text(what);
    }
    doc
}

/// The help `args` ask `parser` for, as it would print it.
fn help(parser: &OptionParser<Invocation>, args: &[&str]) -> String {
    match parser.run_inner(Args::from(args).set_name("faun")) {
        Err(ParseFailure::Stdout(doc, full)) => doc.monochrome(full).trim_end().to_owned(),
        _ => unreachable!("--help is always answered with help"),
    }
}

/// Where `message` says `command`, the first argument, was given without an argument it needs,
/// that said in words, with the command's usage.
fn describe_missing_argument(
    parser: &OptionParser<Invocation>,
    command: &str,
    message: &str,
) -> Option<String> {
    let metavar = message
        .strip_prefix("expected `")?
        .strip_suffix("`, pass `--help` for usage information")?;
    let needed = describe_positional(command, metavar)?;
    let usage = help(parser, &[command, "--help"])
        .lines()
        .find(|line| line.starts_with("Usage:"))?
        .to_owned();
    Some(format!(
        "Error: faun {command} needs {needed}\n\n{usage}\n\nFor more, try `faun {command} --help`"
    ))
}

/// What each command's positional argument is, in words.
fn describe_positional(command: &str, metavar: &str) -> Option<&'static str> {
    match (command, metavar) {
        ("check" | "build" | "run" | "test" | "emit", "PATH") => Some("a source file"),
        ("bundle" | "fetch" | "uses", "PATH") => Some("a package's root module"),
        ("emit", "STAGE") => Some("a stage to print: barb, machine or target"),
        _ => None,
    }
}

/// Where `first`, the first argument, names a source file rather than a
/// command, how to run it.
fn file_hint(first: &OsStr) -> String {
    let path = Path::new(first);
    let file = path.extension().is_some_and(|extension| extension == "fn") || path.is_file();
    if file && !first.to_string_lossy().starts_with('-') {
        format!("\n\nhelp: did you mean `faun run {}`?", path.display())
    } else {
        String::new()
    }
}

fn check() -> impl Parser<Invocation> {
    let target = target();
    let source = positional::<PathBuf>("PATH").help("The source file to check");
    with_color(construct!(Command::Check { target, source }))
        .to_options()
        .descr("Check a program for errors without building it")
        .command("check")
}

fn build() -> impl Parser<Invocation> {
    let target = target();
    let source = positional::<PathBuf>("PATH").help("The source file to compile");
    let output = short('o')
        .long("output")
        .help("Where to write artifacts")
        .argument::<PathBuf>("PATH")
        .fallback(PathBuf::from("a.out"))
        .debug_fallback();
    let favour = long("small")
        .help("Favour a smaller program over a faster one")
        .switch()
        .map(|small| if small { Favour::Size } else { Favour::Speed });
    let symbols = long("symbols")
        .help("Name each function in the image and chain their frames, for a profiler or a disassembler")
        .switch()
        .map(|named| {
            if named {
                SymbolTable::Written
            } else {
                SymbolTable::Omitted
            }
        });
    let debug = debug();
    with_color(construct!(Command::Build {
        output,
        symbols,
        debug,
        target,
        favour,
        source,
    }))
    .to_options()
    .descr("Compile a program into an executable")
    .command("build")
}

fn run() -> impl Parser<Invocation> {
    let target = target();
    let debug = debug();
    let source = positional::<PathBuf>("PATH").help("The source file to compile and run");
    let args = positional::<String>("ARGS")
        .help("What the program is run with; after `--`, even what looks like an option")
        .many();
    with_color(construct!(Command::Run {
        target,
        debug,
        source,
        args
    }))
    .to_options()
    .descr("Compile a program and run it")
    .command("run")
}

fn test() -> impl Parser<Invocation> {
    let target = target();
    let debug = debug();
    let source = positional::<PathBuf>("PATH").help("The source file whose package to test");
    with_color(construct!(Command::Test {
        target,
        debug,
        source
    }))
    .to_options()
    .descr("Run the expectations in a program's package")
    .command("test")
}

fn emit() -> impl Parser<Invocation> {
    let target = target();
    let stage = positional::<String>("STAGE")
        .help("The stage to print: barb, machine, claims or target")
        .parse(|stage| match stage.as_str() {
            "barb" => Ok(Stage::Barb),
            "machine" => Ok(Stage::Machine),
            "claims" => Ok(Stage::Claims),
            "target" => Ok(Stage::Target),
            _ => Err("expected barb, machine, claims or target"),
        });
    let source = positional::<PathBuf>("PATH").help("The source file to compile");
    with_color(construct!(Command::Emit {
        target,
        stage,
        source,
    }))
    .to_options()
    .descr("Print an intermediate stage of a program")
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
    let source = positional::<PathBuf>("PATH").help("The root module of the package to bundle");
    with_color(construct!(Command::Bundle {
        target,
        output,
        source,
    }))
    .to_options()
    .descr("Write a package as a hash-named bundle for URL dependencies")
    .command("bundle")
}

fn fetch() -> impl Parser<Invocation> {
    let source = positional::<PathBuf>("PATH").help("The root module of the package");
    with_color(construct!(Command::Fetch { source }))
        .to_options()
        .descr("Download a package's URL dependencies for offline builds")
        .command("fetch")
}

fn uses() -> impl Parser<Invocation> {
    let source = positional::<PathBuf>("PATH").help("The root module of the package");
    with_color(construct!(Command::Uses { source }))
        .to_options()
        .descr("Print the tree of packages a package uses")
        .command("uses")
}

/// `--debug`: whether each `dbg` writes what it is handed on standard
/// error.
fn debug() -> impl Parser<bool> {
    long("debug")
        .help("Write what each `dbg` is handed on standard error")
        .switch()
}

/// A subcommand's own arguments, with `--color`.
fn with_color(command: impl Parser<Command>) -> impl Parser<Invocation> {
    let color = long("color")
        .help("When to colour diagnostics: auto, always or never")
        .argument::<String>("WHEN")
        .parse(|when| match when.as_str() {
            "auto" => Ok(Color::Auto),
            "always" => Ok(Color::Always),
            "never" => Ok(Color::Never),
            _ => Err("expected auto, always or never"),
        })
        .fallback(Color::Auto);
    // Options go before what a subcommand takes positionally.
    construct!(color, command).map(|(color, command)| Invocation { command, color })
}

/// `--target`, defaulting to [`NATIVE`] and required where there is none.
fn target() -> impl Parser<&'static dyn Target> {
    long("target")
        .help("Machine to compile for")
        .argument::<String>("TARGET")
        .parse(|name| {
            TARGETS
                .into_iter()
                .find(|target| target.name() == name)
                .ok_or_else(|| unknown_target(&name))
        })
        .fallback_with(|| NATIVE.ok_or(NO_NATIVE))
        .debug_fallback()
}

const NO_NATIVE: &str = "no target runs on this machine, so --target is required";

fn unknown_target(name: &str) -> String {
    let known = TARGETS
        .iter()
        .map(|target| target.name())
        .collect::<Vec<_>>()
        .join(", ");
    format!("unknown target `{name}`, expected: {known}")
}
