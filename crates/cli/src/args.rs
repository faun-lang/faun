//! The `faun` command line, parsed into a [`Command`].

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use bpaf::{
    Args, Doc, OptionParser, ParseFailure, Parser, choice, construct, long, positional, short,
};
use faun_frontend::platform::DebugMode;
use faun_machine::targets::{SymbolTable, Target};

use crate::targets;

#[derive(Clone, Debug)]
pub(crate) struct ReportCommand {
    pub target: &'static dyn Target,
    pub source: PathBuf,
    pub runtime: bool,
    pub only: Option<String>,
}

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
pub(crate) struct DiffCommand {
    pub target: &'static dyn Target,
    pub source: PathBuf,
    pub pass: String,
    pub only: Option<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct DocsCommand {
    pub target: &'static dyn Target,
    pub source: PathBuf,
    pub output: PathBuf,
    pub source_url: Option<String>,
    pub home_url: Option<String>,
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
        output: PathBuf,
        symbols: SymbolTable,
        debug: DebugMode,
    },
    Census(CensusCommand),
    Run {
        target: &'static dyn Target,
        source: PathBuf,
        debug: DebugMode,
        /// The program's arguments, after its own name.
        args: Vec<OsString>,
    },
    Test {
        target: &'static dyn Target,
        source: PathBuf,
        debug: DebugMode,
    },
    Diff(DiffCommand),
    Time {
        target: &'static dyn Target,
        source: PathBuf,
    },
    ListPasses,
    Emit(EmitCommand),
    Report(ReportCommand),
    Bundle {
        target: &'static dyn Target,
        source: PathBuf,
        output: PathBuf,
    },
    Docs(DocsCommand),
    Fetch {
        source: PathBuf,
    },
    Uses {
        source: PathBuf,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct Invocation {
    pub(crate) command: Command,
    pub(crate) reports: Reports,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Reports {
    pub(crate) color: Color,
    pub(crate) on_warnings: OnWarnings,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OnWarnings {
    Continue,
    Fail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Color {
    /// Colours where standard error is a terminal, unless the environment says.
    Auto,
    Always,
    Never,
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
}

/// Parses this process's arguments, exiting on help, the version or an error.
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

/// The exit status for misuse, as cargo, go and clap's tools use; a program
/// that fails to compile exits 1.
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
                    .unwrap_or_else(|| format!("error: {message}{}", file_hint(&given[0]))),
            )
        }
    }
}

fn parser() -> OptionParser<Invocation> {
    choice([
        check().boxed(),
        build().boxed(),
        run().boxed(),
        census().boxed(),
        test().boxed(),
        emit().boxed(),
        diff().boxed(),
        time().boxed(),
        report().boxed(),
        bundle().boxed(),
        docs().boxed(),
        fetch().boxed(),
        uses().boxed(),
    ])
    .to_options()
    .descr("The Faun compiler")
    .version(env!("CARGO_PKG_VERSION"))
    .footer(examples())
}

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
        // A newline then a space is a line break to bpaf, which a newline
        // then four spaces would make a code block, left out of short help.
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

fn describe_missing_argument(
    parser: &OptionParser<Invocation>,
    command: &str,
    message: &str,
) -> Option<String> {
    let expected = message.strip_prefix("expected `")?;
    // The alternative form of emit takes no positional arguments. bpaf
    // includes that flag in both missing-argument messages.
    let metavar = if command == "emit" {
        expected.split_once("` or `--list-passes`")?.0
    } else {
        expected.strip_suffix("`, pass `--help` for usage information")?
    };
    let needed = describe_positional(command, metavar)?;
    let help = help(parser, &[command, "--help"]);
    let usage = help
        .lines()
        .skip_while(|line| !line.starts_with("Usage:"))
        .take_while(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n");
    Some(format!(
        "error: faun {command} needs {needed}\n\n{usage}\n\nFor more, try `faun {command} --help`"
    ))
}

fn describe_positional(command: &str, metavar: &str) -> Option<&'static str> {
    match (command, metavar) {
        ("check" | "build" | "run" | "test" | "emit" | "diff" | "time" | "report", "PATH") => {
            Some("a source file")
        }
        ("bundle" | "fetch" | "uses", "PATH") => Some("a package's root module"),
        ("emit", "STAGE") => Some("a stage to print: barb, machine, claims or target"),
        _ => None,
    }
}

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
    with_reports(construct!(Command::Check { target, source }))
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
    let debug = debug();
    with_reports(construct!(Command::Build {
        output,
        symbols,
        debug,
        target,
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
    let args = positional::<OsString>("ARGS")
        .help("The program's own arguments; write `--` before any that look like options")
        .many();
    with_reports(construct!(Command::Run {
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
    with_reports(construct!(Command::Test {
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
    let only = definition();
    let after = long("after")
        .help("Show the result of a named pass in this stage")
        .argument::<String>("PASS")
        .optional();
    let list = long("list-passes")
        .help("List passes without compiling a file")
        .req_flag(Command::ListPasses);
    let facts = long("facts")
        .help("Annotate final Barb with inferred bounds and storage facts")
        .switch();
    let print = construct!(EmitCommand {
        facts,
        after,
        target,
        only,
        stage,
        source,
    })
    .map(Command::Emit);
    with_color(construct!([print, list]))
        .to_options()
        .descr("Print an intermediate stage of a program")
        .command("emit")
}

fn definition() -> impl Parser<Option<String>> {
    long("only")
        .help("Print one definition, by name, in place of the whole program")
        .argument::<String>("NAME")
        .optional()
}

fn diff() -> impl Parser<Invocation> {
    let target = target();
    let source = positional::<PathBuf>("PATH").help("The source file to compile");
    let pass = long("pass")
        .help("The pass to compare, qualified by stage when ambiguous (machine:simplify)")
        .argument::<String>("PASS");
    let only = definition();
    with_color(
        construct!(DiffCommand {
            target,
            pass,
            only,
            source
        })
        .map(Command::Diff),
    )
    .to_options()
    .descr("Show what one compiler pass changed")
    .command("diff")
}

fn time() -> impl Parser<Invocation> {
    let target = target();
    let source = positional::<PathBuf>("PATH").help("The source file to compile");
    with_reports(construct!(Command::Time { target, source }))
        .to_options()
        .descr("Time one compilation without writing or running the image")
        .command("time")
}

fn report() -> impl Parser<Invocation> {
    let target = target();
    let runtime = long("runtime")
        .help("Include compiler and host routines and machine field offsets")
        .switch();
    let only = long("only")
        .help("Select a type or function by name")
        .argument::<String>("NAME")
        .optional();
    let source = positional::<PathBuf>("PATH").help("The source file to compile");
    with_color(
        construct!(ReportCommand {
            target,
            runtime,
            only,
            source
        })
        .map(Command::Report),
    )
    .to_options()
    .descr("Show data layouts, function contracts and memory decisions")
    .command("report")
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

fn docs() -> impl Parser<Invocation> {
    let target = target();
    let output = short('o')
        .long("output")
        .help("The directory to write the website into")
        .argument::<PathBuf>("DIR")
        .fallback(PathBuf::from("site"))
        .debug_fallback();
    let source_url = long("source-url")
        .help("The package's directory online, to link each definition to its source; by default its GitHub repository at the checked-out tag")
        .argument::<String>("URL")
        .optional();
    let home_url = long("home-url")
        .help("A site to link to from each page's header, such as the project's own")
        .argument::<String>("URL")
        .optional();
    let source = positional::<PathBuf>("PATH").help("The root module of the package to document");
    with_reports(
        construct!(DocsCommand {
            target,
            output,
            source_url,
            home_url,
            source,
        })
        .map(Command::Docs),
    )
    .to_options()
    .descr("Write a package's documentation as a static website")
    .command("docs")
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

fn debug() -> impl Parser<DebugMode> {
    long("debug")
        .help("Write the argument of each `dbg` to standard error")
        .switch()
        .map(DebugMode::from)
}

fn with_reports(command: impl Parser<Command>) -> impl Parser<Invocation> {
    let color = color();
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
    let reports = construct!(Reports { color, on_warnings });
    // Options go before what a subcommand takes positionally.
    construct!(Invocation { reports, command })
}

fn with_color(command: impl Parser<Command>) -> impl Parser<Invocation> {
    let color = color();
    // Options go before what a subcommand takes positionally.
    construct!(color, command).map(|(color, command)| Invocation {
        command,
        reports: Reports {
            color,
            on_warnings: OnWarnings::Continue,
        },
    })
}

fn color() -> impl Parser<Color> {
    long("color")
        .help("When to colour diagnostics: auto, always or never")
        .argument::<String>("WHEN")
        .parse(|when| match when.as_str() {
            "auto" => Ok(Color::Auto),
            "always" => Ok(Color::Always),
            "never" => Ok(Color::Never),
            _ => Err("expected auto, always or never"),
        })
        .fallback(Color::Auto)
}

fn target() -> impl Parser<&'static dyn Target> {
    let target = long("target")
        .help("Machine to compile for")
        .argument::<String>("TARGET")
        .parse(|name| targets::named(&name))
        .fallback_with(|| targets::NATIVE.ok_or(NO_NATIVE))
        .debug_fallback();
    let level = long("level")
        .help("Instructions to assume the processor has, which change speed, never results: x86-64-v1, which every x86-64 processor runs, to x86-64-v4, or native for this machine's. The default is x86-64-v3")
        .argument::<String>("LEVEL")
        .optional()
        // Kept out of the usage line, which it would wrap; `--help` lists it.
        .hide_usage();
    construct!(target, level).parse(|(target, level)| {
        level.map_or(Ok(target), |level| targets::at_level(target, &level))
    })
}

const NO_NATIVE: &str = "this machine is not a target, so `--target` is needed";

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
    let source = positional::<PathBuf>("PATH").help("The source file to compile and run");
    let output = short('o')
        .long("output")
        .help("Write the JSON report here (default stderr)")
        .argument::<PathBuf>("FILE")
        .optional();
    let args = positional::<OsString>("ARGS").many();
    with_reports(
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
