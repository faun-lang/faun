//! The command line that every compiler shares.
mod args;
mod help;
mod image;

use crate::{Diagnostic, Emitter, FunId, Ssa, Target, modules, standard};
use args::{Command, Parsed};
use faun_diagnostics::colors;
use faun_syntax::highlight::highlight;
use std::{
    env,
    fmt::Display,
    fs,
    io::{self, ErrorKind, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    time::{Duration, Instant},
};

/// Runs the command in the process's arguments with these targets.
///
/// `build` compiles for the machine it runs on unless `--target` names another.
#[must_use]
pub fn main(targets: &[&dyn Target]) -> ExitCode {
    let mut args = env::args_os();
    let program = args.next().unwrap_or_default();
    let parsed = match args::parse(targets, args) {
        Ok(parsed) => parsed,
        Err(error) => {
            report(error.display(&args::program_name(&program)));
            return ExitCode::from(MISUSED);
        }
    };
    let result = match parsed {
        Parsed::Command(command) => run(command),
        Parsed::Help(topic) => print(topic.help(&args::program_name(&program), targets)),
        Parsed::Version => print(format_args!(
            "{} {}\n",
            args::program_name(&program),
            env!("CARGO_PKG_VERSION")
        )),
    };
    result.unwrap_or_else(|error| {
        report_error(&error);
        ExitCode::FAILURE
    })
}

/// The exit status for wrong arguments. A program that fails to compile exits
/// with 1.
const MISUSED: u8 = 2;

type Result<T> = std::result::Result<T, Diagnostic>;

fn run(command: Command<'_>) -> Result<ExitCode> {
    match command {
        Command::Build {
            target,
            source,
            output,
        } => build(target, source, output),
        Command::Run {
            target,
            source,
            args,
        } => {
            let source = Source::read(source)?;
            let mut emitter = modules::load(&source.path, &source.text)?.compile(target)?;
            image::run(&image::name(&source.path), emitter.finish(), &args)
        }
        Command::Check { source } => {
            let Source { path, text } = Source::read(source)?;
            modules::load(&path, &text)?.compile(&Unwritten)?;
            print(format_args!("checked {}\n", path.display()))
        }
        Command::Library { name } => print(standard::report(name.as_deref())?),
    }
}

fn build(
    target: &dyn Target,
    source: Option<PathBuf>,
    output: Option<PathBuf>,
) -> Result<ExitCode> {
    let start = Instant::now();
    let source = Source::read(source)?;
    let read = start.elapsed();
    let package = modules::load(&source.path, &source.text)?;
    let loaded = start.elapsed();
    let mut emitter = package.compile(target)?;
    let compiled = start.elapsed();
    let image = emitter.finish();
    let finished = start.elapsed();
    let output = output.unwrap_or_else(|| image::name(&source.path).into());
    image::write(&source.path, &output, image)?;
    if env::var_os("TINY_TIME").is_some() {
        let times = [read, loaded, compiled, finished, start.elapsed()];
        report(format_args!("{}\n", times.map(nanoseconds).join(" ")));
    }
    print(format_args!("wrote {}\n", output.display()))
}

fn nanoseconds(time: Duration) -> String {
    time.as_nanos().to_string()
}

const ROOT_MODULE: &str = "main.fn";

/// The main file of a program.
struct Source {
    path: PathBuf,
    text: String,
}

impl Source {
    /// Reads a file, or the `main.fn` in a folder. Without a path, this is the
    /// current folder.
    fn read(given: Option<PathBuf>) -> Result<Self> {
        let Some(path) = given else {
            return Self::open(ROOT_MODULE.into()).map_err(|(path, error)| match error.kind() {
                ErrorKind::NotFound => {
                    Diagnostic::new("this folder has no `main.fn`, so a source file is needed")
                }
                _ => cannot_read(&path, &error),
            });
        };
        Self::open(path).or_else(|(path, error)| match error.kind() {
            ErrorKind::IsADirectory => {
                Self::open(path.join(ROOT_MODULE)).map_err(|(file, error)| match error.kind() {
                    ErrorKind::NotFound => {
                        Diagnostic::new(format!("folder `{}` has no `main.fn`", path.display()))
                    }
                    _ => cannot_read(&file, &error),
                })
            }
            ErrorKind::NotFound => {
                let error = cannot_read(&path, &error);
                Err(match with_suffix(&path) {
                    Some(meant) => error.help(format!("did you mean `{}`?", meant.display())),
                    None => error,
                })
            }
            _ => Err(cannot_read(&path, &error)),
        })
    }

    fn open(path: PathBuf) -> std::result::Result<Self, (PathBuf, io::Error)> {
        match fs::read_to_string(&path) {
            Ok(text) => Ok(Self { path, text }),
            Err(error) => Err((path, error)),
        }
    }
}

fn cannot_read(path: &Path, error: &io::Error) -> Diagnostic {
    Diagnostic::new(format!("cannot read `{}`: {error}", path.display()))
}

/// Returns `hello.fn` for `hello`, if that file exists.
fn with_suffix(path: &Path) -> Option<PathBuf> {
    let mut file = path.as_os_str().to_owned();
    file.push(".fn");
    let file = PathBuf::from(file);
    file.is_file().then_some(file)
}

/// Checks a program without writing an executable.
struct Unwritten;

impl Target for Unwritten {
    fn name(&self) -> &'static str {
        "none"
    }

    fn begin(&self, _: usize) -> Box<dyn Emitter> {
        Box::new(Self)
    }
}

impl Emitter for Unwritten {
    fn function(&mut self, _: FunId, _: &Ssa) {}

    fn finish(&mut self) -> &[u8] {
        &[]
    }
}

/// Prints to standard output, which can close early, as when piped to `head`.
fn print(text: impl Display) -> Result<ExitCode> {
    match write!(io::stdout(), "{text}") {
        Err(error) if error.kind() != ErrorKind::BrokenPipe => {
            Err(format!("cannot write standard output: {error}").into())
        }
        _ => Ok(ExitCode::SUCCESS),
    }
}

fn report_error(error: &Diagnostic) {
    if colors(&io::stderr()) {
        report(format_args!("{}\n", error.colored(highlight)));
    } else {
        report(format_args!("{error}\n"));
    }
}

/// Ignores a failure, because there is nowhere left to report it.
fn report(text: impl Display) {
    write!(io::stderr(), "{text}").ok();
}
