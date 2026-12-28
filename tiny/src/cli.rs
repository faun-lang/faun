//! The command line that every compiler shares.
mod args;
mod image;

use crate::{Diagnostic, Emitter, FunId, Ssa, Target, modules};
use args::{Command, Invocation};
use faun_diagnostics::colors;
use faun_syntax::highlight::highlight;
use std::{
    fmt::Display,
    fs,
    io::{self, ErrorKind, Write},
    path::PathBuf,
    process::ExitCode,
    time::{Duration, Instant},
};

/// Runs the command in the process's arguments with these targets.
///
/// `build` compiles for the machine it runs on unless `--target` names another.
#[must_use]
pub fn main(targets: &[&dyn Target]) -> ExitCode {
    let result = match args::parse(targets) {
        Ok(Some(invocation)) => run(invocation),
        Ok(None) => print(args::HELP),
        Err(error) => {
            report_error(&error);
            return ExitCode::from(MISUSED);
        }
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

fn run(invocation: Invocation<'_>) -> Result<ExitCode> {
    let Invocation {
        command,
        target,
        source,
        output,
        time,
        args,
    } = invocation;
    match command {
        Command::Build => build(target, source, output, time),
        Command::Run => {
            let (path, text) = read(source)?;
            let mut emitter = modules::load(&path, &text)?.compile(target)?;
            image::run(&image::name(&path), emitter.finish(), &args)
        }
        Command::Check => {
            let (path, text) = read(source)?;
            modules::load(&path, &text)?.compile(&Unwritten)?;
            print(format_args!("checked {}\n", path.display()))
        }
    }
}

fn build(
    target: &dyn Target,
    source: PathBuf,
    output: Option<PathBuf>,
    time: bool,
) -> Result<ExitCode> {
    let start = Instant::now();
    let (source, text) = read(source)?;
    let read = start.elapsed();
    let package = modules::load(&source, &text)?;
    let loaded = start.elapsed();
    let mut emitter = package.compile(target)?;
    let compiled = start.elapsed();
    let image = emitter.finish();
    let finished = start.elapsed();
    let output = output.unwrap_or_else(|| image::name(&source).into());
    image::write(&source, &output, image)?;
    if time {
        report_times([read, loaded, compiled, finished, start.elapsed()]);
    }
    print(format_args!("wrote {}\n", output.display()))
}

/// Prints how long each stage took, from the times at which they ended.
fn report_times(ends: [Duration; 5]) {
    let mut start = Duration::ZERO;
    for (stage, end) in ["read", "load", "compile", "finish", "write"]
        .iter()
        .zip(ends)
    {
        report_time(stage, end.saturating_sub(start));
        start = end;
    }
    report_time("total", start);
}

fn report_time(stage: &str, time: Duration) {
    let milliseconds = time.as_secs_f64() * 1e3;
    report(format_args!("{stage:7} {milliseconds:8.3} ms\n"));
}

const ROOT_MODULE: &str = "main.fn";

/// Reads a file, or the `main.fn` in a folder, and returns its path too.
fn read(mut path: PathBuf) -> Result<(PathBuf, String)> {
    let mut text = fs::read_to_string(&path);
    if matches!(&text, Err(error) if error.kind() == ErrorKind::IsADirectory) {
        path.push(ROOT_MODULE);
        text = fs::read_to_string(&path);
    }
    match text {
        Ok(text) => Ok((path, text)),
        Err(error) => Err(format!("cannot read `{}`: {error}", path.display()).into()),
    }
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
