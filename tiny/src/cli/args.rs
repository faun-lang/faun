//! Parses the arguments with lexopt, which is quick because it reads one at a
//! time without building a parser.
use super::{ROOT_MODULE, Result};
use crate::{Diagnostic, Target};
use faun_diagnostics::closest;
use lexopt::{
    Arg::{Long, Short, Value},
    Parser,
};
use std::{
    env,
    ffi::{OsStr, OsString},
    path::PathBuf,
};

pub(super) const HELP: &str = "\
The Faun compiler

Usage: tiny-core run [OPTIONS] [PATH] [ARGS]...
       tiny-core build [OPTIONS] [PATH]
       tiny-core check [PATH]

Commands:
    run    Compile a program and run it with ARGS
    build  Compile a program into an executable
    check  Check a program for errors without building it

PATH is the source file, or a folder with a `main.fn`. By default it's the
folder you are in.

Options:
    -o, --output PATH    Where `build` writes the program. By default this is a
                         file here, named after the source file, or after its
                         folder for a `main.fn`
        --target TARGET  Machine to compile for
        --release        Make the program faster. It takes longer to compile
        --time           Print how long each stage of `build` took
    -h, --help           Print this help
";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Command {
    Run,
    Build,
    Check,
}

pub(super) struct Invocation<'a> {
    pub(super) command: Command,
    pub(super) target: &'a dyn Target,
    pub(super) source: PathBuf,
    pub(super) output: Option<PathBuf>,
    pub(super) release: bool,
    pub(super) time: bool,
    /// The program's own arguments, for `run`.
    pub(super) args: Vec<OsString>,
}

/// Returns `None` if the arguments ask for help.
pub(super) fn parse<'a>(targets: &[&'a dyn Target]) -> Result<Option<Invocation<'a>>> {
    let mut parser = Parser::from_env();
    let command = match parser.next().map_err(wrong)? {
        None | Some(Short('h') | Long("help")) => return Ok(None),
        Some(Value(name)) => command(&name)?,
        Some(option) => return Err(wrong(option.unexpected())),
    };
    let (mut source, mut output, mut target) = (None, None, None);
    let (mut release, mut time, mut args) = (false, false, Vec::new());
    while let Some(arg) = parser.next().map_err(wrong)? {
        match arg {
            Short('h') | Long("help") => return Ok(None),
            Short('o') | Long("output") if command == Command::Build => {
                output = Some(parser.value().map_err(wrong)?.into());
            }
            Long("release") if command != Command::Check => release = true,
            Long("time") if command == Command::Build => time = true,
            Long("target") if command != Command::Check => {
                target = Some(parser.value().map_err(wrong)?);
            }
            Value(path) if source.is_none() => {
                source = Some(path.into());
                if command == Command::Run {
                    args = parser.raw_args().map_err(wrong)?.collect();
                }
            }
            other => return Err(wrong(other.unexpected())),
        }
    }
    Ok(Some(Invocation {
        command,
        target: find_target(targets, target)?,
        source: source.unwrap_or_else(|| ROOT_MODULE.into()),
        output,
        release,
        time,
        args,
    }))
}

#[expect(clippy::needless_pass_by_value, reason = "`map_err` passes a value")]
fn wrong(error: lexopt::Error) -> Diagnostic {
    Diagnostic::new(error.to_string()).help("see `tiny-core --help`")
}

fn command(name: &OsStr) -> Result<Command> {
    let name = name.to_string_lossy();
    Ok(match &*name {
        "run" => Command::Run,
        "build" => Command::Build,
        "check" => Command::Check,
        _ => {
            let help = closest(&name, ["run", "build", "check"]).map_or_else(
                || "see `tiny-core --help`".to_owned(),
                |meant| format!("did you mean `{meant}`?"),
            );
            return Err(Diagnostic::new(format!("unknown command `{name}`")).help(help));
        }
    })
}

/// Without a name, this is the target for this machine, or the only one.
fn find_target<'a>(targets: &[&'a dyn Target], name: Option<OsString>) -> Result<&'a dyn Target> {
    if let (None, [target]) = (&name, targets) {
        return Ok(*target);
    }
    let host = || format!("{}-{}", env::consts::ARCH, env::consts::OS).into();
    let name = name.unwrap_or_else(host);
    let found = targets.iter().find(|target| name == target.name());
    found.copied().ok_or_else(|| {
        let names: Vec<_> = targets.iter().map(|target| target.name()).collect();
        let name = name.to_string_lossy();
        let expected = match &*names {
            [before @ .., last] if !before.is_empty() => {
                format!("{} or {last}", before.join(", "))
            }
            names => names.concat(),
        };
        format!("unknown target `{name}`, expected {expected}").into()
    })
}
