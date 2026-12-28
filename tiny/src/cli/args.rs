//! Parses the arguments. Building a small program takes about 0.1 ms, so this
//! uses lexopt, which reads one argument at a time without building a parser.
use super::help;
use crate::Target;
use faun_diagnostics::closest;
use lexopt::{
    Arg::{Long, Short, Value},
    Parser, ValueExt,
};
use std::{
    borrow::Cow,
    env,
    ffi::{OsStr, OsString},
    fmt::{self, Display},
    path::{Path, PathBuf},
};

pub(super) enum Parsed<'a> {
    Command(Command<'a>),
    Help(Topic),
    Version,
}

/// Without a `source`, a command uses the `main.fn` in the current folder.
pub(super) enum Command<'a> {
    Build {
        target: &'a dyn Target,
        source: Option<PathBuf>,
        output: Option<PathBuf>,
    },
    Run {
        target: &'a dyn Target,
        source: Option<PathBuf>,
        args: Vec<OsString>,
    },
    Check {
        source: Option<PathBuf>,
    },
    /// Describes the library as the compiler sees it, for work on the compiler.
    Library {
        name: Option<String>,
    },
}

/// What a help text is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Topic {
    Commands,
    Run,
    Build,
    Check,
    Library,
}

/// The commands that the help lists.
const COMMANDS: [&str; 3] = ["run", "build", "check"];

#[derive(Debug)]
pub(super) enum Misuse {
    NoCommand,
    File(PathBuf),
    UnknownCommand(String),
    /// The argument as it was written, to a command.
    Unexpected(Topic, String),
    Invalid(String),
}

impl From<lexopt::Error> for Misuse {
    fn from(error: lexopt::Error) -> Self {
        Self::Invalid(error.to_string())
    }
}

type Result<T> = std::result::Result<T, Misuse>;

pub(super) fn parse<'a>(
    targets: &[&'a dyn Target],
    args: impl Iterator<Item = OsString>,
) -> Result<Parsed<'a>> {
    let mut parser = Parser::from_args(args);
    let topic = match parser.next()? {
        None => return Err(Misuse::NoCommand),
        Some(Short('h') | Long("help")) => return Ok(Parsed::Help(Topic::Commands)),
        Some(Short('V') | Long("version")) => return Ok(Parsed::Version),
        Some(Value(name)) if name == "help" => {
            return Ok(Parsed::Help(match parser.next()? {
                Some(Value(name)) => Topic::named(&name)?,
                _ => Topic::Commands,
            }));
        }
        Some(Value(name)) => Topic::named(&name)?,
        Some(option) => return Err(unexpected(Topic::Commands, option)),
    };

    let Some(given) = Given::read(topic, targets, &mut parser)? else {
        return Ok(Parsed::Help(topic));
    };
    given.command(topic, targets).map(Parsed::Command)
}

/// The arguments after a command's name.
#[derive(Default)]
struct Given<'a> {
    source: Option<OsString>,
    output: Option<PathBuf>,
    target: Option<&'a dyn Target>,
    args: Vec<OsString>,
}

impl<'a> Given<'a> {
    /// Returns `None` if they ask for help.
    fn read(topic: Topic, targets: &[&'a dyn Target], parser: &mut Parser) -> Result<Option<Self>> {
        let mut given = Self::default();
        while !(topic == Topic::Run && given.read_program_arguments(parser)) {
            let Some(arg) = parser.next()? else { break };
            match arg {
                Short('h') | Long("help") => return Ok(None),
                Short('o') | Long("output") if topic == Topic::Build => {
                    given.output = Some(parser.value()?.into());
                }
                Long("target") if matches!(topic, Topic::Build | Topic::Run) => {
                    given.target = Some(named(targets, &parser.value()?)?);
                }
                Value(path) if given.source.is_none() => given.source = Some(path),
                other => return Err(unexpected(topic, other)),
            }
        }
        Ok(Some(given))
    }

    /// Takes all that is left once the source file is known. `run -- a` passes
    /// `a` to the program in `main.fn`.
    fn read_program_arguments(&mut self, parser: &mut Parser) -> bool {
        let Some(mut rest) = parser.try_raw_args() else {
            return false;
        };
        let separated = rest.next_if(|next| next == "--").is_some();
        if !separated && self.source.is_none() {
            return false;
        }
        self.args.extend(rest);
        true
    }

    fn command(self, topic: Topic, targets: &[&'a dyn Target]) -> Result<Command<'a>> {
        let target = || self.target.map_or_else(|| native(targets), Ok);
        Ok(match topic {
            Topic::Build => Command::Build {
                target: target()?,
                source: self.source.map(PathBuf::from),
                output: self.output,
            },
            Topic::Run => Command::Run {
                target: runnable(target()?)?,
                source: self.source.map(PathBuf::from),
                args: self.args,
            },
            Topic::Check => Command::Check {
                source: self.source.map(PathBuf::from),
            },
            Topic::Library => Command::Library {
                name: self.source.map(ValueExt::string).transpose()?,
            },
            Topic::Commands => return Err(Misuse::NoCommand),
        })
    }
}

fn runnable(target: &dyn Target) -> Result<&dyn Target> {
    let name = target.name();
    if name == host() {
        return Ok(target);
    }
    Err(Misuse::Invalid(format!(
        "{name} programs cannot run on this machine\n  = help: build the program instead with `build --target {name}`"
    )))
}

fn unexpected(topic: Topic, arg: lexopt::Arg<'_>) -> Misuse {
    let written = match arg {
        Short(letter) => format!("-{letter}"),
        Long(name) => format!("--{name}"),
        Value(value) => value.to_string_lossy().into_owned(),
    };
    Misuse::Unexpected(topic, written)
}

fn named<'a>(targets: &[&'a dyn Target], name: &OsStr) -> Result<&'a dyn Target> {
    let found = targets.iter().find(|target| name == target.name());
    found.copied().ok_or_else(|| {
        let name = name.to_string_lossy();
        let names = names(targets).join(" or ");
        Misuse::Invalid(format!("unknown target `{name}`, expected {names}"))
    })
}

fn names(targets: &[&dyn Target]) -> Vec<&'static str> {
    targets.iter().map(|target| target.name()).collect()
}

/// The target for this machine, or the only one.
fn native<'a>(targets: &[&'a dyn Target]) -> Result<&'a dyn Target> {
    if let [target] = targets {
        return Ok(*target);
    }
    let host = host();
    let found = targets.iter().find(|target| target.name() == host);
    found.copied().ok_or_else(|| {
        let names = names(targets).join(" or ");
        Misuse::Invalid(format!(
            "this machine is not a target, so `--target` is needed: {names}"
        ))
    })
}

fn host() -> String {
    format!("{}-{}", env::consts::ARCH, env::consts::OS)
}

/// The name of the command, as in the help. A compiler with other targets can
/// have its own.
pub(super) fn program_name(program: &OsStr) -> Cow<'_, str> {
    let name = Path::new(program).file_stem();
    name.map_or(Cow::Borrowed("faun"), OsStr::to_string_lossy)
}

impl Misuse {
    /// The message, for a command called `program`.
    pub(super) fn display(&self, program: &str) -> impl Display {
        fmt::from_fn(move |f| match self {
            Self::NoCommand => f.write_str(&Topic::Commands.help(program, &[])),
            Self::File(file) => {
                let file = file.display();
                writeln!(f, "error: `{file}` is a file, not a command")?;
                writeln!(f, "  = help: did you mean `{program} run {file}`?")
            }
            Self::UnknownCommand(name) => {
                writeln!(f, "error: unknown command `{name}`")?;
                let meant = match name.as_str() {
                    "compile" => Some("build"),
                    "exec" => Some("run"),
                    "version" => Some("--version"),
                    _ => closest(name, COMMANDS),
                };
                match meant {
                    Some(meant) => writeln!(f, "  = help: did you mean `{program} {meant}`?"),
                    None => writeln!(f, "  = help: see every command with `{program} --help`"),
                }
            }
            Self::Unexpected(topic, argument) => {
                let kind = if argument.starts_with('-') {
                    "option"
                } else {
                    "argument"
                };
                let command = topic.command(program);
                writeln!(f, "error: `{command}` takes no {kind} `{argument}`")?;
                writeln!(f, "  = help: see what it takes with `{command} --help`")
            }
            Self::Invalid(message) => writeln!(f, "error: {message}"),
        })
    }
}

impl Topic {
    fn named(name: &OsStr) -> Result<Self> {
        Ok(match name.to_str() {
            Some("run") => Self::Run,
            Some("build") => Self::Build,
            Some("check") => Self::Check,
            Some("library") => Self::Library,
            _ => {
                let path = Path::new(name);
                return Err(
                    if path.extension() == Some("fn".as_ref()) || path.is_file() {
                        Misuse::File(path.into())
                    } else {
                        Misuse::UnknownCommand(name.to_string_lossy().into_owned())
                    },
                );
            }
        })
    }

    fn command(self, program: &str) -> String {
        let name = match self {
            Self::Commands => return program.to_owned(),
            Self::Run => "run",
            Self::Build => "build",
            Self::Check => "check",
            Self::Library => "library",
        };
        format!("{program} {name}")
    }

    /// The help text, for a command called `program`.
    pub(super) fn help(self, program: &str, targets: &[&dyn Target]) -> String {
        let text = match self {
            Self::Commands => help::COMMANDS,
            Self::Run => help::RUN,
            Self::Build => help::BUILD,
            Self::Check => help::CHECK,
            Self::Library => help::LIBRARY,
        };
        text.replace("$faun", program)
            .replace("$targets", &names(targets).join(" or "))
    }
}
