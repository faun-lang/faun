//! The reference: a program lowered for x86-64 and evaluated by the machine
//! tier's interpreter, with Barb's schedule run or skipped. Skipped, it is
//! the nearest thing to what the source means; run, a difference between
//! the two is the schedule's and one from a target is the backend's.

use std::cell::Cell;
use std::io::Write as _;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use faun_machine::ir::evaluate::{self, Error, Host, HostResult, Memory};
use faun_machine::ir::natural::live_objects;
use faun_machine::targets::{self, Accepted, Instructions, SymbolTable, Target};
use faun_x86_64::X86_64_LINUX;
use num_bigint::BigUint;

use crate::oracle::{BUILD_MEMORY, NOT_LOWERED, Observation, finished, limited};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Schedule {
    Skipped,
    Run,
    /// Run, and the program lowered for a 32-bit word, so that its heap,
    /// regions and lists have the layouts a 32-bit target gives them.
    RunAt32,
}

impl Schedule {
    /// How the `interpret` command is told of it.
    pub(crate) const fn spelled(self) -> &'static str {
        match self {
            Self::Skipped => "skipped",
            Self::Run => "run",
            Self::RunAt32 => "run32",
        }
    }

    /// The schedule [`Self::spelled`] as `name`.
    pub(crate) fn named(name: &str) -> Self {
        match name {
            "run" => Self::Run,
            "run32" => Self::RunAt32,
            _ => Self::Skipped,
        }
    }

    pub(crate) fn target(self) -> &'static dyn Target {
        match self {
            Self::RunAt32 => &Word32,
            Self::Skipped | Self::Run => &X86_64_LINUX,
        }
    }
}

/// x86-64's routines on a 32-bit word, which the interpreter can run.
#[derive(Debug)]
struct Word32;

impl Target for Word32 {
    fn name(&self) -> &'static str {
        "x86-64's routines on a 32-bit word"
    }

    fn word(&self) -> u16 {
        32
    }

    fn provides(&self, routine: &str) -> bool {
        X86_64_LINUX.provides(routine)
    }

    fn instructions(&self) -> Instructions {
        Instructions {
            frame_slots: true,
            ..Instructions::default()
        }
    }

    fn emit(&self, _: Accepted<'_>, _: SymbolTable) -> Result<Vec<u8>, String> {
        unreachable!("the interpreter runs a 32-bit program; nothing emits one")
    }
}

/// A program checked and lowered to Barb.
pub(crate) struct Lowered(pub(crate) barb::Program);

/// The interpreter's steps and the bytes a program may print: past either
/// a run is over its limit, not wrong.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Limits {
    pub(crate) fuel: u64,
    pub(crate) output: usize,
}

impl Limits {
    pub(crate) const OUTPUT: usize = 1 << 20;
}

thread_local! {
    /// Whether a panic on this thread is one the reference catches.
    static CAUGHT: Cell<bool> = const { Cell::new(false) };
}

/// Keeps the panics the reference catches off standard error, and loads
/// the standard library's snapshot.
pub(crate) fn prepare() {
    faun_driver::load_standard();
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        if !CAUGHT.get() {
            report(panic);
        }
    }));
}

pub(crate) fn catching<T>(work: impl FnOnce() -> T) -> std::thread::Result<T> {
    CAUGHT.set(true);
    let result = catch_unwind(AssertUnwindSafe(work));
    CAUGHT.set(false);
    result
}

/// # Errors
/// What the frontend said of the source, or how it panicked.
pub(crate) fn lower(source: &Path) -> Result<Lowered, Observation> {
    let platform = faun_driver::platform(&X86_64_LINUX);
    match catching(|| faun_frontend::lower_to_barb(source, &platform)) {
        Ok(Ok(barb)) => Ok(Lowered(barb)),
        Ok(Err(diagnostic)) => Err(Observation::Rejected(diagnostic.message)),
        Err(panic) => Err(Observation::Crashed(panic_message(panic.as_ref()))),
    }
}

/// What one evaluation did, and how many of its heap's blocks still held
/// a claim when it ended, where the heap could be read.
pub(crate) struct Evaluated {
    pub(crate) observation: Observation,
    pub(crate) live: Option<usize>,
}

/// This command run again to do `work` on the program at `source`.
pub(crate) fn evaluator(
    work: &str,
    source: &Path,
    schedule: Schedule,
    size: u64,
    limits: Limits,
) -> Command {
    // The running binary itself, which stays there when a build of the
    // checkout replaces the file it was started from.
    let this = PathBuf::from(format!("/proc/{}/exe", std::process::id()));
    let mut command = limited(&this, BUILD_MEMORY);
    command.arg(work).arg(source).arg(schedule.spelled());
    command.args([size, limits.fuel].map(|number| number.to_string()));
    command
}

/// What the program at `source` prints and exits with, given `size` as its
/// argument: evaluated by this command run again, so that a compiler that
/// never ends, or takes all the memory there is, is stopped and reported.
pub(crate) fn observed(
    source: &Path,
    schedule: Schedule,
    size: u64,
    limits: Limits,
    patience: Duration,
) -> Evaluated {
    let observation = |observation| Evaluated {
        observation,
        live: None,
    };
    let mut command = evaluator("interpret", source, schedule, size, limits);
    let Some(done) = finished(&mut command, patience) else {
        return observation(Observation::TimedOut);
    };
    let (head, output) = match done.stdout.iter().position(|&byte| byte == b'\n') {
        Some(end) => (&done.stdout[..end], done.stdout[end + 1..].to_vec()),
        None => (&done.stdout[..], Vec::new()),
    };
    let head = String::from_utf8_lossy(head);
    let said = match head.split_once(' ').unwrap_or((&head, "")) {
        ("ran", ended) => {
            let (status, live) = ended.split_once(' ').unwrap_or((ended, ""));
            return Evaluated {
                observation: Observation::Ran {
                    status: status.parse().unwrap_or(-1),
                    output,
                },
                live: live.parse().ok(),
            };
        }
        ("rejected", message) => Observation::Rejected(message.to_owned()),
        ("over", _) => Observation::OverLimit,
        ("crashed", message) => Observation::Crashed(message.to_owned()),
        _ => Observation::Crashed(format!("the interpreter stopped: {:?}", done.status)),
    };
    observation(said)
}

/// The `interpret` command: evaluates the program and writes what
/// [`observed`] reads, a line saying how it ended and then what it printed.
pub(crate) fn interpret(source: &Path, schedule: Schedule, size: u64, fuel: u64) {
    prepare();
    let limits = Limits {
        fuel,
        output: Limits::OUTPUT,
    };
    let Evaluated { observation, live } = match lower(source) {
        Ok(lowered) => run(&lowered, schedule, size, limits),
        Err(observation) => Evaluated {
            observation,
            live: None,
        },
    };
    let one_line = |message: &str| message.replace('\n', " | ");
    let live = live.map_or_else(|| "-".to_owned(), |live| live.to_string());
    let mut out = std::io::stdout().lock();
    let _ = match &observation {
        Observation::Ran { status, output } => {
            writeln!(out, "ran {status} {live}").and_then(|()| out.write_all(output))
        }
        Observation::Rejected(message) => writeln!(out, "rejected {}", one_line(message)),
        Observation::Crashed(message) => writeln!(out, "crashed {}", one_line(message)),
        _ => writeln!(out, "over"),
    };
}

/// What the program prints and exits with, given `size` as its argument.
fn run(lowered: &Lowered, schedule: Schedule, size: u64, limits: Limits) -> Evaluated {
    let barb = lowered.0.clone();
    catching(|| evaluated(barb, schedule, size, limits)).unwrap_or_else(|panic| Evaluated {
        observation: Observation::Crashed(panic_message(panic.as_ref())),
        live: None,
    })
}

pub(crate) fn panic_message(panic: &(dyn std::any::Any + Send)) -> String {
    let message = panic
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic.downcast_ref::<&str>().copied())
        .unwrap_or("a panic without a message");
    format!("panicked: {message}")
}

fn evaluated(barb: barb::Program, schedule: Schedule, size: u64, limits: Limits) -> Evaluated {
    let target = schedule.target();
    match prepared(barb, schedule, target) {
        Ok(prepared) => executed(&prepared, target.word(), size, limits),
        Err(error) => Evaluated {
            observation: Observation::Crashed(format!("{NOT_LOWERED}: {error}")),
            live: None,
        },
    }
}

/// What the interpreter makes of `prepared`, which any pass may have left.
pub(crate) fn executed(
    prepared: &faun_machine::ir::Program,
    word_bits: u16,
    size: u64,
    limits: Limits,
) -> Evaluated {
    let observation = |observation| Evaluated {
        observation,
        live: None,
    };
    let mut streams = Streams {
        arguments: [b"program\0".to_vec(), format!("{size}\0").into_bytes()],
        output: Vec::new(),
        limit: limits.output,
    };
    let config = evaluate::Config {
        word_bits,
        fuel: limits.fuel,
        ..evaluate::Config::default()
    };
    match evaluate::evaluate(prepared, prepared.entry(), &[], config, &mut streams) {
        Ok(evaluation) => Evaluated {
            live: live_objects(prepared, &evaluation),
            observation: exited(&evaluation, streams.output),
        },
        Err(Error::FuelExhausted | Error::SizeLimit) => observation(Observation::OverLimit),
        Err(Error::Host(message)) if message == TOO_MUCH => observation(Observation::OverLimit),
        Err(error) => observation(Observation::Crashed(format!(
            "the interpreter stopped: {error:?}"
        ))),
    }
}

/// `barb` lowered for `target`, with Barb's schedule run or skipped.
fn prepared(
    barb: barb::Program,
    schedule: Schedule,
    target: &dyn Target,
) -> Result<Accepted<'_>, String> {
    let routines = target.routines();
    let facts = faun_machine::ir::barb_target(&barb, &routines);
    let optimized = match schedule {
        Schedule::Run | Schedule::RunAt32 => faun_machine::optimize(barb, &routines),
        Schedule::Skipped => barb::test_support::unoptimized(barb, &facts),
    };
    // A fact a call breaks is wrong for some run, which may not be this one.
    if let Some(call) = barb::test_support::unheld_call(&optimized, &facts) {
        panic!("a call breaks Barb's facts: {call}");
    }
    faun_machine::lower_to_machine_ir(&optimized, &routines)
        .and_then(|machine| targets::prepare(target, &machine))
}

fn exited(evaluation: &evaluate::Evaluation, output: Vec<u8>) -> Observation {
    let status = evaluation
        .halted()
        .and_then(|halted| halted.first())
        .and_then(|status| i32::try_from(status).ok());
    status.map_or_else(
        || Observation::Crashed("the program did not exit".to_owned()),
        |status| Observation::Ran { status, output },
    )
}

const TOO_MUCH: &str = "too much output";

/// A host with the program's two arguments and its standard output.
struct Streams {
    /// Each argument, ended by a zero byte.
    arguments: [Vec<u8>; 2],
    output: Vec<u8>,
    limit: usize,
}

impl Host for Streams {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        memory: &mut Memory<'_>,
    ) -> Result<HostResult, Error> {
        let word = |value: &BigUint| u64::try_from(value).map_err(|_| Error::InvalidMemory);
        let result = match name {
            "exit!" => return Ok(HostResult::Halt(args.to_vec())),
            "write!" => {
                let length = usize::try_from(word(&args[2])?).map_err(|_| Error::InvalidMemory)?;
                let bytes = memory.read(word(&args[1])?, length)?;
                if word(&args[0])? == 1 {
                    self.output.extend_from_slice(bytes);
                }
                if self.output.len() > self.limit {
                    return Err(Error::Host(TOO_MUCH.to_owned()));
                }
                word(&args[2])?
            }
            "argument_count!" => 2,
            "argument_byte!" => {
                let at = |value: &BigUint| usize::try_from(value).map_err(|_| Error::InvalidMemory);
                let argument = self.arguments.get(at(&args[0])?);
                let byte = argument.and_then(|argument| argument.get(at(&args[1]).ok()?));
                u64::from(*byte.ok_or(Error::InvalidMemory)?)
            }
            _ => return Err(Error::Host(name.to_owned())),
        };
        Ok(HostResult::Return(vec![BigUint::from(result)]))
    }
}

#[cfg(test)]
mod tests {
    use super::{Evaluated, Limits, Schedule, lower, prepare, run};
    use crate::oracle::Observation;

    fn exits_with(name: &str, text: &str, expected: u8) {
        prepare();
        let source = std::env::temp_dir().join(format!("faun-{name}-{}.fn", std::process::id()));
        std::fs::write(&source, text).unwrap();
        let lowered = lower(&source);
        let _ = std::fs::remove_file(&source);
        let lowered = lowered.unwrap_or_else(|observation| panic!("{observation}"));
        let limits = Limits {
            fuel: 10_000_000,
            output: Limits::OUTPUT,
        };
        for schedule in [Schedule::Skipped, Schedule::Run, Schedule::RunAt32] {
            let Evaluated { observation, .. } = run(&lowered, schedule, 1, limits);
            assert!(
                matches!(observation, Observation::Ran { status, .. } if status == expected.into()),
                "{schedule:?}: {observation}"
            );
        }
    }

    /// Every interpreter reads a value only within its class, and packing
    /// reads the field a known `Error(Bad)` lacks beside an `Ok(True)`.
    #[test]
    fn reads_a_field_a_known_constructor_lacks() {
        exits_with(
            "lacks",
            "package {}

             Fault = [Bad, Worse(Nat)]

             main!(host) -> (
               args = host.args!()
               all = [Ok(True), *List.repeat(Error(Bad), args.size())]
               host.exit!(U8.wrap(all.fold(0, |count, x| count + 1)))
             )",
            3,
        );
    }

    /// The elements share their tag, which is stored as nothing, and the
    /// skipped schedule leaves the tag unknown where they are repeated.
    #[test]
    fn repeats_an_element_that_takes_no_room() {
        exits_with(
            "roomless",
            "package {}

             main!(host) -> (
               first = List.repeat(Ok(Only), host.args!().size()).first().ok_or(Error(Bad))
               host.exit!(first is (
                 Ok(_) then 4
                 Error(_) then 5
               ))
             )",
            4,
        );
    }
}
