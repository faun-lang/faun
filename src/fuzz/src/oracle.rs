//! Runs one program in every configuration and reports where the results
//! disagree.
//!
//! Start at [`Oracle::check`]. The reference is the interpreter, running the
//! program without Barb's schedule. Every other configuration must print the
//! same bytes and exit with the same status.

use std::collections::HashMap;
use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use crate::program::FIRST_STATUS;
use crate::reference::{self, Limits, Schedule};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Machine {
    X86,
    Wasm,
    Mos,
}

impl Machine {
    pub(crate) const ALL: [Self; 3] = [Self::X86, Self::Wasm, Self::Mos];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::X86 => "x86_64-linux",
            Self::Wasm => "wasm32-wasi",
            Self::Mos => "mos6502-sim65",
        }
    }
}

/// One way of running a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Configuration {
    Interpreted(Schedule),
    Built(Machine),
}

impl Configuration {
    pub(crate) const REFERENCE: Self = Self::Interpreted(Schedule::Skipped);
}

impl fmt::Display for Configuration {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Interpreted(Schedule::Skipped) => write!(f, "interpreter, schedule skipped"),
            Self::Interpreted(Schedule::Run) => write!(f, "interpreter"),
            Self::Interpreted(Schedule::RunAt32) => write!(f, "interpreter at 32 bits"),
            Self::Built(machine) => write!(f, "{}", machine.name()),
        }
    }
}

/// The outcome of one run of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Observation {
    Ran {
        status: i32,
        output: Vec<u8>,
    },
    /// The compiler reported an error in the program.
    Rejected(String),
    /// The compiler or the program stopped in a way that neither should.
    Crashed(String),
    TimedOut,
    /// The reference used too much fuel, made too large a number, or printed
    /// too much.
    OverLimit,
    /// The image is larger than the machine.
    TooLarge,
    /// The number of heap blocks that still had a claim when the program
    /// exited.
    Held(usize),
}

impl Observation {
    /// Returns whether the program ran to its own end. A status below
    /// [`FIRST_STATUS`], other than 0, comes from the runtime, for example when
    /// the heap is full.
    const fn is_normal(&self) -> bool {
        matches!(self, Self::Ran { status, .. } if *status == 0 || *status >= FIRST_STATUS)
    }

    /// Describes how the run ended. Two observations of the same failure have
    /// the same description, because the names and numbers in the message are
    /// left out.
    fn kind(&self) -> String {
        let (Self::Rejected(message) | Self::Crashed(message)) = self else {
            return match self {
                Self::Ran { status, .. } => format!("status {status}"),
                Self::Held(_) => "heap blocks claimed at exit".to_owned(),
                other => format!("{other}"),
            };
        };
        let mut quoted = false;
        message
            .chars()
            .filter(|&letter| {
                quoted ^= letter == '`';
                !quoted && !letter.is_ascii_digit()
            })
            .take(200)
            .collect()
    }
}

impl fmt::Display for Observation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ran { status, output } => {
                write!(f, "status {status}\n{}", String::from_utf8_lossy(output))
            }
            Self::Rejected(message) => write!(f, "rejected: {message}"),
            Self::Crashed(message) => write!(f, "crashed: {message}"),
            Self::TimedOut => write!(f, "timed out"),
            Self::OverLimit => write!(f, "over the reference's limits"),
            Self::TooLarge => write!(f, "too large for the machine"),
            Self::Held(blocks) => write!(f, "{blocks} heap blocks claimed at exit"),
        }
    }
}

/// The kind of difference between two observations of one program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Difference {
    /// Other output, another status, a crash or a hang.
    Wrong,
    /// The program ran out of memory or stack where the reference did not.
    /// Either the machine is too small or the program leaks.
    Exhausted,
    /// The number of heap blocks claimed at exit is wrong. Either running
    /// Barb's schedule changed it, or it isn't the number that the program
    /// should still hold.
    Live,
    /// The reference failed: the frontend rejected the generated program, or
    /// the reference crashed or timed out.
    Unchecked,
}

#[derive(Clone, Debug)]
pub(crate) struct Disagreement {
    pub(crate) difference: Difference,
    pub(crate) size: u64,
    /// The configuration that gave the expected result.
    pub(crate) reference: Configuration,
    pub(crate) configuration: Configuration,
    pub(crate) expected: Observation,
    pub(crate) observed: Observation,
}

impl Disagreement {
    /// Describes the failure by its kind, the machine and the message. Every
    /// program that fails in the same way has the same description.
    pub(crate) fn way(&self) -> String {
        let place = match self.configuration {
            Configuration::Interpreted(Schedule::RunAt32) => "interpreter at 32 bits",
            Configuration::Interpreted(_) => "interpreter",
            Configuration::Built(machine) => machine.name(),
        };
        format!("{:?} on {place}: {}", self.difference, self.observed.kind())
    }
}

/// Why a configuration was not compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Skip {
    ReferenceOverLimit,
    ImageTooLarge,
    /// The frontend could not infer a type the generator left open.
    NotInferred,
    /// The program could not be lowered without Barb's schedule, so the
    /// reference ran the schedule.
    ScheduleNeeded,
    /// The 6502 ran out of heap or stack, but x86-64 and wasm32 agreed with the
    /// reference. At a size above 0, this is the limit of its 64 KiB.
    SmallMachineFull,
}

/// The parts of a build's error that show that the program is too large for the
/// machine.
const TOO_LARGE: [&str; 2] = ["past the 64 KiB", "bytes left for the heap"];

/// The start of the reference's message when it could not lower a program.
pub(crate) const NOT_LOWERED: &str = "not lowered";

#[derive(Debug, Default)]
pub(crate) struct Report {
    pub(crate) disagreements: Vec<Disagreement>,
    pub(crate) skips: Vec<Skip>,
    pub(crate) compared: usize,
}

pub(crate) struct Oracle {
    /// The compiler that builds the images.
    pub(crate) faun: PathBuf,
    pub(crate) machines: Vec<Machine>,
    pub(crate) limits: Limits,
    /// How long one build or one run of an image may take.
    pub(crate) patience: Duration,
    /// The number of heap blocks that a program should still hold when it
    /// exits, if that is known. It's 0 for a generated program, which uses
    /// nothing after its `exit!`.
    pub(crate) held_at_exit: Option<usize>,
    /// The bytes of address space one run of an image may map.
    pub(crate) memory: u64,
}

/// The address space that a build may use. The compiler reserves half a
/// gigabyte of stack.
pub(crate) const BUILD_MEMORY: u64 = 4 << 30;

/// Runs `program` through a shell that limits its address space to `memory`
/// bytes. A program that takes too much memory then fails before it can exhaust
/// the machine's.
pub(crate) fn limited(program: &Path, memory: u64) -> Command {
    let mut command = Command::new("sh");
    let limit = format!("ulimit -v {}; exec \"$0\" \"$@\"", memory / 1024);
    command.args(["-c", &limit]).arg(program);
    command
}

/// The sizes to run a program at. Every machine has room for the small one, and
/// the 6502 runs only that one.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sizes {
    pub(crate) small: u64,
    pub(crate) large: u64,
}

impl Sizes {
    pub(crate) const fn one(size: u64) -> Self {
        Self {
            small: size,
            large: size,
        }
    }

    fn each(self) -> impl Iterator<Item = u64> {
        let larger = (self.large != self.small).then_some(self.large);
        std::iter::once(self.small).chain(larger)
    }
}

/// A program in its own directory, with the images built from it so far.
pub(crate) struct Subject {
    directory: PathBuf,
    images: HashMap<Configuration, Result<PathBuf, Observation>>,
    /// The heap blocks claimed at exit, by schedule and size.
    live: HashMap<(Schedule, u64), usize>,
}

impl Subject {
    /// Writes the program to a new directory under `work`. Programs can't share
    /// one, because the frontend remembers what it read at a path.
    ///
    /// # Panics
    /// Panics if the directory cannot be written.
    pub(crate) fn new(work: &Path, source: &str) -> Self {
        static CREATED: AtomicU64 = AtomicU64::new(0);
        let directory = &work.join(CREATED.fetch_add(1, Ordering::Relaxed).to_string());
        fs::create_dir_all(directory).expect("the work directory can be created");
        fs::write(directory.join("main.fn"), source).expect("the source can be written");
        Self {
            directory: directory.to_owned(),
            images: HashMap::new(),
            live: HashMap::new(),
        }
    }

    pub(crate) fn directory(&self) -> &Path {
        &self.directory
    }

    pub(crate) fn source(&self) -> PathBuf {
        self.directory.join("main.fn")
    }
}

impl Drop for Subject {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.directory);
    }
}

impl Oracle {
    /// Runs `source` in every configuration, at both sizes.
    pub(crate) fn check(&self, directory: &Path, source: &str, sizes: Sizes) -> Report {
        let mut subject = Subject::new(directory, source);
        let mut report = Report::default();
        for size in sizes.each() {
            let Some((reference, expected)) = self.expected(&mut subject, size, &mut report) else {
                continue;
            };
            let mut agreed = Vec::new();
            for configuration in self.configurations(reference, size, sizes) {
                let observed = self.observe(&mut subject, configuration, size);
                report.compared += 1;
                match difference(&expected, &observed) {
                    Some(Err(skip)) => report.skips.push(skip),
                    Some(Ok(Difference::Exhausted))
                        if is_small_machine_full(configuration, size, &agreed) =>
                    {
                        report.skips.push(Skip::SmallMachineFull);
                    }
                    Some(Ok(difference)) => report.disagreements.push(Disagreement {
                        difference,
                        size,
                        reference,
                        configuration,
                        expected: expected.clone(),
                        observed,
                    }),
                    None => agreed.push(configuration),
                }
            }
            report
                .disagreements
                .extend(self.live_difference(&subject, reference, size, &agreed));
        }
        report
    }

    /// What each pass that changes what the program at `source` does left it
    /// doing, evaluated by this command run again.
    pub(crate) fn blamed(&self, source: &Path, schedule: Schedule, size: u64) -> String {
        let mut command = reference::evaluator("blame", source, schedule, size, self.limits);
        finished(&mut command, 5 * self.patience).map_or_else(
            || "timed out".to_owned(),
            |done| String::from_utf8_lossy(&done.stdout).into_owned(),
        )
    }

    /// Compares the numbers of heap blocks claimed at exit, for interpreters
    /// that printed the same. The reference must have `held_at_exit` blocks,
    /// and running the schedule must not change the number. At 32 bits, where
    /// the blocks differ, it's compared only with `held_at_exit`.
    fn live_difference(
        &self,
        subject: &Subject,
        reference: Configuration,
        size: u64,
        agreed: &[Configuration],
    ) -> Option<Disagreement> {
        let Configuration::Interpreted(schedule) = reference else {
            return None;
        };
        let live = *subject.live.get(&(schedule, size))?;
        let disagreement = |configuration, expected, observed| Disagreement {
            difference: Difference::Live,
            size,
            reference,
            configuration,
            expected: Observation::Held(expected),
            observed: Observation::Held(observed),
        };
        if let Some(held) = self.held_at_exit
            && live != held
        {
            return Some(disagreement(reference, held, live));
        }
        [Schedule::Run, Schedule::RunAt32]
            .into_iter()
            .filter(|&other| agreed.contains(&Configuration::Interpreted(other)))
            .find_map(|other| {
                let count = *subject.live.get(&(other, size))?;
                let expected = match other {
                    Schedule::RunAt32 => self.held_at_exit?,
                    _ => live,
                };
                (count != expected)
                    .then(|| disagreement(Configuration::Interpreted(other), expected, count))
            })
    }

    /// Returns the expected result at `size` and the configuration that gave
    /// it. If the program can't be lowered without Barb's schedule, the
    /// schedule is run. If there is no result to compare with, `report` gets
    /// the reason.
    fn expected(
        &self,
        subject: &mut Subject,
        size: u64,
        report: &mut Report,
    ) -> Option<(Configuration, Observation)> {
        let mut reference = Configuration::REFERENCE;
        let mut expected = self.observe(subject, reference, size);
        if matches!(&expected, Observation::Crashed(message) if message.starts_with(NOT_LOWERED)) {
            report.skips.push(Skip::ScheduleNeeded);
            reference = Configuration::Interpreted(Schedule::Run);
            expected = self.observe(subject, reference, size);
        }
        match &expected {
            _ if expected.is_normal() => return Some((reference, expected)),
            Observation::Rejected(message) if message.contains("cannot infer") => {
                report.skips.push(Skip::NotInferred);
            }
            Observation::Rejected(_) | Observation::Crashed(_) | Observation::TimedOut => {
                report.disagreements.push(Disagreement {
                    difference: Difference::Unchecked,
                    size,
                    reference,
                    configuration: reference,
                    expected: Observation::Ran {
                        status: 0,
                        output: Vec::new(),
                    },
                    observed: expected,
                });
            }
            _ => report.skips.push(Skip::ReferenceOverLimit),
        }
        None
    }

    /// Returns the configurations to compare with the reference at `size`. The
    /// 6502 runs only the small size.
    fn configurations(
        &self,
        reference: Configuration,
        size: u64,
        sizes: Sizes,
    ) -> Vec<Configuration> {
        let built = self
            .machines
            .iter()
            .filter(|&&machine| machine != Machine::Mos || size == sizes.small)
            .map(|&machine| Configuration::Built(machine));
        [Schedule::Run, Schedule::RunAt32]
            .map(Configuration::Interpreted)
            .into_iter()
            .chain(built)
            .filter(|&configuration| configuration != reference)
            .collect()
    }

    /// Returns whether the program still fails at `size` as `found` did, with
    /// the same kind of difference and the same message.
    pub(crate) fn differs(&self, subject: &mut Subject, found: &Disagreement, size: u64) -> bool {
        let expected = self.observe(subject, found.reference, size);
        if found.difference == Difference::Live {
            let agreed = if found.configuration == found.reference {
                Vec::new()
            } else {
                let observed = self.observe(subject, found.configuration, size);
                if observed == expected {
                    vec![found.configuration]
                } else {
                    Vec::new()
                }
            };
            let again = self.live_difference(subject, found.reference, size, &agreed);
            return expected.is_normal()
                && again.is_some_and(|again| again.configuration == found.configuration);
        }
        if found.difference == Difference::Unchecked {
            return expected.kind() == found.observed.kind();
        }
        if !expected.is_normal() {
            return false;
        }
        let observed = self.observe(subject, found.configuration, size);
        difference(&expected, &observed) == Some(Ok(found.difference))
            && observed.kind() == found.observed.kind()
    }

    pub(crate) fn observe(
        &self,
        subject: &mut Subject,
        configuration: Configuration,
        size: u64,
    ) -> Observation {
        match configuration {
            Configuration::Interpreted(schedule) => {
                let evaluated = reference::observed(
                    &subject.source(),
                    schedule,
                    size,
                    self.limits,
                    self.patience,
                );
                if let Some(live) = evaluated.live {
                    subject.live.insert((schedule, size), live);
                }
                evaluated.observation
            }
            Configuration::Built(machine) => {
                let image = subject
                    .images
                    .entry(configuration)
                    .or_insert_with(|| self.build(&subject.directory, machine));
                match image {
                    Ok(image) => self.run(machine, image, size),
                    Err(observation) => observation.clone(),
                }
            }
        }
    }

    fn build(&self, directory: &Path, machine: Machine) -> Result<PathBuf, Observation> {
        let mut command = limited(&self.faun, BUILD_MEMORY);
        command.args(["build", "--target", machine.name(), "-o"]);
        command.arg(directory.join(machine.name()));
        command.arg(directory.join("main.fn"));
        let Some(done) = finished(&mut command, self.patience) else {
            return Err(Observation::TimedOut);
        };
        let errors = String::from_utf8_lossy(&done.stderr);
        let written = String::from_utf8_lossy(&done.stdout);
        match (done.status, written.trim().strip_prefix("wrote ")) {
            (Some(0), Some(image)) => Ok(PathBuf::from(image)),
            (Some(1), _) if TOO_LARGE.iter().any(|said| errors.contains(said)) => {
                Err(Observation::TooLarge)
            }
            (Some(1), _) if !errors.contains("compiler bug") => {
                Err(Observation::Rejected(first_error(&errors)))
            }
            _ => Err(Observation::Crashed(format!(
                "the build stopped: {}",
                first_error(&errors)
            ))),
        }
    }

    fn run(&self, machine: Machine, image: &Path, size: u64) -> Observation {
        let size = size.to_string();
        let mut command = match machine {
            Machine::X86 => limited(image, self.memory),
            // `wasmtime` reserves far more address space than the module may
            // use, so the limit is on the module's own memory.
            Machine::Wasm => {
                let mut command = Command::new("wasmtime");
                let limit = format!("max-memory-size={}", self.memory);
                command.args(["run", "-W", &limit]).arg(image);
                command
            }
            Machine::Mos => {
                let mut command = limited(Path::new("sim65"), self.memory);
                command.args(["-x", "4000000000"]).arg(image);
                command
            }
        };
        command.arg(size);
        let Some(done) = finished(&mut command, self.patience) else {
            return Observation::TimedOut;
        };
        let errors = String::from_utf8_lossy(&done.stderr);
        if machine == Machine::Wasm && errors.contains(WASM_STACK_FULL) {
            return Observation::Ran {
                status: STACK_FULL,
                output: done.stdout,
            };
        }
        if let Some(status) = done.status {
            return Observation::Ran {
                status,
                output: done.stdout,
            };
        }
        Observation::Crashed(format!("a signal stopped it: {}", first_error(&errors)))
    }
}

/// The status that the other machines' runtimes exit with when the stack is
/// full.
const STACK_FULL: i32 = 3;

/// Part of `wasmtime`'s message for a module whose stack is full.
const WASM_STACK_FULL: &str = "call stack exhausted";

/// Returns whether a full heap or stack is only the 6502's limit. This needs a
/// size above 0, and x86-64 and wasm32 must have agreed with the reference.
fn is_small_machine_full(
    configuration: Configuration,
    size: u64,
    agreed: &[Configuration],
) -> bool {
    let others = [Machine::X86, Machine::Wasm].map(Configuration::Built);
    configuration == Configuration::Built(Machine::Mos)
        && size > 0
        && others.iter().all(|other| agreed.contains(other))
}

/// Returns how `observed` differs from what the reference printed, or why the
/// two aren't compared. Returns `None` if they agree.
fn difference(expected: &Observation, observed: &Observation) -> Option<Result<Difference, Skip>> {
    match observed {
        _ if observed == expected => None,
        Observation::TooLarge => Some(Err(Skip::ImageTooLarge)),
        Observation::OverLimit => Some(Err(Skip::ReferenceOverLimit)),
        // The statuses of a full heap and a full stack.
        Observation::Ran { status: 2 | 3, .. } => Some(Ok(Difference::Exhausted)),
        _ => Some(Ok(Difference::Wrong)),
    }
}

fn first_error(errors: &str) -> String {
    let lines: Vec<&str> = errors
        .lines()
        .filter(|line| !line.trim().is_empty())
        .collect();
    let chosen = lines
        .iter()
        .find(|line| line.contains("panicked") || line.starts_with("error"))
        .or_else(|| lines.first());
    let at = lines
        .iter()
        .position(|line| Some(line) == chosen)
        .unwrap_or(0);
    lines[at..lines.len().min(at + 3)].join(" | ")
}

pub(crate) struct Done {
    /// `None` if a signal ended it.
    pub(crate) status: Option<i32>,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
}

/// Runs `command` to its end. If that takes longer than `patience`, stops it
/// and returns `None`.
pub(crate) fn finished(command: &mut Command, patience: Duration) -> Option<Done> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{command:?} does not start: {error}"));
    let stdout = collected(child.stdout.take());
    let stderr = collected(child.stderr.take());
    let started = Instant::now();
    let status = loop {
        match child.try_wait().expect("a child can be waited for") {
            Some(status) => break Some(status),
            None if started.elapsed() > patience => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            None => std::thread::sleep(Duration::from_millis(2)),
        }
    };
    let (stdout, stderr) = (stdout.join().ok()?, stderr.join().ok()?);
    // A shell exits with these statuses if it could not run the program. Every
    // later run would fail the same way, so the fuzzer stops here.
    if let Some(code @ (126 | 127)) = status.and_then(|status| status.code()) {
        panic!(
            "{command:?} could not be run (status {code}): {}",
            String::from_utf8_lossy(&stderr).trim()
        );
    }
    status.map(|status| Done {
        status: status.code(),
        stdout,
        stderr,
    })
}

/// Reads a child's stream to its end on another thread. Otherwise the child
/// would block as soon as the pipe was full.
fn collected(stream: Option<impl Read + Send + 'static>) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        if let Some(mut stream) = stream {
            let _ = stream.read_to_end(&mut bytes);
        }
        bytes
    })
}

#[cfg(test)]
mod tests {
    use super::{Configuration, Machine, Observation, Oracle, Subject, is_small_machine_full};
    use crate::generate::generate;
    use crate::reference;
    use crate::reference::Schedule;
    use std::time::Duration;

    #[test]
    fn stops_image_at_memory_limit() {
        let work = std::env::temp_dir().join(format!("faun-fuzz-limit-{}", std::process::id()));
        std::fs::create_dir_all(&work).unwrap();
        let image = work.join("grows");
        std::fs::write(&image, "#!/bin/sh\nall=x\nwhile :; do all=$all$all; done\n").unwrap();
        let mut allowed = std::fs::metadata(&image).unwrap().permissions();
        std::os::unix::fs::PermissionsExt::set_mode(&mut allowed, 0o755);
        std::fs::set_permissions(&image, allowed).unwrap();
        let oracle = Oracle {
            faun: "faun".into(),
            machines: vec![Machine::X86],
            limits: reference::Limits { fuel: 1, output: 1 },
            patience: Duration::from_secs(30),
            held_at_exit: None,
            memory: 64 << 20,
        };
        let observed = oracle.run(Machine::X86, &image, 0);
        let _ = std::fs::remove_dir_all(&work);
        assert!(
            !matches!(
                observed,
                Observation::Ran { status: 0, .. } | Observation::TimedOut
            ),
            "{observed}"
        );
    }

    #[test]
    fn full_6502_skipped_only_where_others_agree() {
        let [x86, wasm, mos] = Machine::ALL.map(Configuration::Built);
        assert!(is_small_machine_full(mos, 3, &[x86, wasm]));
        assert!(!is_small_machine_full(mos, 0, &[x86, wasm]));
        assert!(!is_small_machine_full(mos, 3, &[x86]));
        assert!(!is_small_machine_full(x86, 3, &[x86, wasm]));
    }

    #[test]
    fn finds_blocks_claimed_at_exit() {
        let work = std::env::temp_dir().join(format!("faun-fuzz-live-{}", std::process::id()));
        let mut subject = Subject::new(&work, "");
        let oracle = Oracle {
            faun: "faun".into(),
            machines: Vec::new(),
            limits: reference::Limits { fuel: 1, output: 1 },
            patience: Duration::from_secs(1),
            memory: 1 << 20,
            held_at_exit: Some(0),
        };
        let scheduled = Configuration::Interpreted(Schedule::Run);
        let narrow = Configuration::Interpreted(Schedule::RunAt32);
        let mut found = |skipped, run, at32, agreed: &[Configuration]| {
            subject.live.insert((Schedule::Skipped, 1), skipped);
            subject.live.insert((Schedule::Run, 1), run);
            subject.live.insert((Schedule::RunAt32, 1), at32);
            oracle
                .live_difference(&subject, Configuration::REFERENCE, 1, agreed)
                .map(|found| found.configuration)
        };
        assert_eq!(found(0, 0, 0, &[scheduled, narrow]), None);
        assert_eq!(found(0, 2, 0, &[scheduled]), Some(scheduled));
        assert_eq!(found(0, 2, 0, &[]), None);
        assert_eq!(found(1, 1, 1, &[scheduled]), Some(Configuration::REFERENCE));
        assert_eq!(found(0, 0, 3, &[narrow]), Some(narrow));
        drop(subject);
        let _ = std::fs::remove_dir_all(&work);
    }

    #[test]
    fn only_program_statuses_are_normal() {
        let ran = |status| Observation::Ran {
            status,
            output: Vec::new(),
        };
        for (status, normal) in [
            (0, true),
            (16, true),
            (255, true),
            (1, false),
            (2, false),
            (3, false),
        ] {
            assert_eq!(ran(status).is_normal(), normal, "status {status}");
        }
        assert!(!Observation::TimedOut.is_normal());
    }

    #[test]
    fn frontend_accepts_generated_programs() {
        reference::prepare();
        let work = std::env::temp_dir().join(format!("faun-fuzz-test-{}", std::process::id()));
        let rejected: Vec<(u64, Observation)> = (0..60)
            .filter_map(|seed| {
                let subject = Subject::new(&work, &generate(seed).render());
                Some((seed, reference::lower(&subject.source()).err()?))
            })
            .collect();
        let _ = std::fs::remove_dir(&work);
        assert_eq!(rejected, []);
    }
}
