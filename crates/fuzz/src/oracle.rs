//! Runs one program every way and says where two ways disagree.
//!
//! Enter at [`Oracle::check`]. The reference is the interpreter with
//! Barb's schedule skipped; every other configuration must print the same
//! bytes and exit with the same status.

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

/// What one run of a program did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Observation {
    Ran {
        status: i32,
        output: Vec<u8>,
    },
    /// The compiler reported an error in the program.
    Rejected(String),
    /// The compiler or the program stopped as neither should.
    Crashed(String),
    TimedOut,
    /// The reference ran past its fuel, its numbers' size or its output.
    OverLimit,
    /// The image is larger than the machine.
    TooLarge,
    /// This many heap blocks still held a claim when the program exited.
    Held(usize),
}

impl Observation {
    /// Whether the program ran to its own end: a status below the first a
    /// program gives itself is the runtime's, such as a full heap's.
    const fn is_normal(&self) -> bool {
        matches!(self, Self::Ran { status, .. } if *status == 0 || *status >= FIRST_STATUS)
    }

    /// What two observations of one failure share: how the run ended, and
    /// its message without the names and numbers in it.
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

/// How two observations of one program differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Difference {
    /// Other output, another status, a crash or a hang.
    Wrong,
    /// One ran out of memory or stack where the reference did not: a
    /// machine's limit, or a leak.
    Exhausted,
    /// The interpreter left another number of heap blocks claimed at exit
    /// with Barb's schedule run than skipped, or the reference left
    /// another than the program holds.
    Live,
    /// The frontend rejected a generated program, or panicked on it.
    Unchecked,
}

#[derive(Clone, Debug)]
pub(crate) struct Disagreement {
    pub(crate) difference: Difference,
    pub(crate) size: u64,
    /// The configuration that says what the program must print.
    pub(crate) reference: Configuration,
    pub(crate) configuration: Configuration,
    pub(crate) expected: Observation,
    pub(crate) observed: Observation,
}

impl Disagreement {
    /// The way this failed, the same for every program that fails so: the
    /// kind of difference, the machine, and what was said.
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
    /// Lowering needed what Barb's schedule recognizes, so the reference
    /// ran it.
    ScheduleNeeded,
    /// The 6502 ran out of heap or stack past size 0, where x86-64 and
    /// wasm32 printed what the reference did: its 64 KiB is the limit.
    SmallMachineFull,
}

/// What a build says of a program the machine has no room for.
const TOO_LARGE: [&str; 2] = ["past the 64 KiB", "bytes left for the heap"];

/// How the reference says that it could not lower a program.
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
    /// How many heap blocks a program holds a claim to when it exits,
    /// where that is known: none, for a generated program, since nothing
    /// is used after its `exit!`.
    pub(crate) held_at_exit: Option<usize>,
    /// The bytes of address space one run of an image may map.
    pub(crate) memory: u64,
}

/// What a build may map: the compiler reserves half a gigabyte of stack.
pub(crate) const BUILD_MEMORY: u64 = 4 << 30;

/// `program` started by a shell that first limits its address space to
/// `memory` bytes, so that one gone wrong fails rather than the machine.
pub(crate) fn limited(program: &Path, memory: u64) -> Command {
    let mut command = Command::new("sh");
    let limit = format!("ulimit -v {}; exec \"$0\" \"$@\"", memory / 1024);
    command.args(["-c", &limit]).arg(program);
    command
}

/// The sizes a program is run at: one any machine holds, and a larger one
/// for the machines with room.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sizes {
    pub(crate) small: u64,
    pub(crate) large: u64,
}

/// A program in its own directory, with what has been built of it so far.
pub(crate) struct Subject {
    directory: PathBuf,
    images: HashMap<Configuration, Result<PathBuf, Observation>>,
    /// The heap blocks claimed at exit, by interpreter and size.
    live: HashMap<(Schedule, u64), usize>,
}

impl Subject {
    /// A directory of the program's own under `work`: the frontend
    /// remembers what it read at a path, so no two programs share one.
    ///
    /// # Panics
    /// Where the directory cannot be written.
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
    /// Runs `source` every way at both sizes.
    pub(crate) fn check(&self, directory: &Path, source: &str, sizes: Sizes) -> Report {
        let mut subject = Subject::new(directory, source);
        let mut report = Report::default();
        for size in [sizes.small, sizes.large] {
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

    /// How the heap blocks claimed at exit differ from what they should be,
    /// where the interpreters printed the same: those the program holds,
    /// and with the schedule run as many as skipped. At 32 bits the count
    /// is compared only with what the program holds, since another word
    /// lays out other blocks.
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

    /// What the program must print at `size` and the configuration that
    /// says so, where there is one: the schedule is run where lowering
    /// needs what it recognizes. Otherwise the report says why not.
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

    /// Every configuration but the reference that runs at `size`: the 6502
    /// only at the small one.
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

    /// Whether the program still differs at `size` as `found` did: the same
    /// kind of difference, and the same message where there is one.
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
        command.args(["build", "--color=never", "--target", machine.name(), "-o"]);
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
            // The runtime reserves far more address space than the module
            // may use, so the limit is on the module's own memory.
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

/// The status of a full stack, as the other machines' runtimes exit.
const STACK_FULL: i32 = 3;

/// What `wasmtime` says of a module whose stack is full.
const WASM_STACK_FULL: &str = "call stack exhausted";

/// Whether a full heap or stack seen in `configuration` at `size` is the
/// 6502's limit: past size 0, after x86-64 and wasm32 agreed with the
/// reference.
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

/// How `observed` differs from what the reference printed, or why it is
/// not compared; `None` where they agree.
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
    /// `None` where a signal ended it.
    pub(crate) status: Option<i32>,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
}

/// Runs `command` to its end, or stops it after `patience` and returns
/// `None`.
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
    // The statuses of a shell that could not run what it was given: every
    // later run would fail alike, so the run stops rather than record them.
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

/// Reads a child's stream to its end on a thread of its own, so that a
/// full pipe never stops the child.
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

    /// An image that allocates without end is stopped at the limit and
    /// seen to fail, and the next run goes on.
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

    /// A full 6502 is its limit only past size 0 and where the other
    /// machines printed what the reference did.
    #[test]
    fn full_6502_skipped_only_where_others_agree() {
        let [x86, wasm, mos] = Machine::ALL.map(Configuration::Built);
        assert!(is_small_machine_full(mos, 3, &[x86, wasm]));
        assert!(!is_small_machine_full(mos, 0, &[x86, wasm]));
        assert!(!is_small_machine_full(mos, 3, &[x86]));
        assert!(!is_small_machine_full(x86, 3, &[x86, wasm]));
    }

    /// Claimed blocks at exit differ where the reference's count is not
    /// what the program holds, or where the scheduled interpreter printed
    /// the same and left another count.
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

    /// A program's own status is a normal end; the runtime's are not.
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

    /// A program the frontend rejects is the generator's mistake.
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
