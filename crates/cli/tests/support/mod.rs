//! Faun packages lowered for x86-64 and run on the reference interpreter,
//! which checks the tiers above a target whatever any one backend supports.

// Each test crate that includes this module uses only part of it.
#![allow(
    dead_code,
    reason = "each test binary uses a different part of this support module"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use faun_machine::ir::evaluate::{self, Error, Host, HostResult, Memory};
use faun_machine::targets::Target;
use faun_x86_64::X86_64_LINUX;
use num_bigint::BigUint;

pub(crate) mod emitted;
pub(crate) mod step_cost;

/// The packages the tests' programs depend on, all of them by path.
struct LocalFiles;

impl faun_frontend::packages::Fetch for LocalFiles {
    fn fetch(
        &mut self,
        url: &faun_frontend::packages::PackageUrl,
    ) -> Result<PathBuf, faun_frontend::diagnostic::Diagnostic> {
        Err(faun_frontend::diagnostic::Diagnostic::new(format!(
            "the tests build nothing that depends on a package by URL, as `{}` does",
            url.written
        )))
    }
}

/// The packages `entry` depends on, as `faun build` resolves them.
pub(crate) fn packages(entry: &std::path::Path) -> faun_frontend::packages::Packages {
    // The built-in standard library is not on disk, and depends on nothing.
    if entry == faun_frontend::standard_path() {
        return faun_frontend::packages::Packages::default();
    }
    faun_frontend::packages::resolve(entry, &mut LocalFiles)
        .unwrap_or_else(|error| panic!("{}: {}", entry.display(), error.message))
}

/// The program at `entry`, lowered for `target` as `faun build` lowers it.
pub(crate) fn lower_to_barb(
    entry: &std::path::Path,
    target: &dyn Target,
) -> Result<barb::Program, faun_frontend::diagnostic::Diagnostic> {
    faun_frontend::lower_to_barb_using(entry, &faun_driver::platform(target), packages(entry))
        .map(|lowered| lowered.output)
}

pub(crate) fn storage_report(entry: &std::path::Path) -> faun_machine::ir::Report {
    faun_driver::load_standard();
    let barb = lower_to_barb(entry, &X86_64_LINUX).unwrap();
    let mut report = faun_machine::ir::Report::default();
    faun_driver::report(barb, &X86_64_LINUX, &mut report).unwrap();
    report
}

const SEALED: &str = "export {Failure, accept, Sized}

Failure : [NotFound, SomethingElse]

Sized(a) = where
  a.size : a -> Nat

accept : Failure -> Nat
accept(NotFound) -> 1
accept(SomethingElse) -> 2
";

/// `source` is written indented as a Rust string continues.
pub(crate) struct Package(PathBuf);

impl Package {
    pub(crate) fn empty(name: &str) -> Self {
        // Numbered because `cargo test` runs tests in parallel in one process.
        // Two may write a package of one name, and the first done would
        // remove the other's.
        static CREATED: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "faun-{}-{}-{}",
            name.replace(|c: char| !c.is_ascii_alphanumeric(), "-"),
            std::process::id(),
            CREATED.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&directory).unwrap();
        Self(directory)
    }

    pub(crate) fn root(&self) -> &std::path::Path {
        &self.0
    }

    pub(crate) fn write(&self, path: &str, text: &str) -> PathBuf {
        let path = self.root().join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, text).unwrap();
        path
    }

    pub(crate) fn verbatim(name: &str, source: &str) -> Self {
        let package = Self::empty(name);
        fs::write(package.entry(), source).unwrap();
        package
    }

    pub(crate) fn new(name: &str, source: &str) -> Self {
        // The first line starts after the quote, so only the rest are
        // indented.
        let indent = source
            .lines()
            .skip(1)
            .filter(|line| !line.trim().is_empty())
            .map(|line| line.len() - line.trim_start().len())
            .min()
            .unwrap_or(0);
        let body = source
            .lines()
            .enumerate()
            .map(|(at, line)| {
                if at == 0 {
                    line
                } else {
                    line.get(indent..).unwrap_or("")
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        // An unused import is a warning. The line stays, as tests count them.
        let import = if body.contains("Host") {
            "import std.host {Host}"
        } else {
            ""
        };
        let package = Self::verbatim(name, &format!("{import}\n\n{body}\n"));
        if body.contains("import sealed") {
            package.write("sealed.fn", SEALED);
        }
        package
    }

    pub(crate) fn entry(&self) -> PathBuf {
        self.0.join("main.fn")
    }

    pub(crate) fn compile(&self) -> Executable {
        Executable::load(&self.entry())
    }

    pub(crate) fn run(&self) -> u32 {
        run_file(&self.entry(), &[]).status
    }
}

pub(crate) fn library(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/libraries")
        .join(name)
}

/// A program of the Computer Language Benchmarks Game, copied from
/// faun-lang/benchmarks into `eval/workloads` under the license
/// beside it, for the tests that need a real program's floats or strings.
pub(crate) fn game_program(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../eval/workloads")
        .join(format!("{name}.fn"))
}

pub(crate) struct BuiltExamples(pub(crate) PathBuf);

impl BuiltExamples {
    pub(crate) fn new(name: &str, names: &[&str]) -> Self {
        // Numbered because `cargo test` runs a file's tests in parallel in
        // one process, and each builds into, and then removes, its own.
        static CREATED: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "faun-{name}-{}-{}",
            std::process::id(),
            CREATED.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&directory).unwrap();
        for example in names {
            let status = Command::new(env!("CARGO_BIN_EXE_faun"))
                .arg("build")
                .arg(format!("--output={}", directory.join(example).display()))
                .arg(library(name).join(format!("examples/{example}.fn")))
                .status()
                .unwrap();
            assert!(status.success(), "the {example} example builds");
        }
        Self(directory)
    }

    pub(crate) fn command(&self, name: &str) -> Command {
        Command::new(self.0.join(name))
    }
}

impl Drop for BuiltExamples {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn pipe(command: &mut Command, input: &[u8]) -> Output {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    let writer = std::thread::spawn(move || {
        // A program that errors early may close its input first.
        let _ = stdin.write_all(&input);
    });
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap();
    output
}

/// Every target `faun run` builds for.
pub(crate) const MACHINES: [&str; 3] = ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"];

/// `faun run`'s arguments for x86-64 Linux at its baseline level, below the
/// default, where counts of ones and fused products are software.
pub(crate) const BASELINE: [&str; 5] = ["run", "--target", "x86_64-linux", "--level", "x86-64-v1"];

/// `faun run`'s arguments for each of [`MACHINES`], then for [`BASELINE`].
pub(crate) fn runs_with_baseline<'a>(machines: &[&'a str]) -> Vec<Vec<&'a str>> {
    let mut runs: Vec<_> = machines
        .iter()
        .map(|&target| vec!["run", "--target", target])
        .collect();
    runs.push(BASELINE.to_vec());
    runs
}

pub(crate) struct Ran {
    /// `None` where a signal ended the run.
    pub(crate) status: Option<i32>,
    pub(crate) stdout: String,
    pub(crate) stderr: String,
}

pub(crate) fn faun(command: &[&str], entry: &std::path::Path, args: &[&str], input: &[u8]) -> Ran {
    let output = pipe(
        Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(command)
            .arg(entry)
            .args(if args.is_empty() { &[][..] } else { &["--"] })
            .args(args)
            .stderr(Stdio::piped()),
        input,
    );
    Ran {
        status: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

pub(crate) fn exit_code(output: &Output) -> i32 {
    output
        .status
        .code()
        .unwrap_or_else(|| panic!("ended by a signal: {:?}", output.status))
}

pub(crate) fn file_name(path: &std::path::Path) -> &str {
    path.file_name().unwrap().to_str().unwrap()
}

/// CRC-32 as zlib computes it, a bit at a time: slow, but plainly correct.
pub(crate) fn crc32(bytes: &[u8]) -> u32 {
    let mut register = u32::MAX;
    for &byte in bytes {
        register ^= u32::from(byte);
        for _ in 0..8 {
            let low = register & 1;
            register = (register >> 1) ^ (0xedb8_8320 * low);
        }
    }
    !register
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Exited {
    pub(crate) status: u32,
    pub(crate) written: String,
}

/// Each of `eval/probes` prints on `target` what the reference interpreter
/// prints. Without an argument a probe takes a small size.
pub(crate) fn assert_probes_match_the_interpreter(target: &str) {
    let probes = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../eval/probes");
    let mut count = 0;
    for entry in fs::read_dir(probes).unwrap() {
        let probe = entry.unwrap().path();
        let ran = faun(&["run", "--target", target], &probe, &[], b"");
        assert_eq!(ran.status, Some(0), "{}: {}", probe.display(), ran.stderr);
        let expected = run_file(&probe, b"");
        assert_eq!(ran.stdout, expected.written, "{}", probe.display());
        count += 1;
    }
    assert!(count >= 40, "{count} probes");
}

/// The program at `entry` is run with its name alone.
pub(crate) fn run_file(entry: &std::path::Path, input: &[u8]) -> Exited {
    Executable::load(entry).run(input)
}

/// The fuel is a count of the work the program did, the same from run to
/// run.
pub(crate) struct Counted {
    pub(crate) status: u32,
    pub(crate) written: String,
    pub(crate) fuel: u64,
}

pub(crate) fn run_counting_fuel(entry: &std::path::Path, input: &[u8]) -> Counted {
    Executable::load(entry).count_fuel(input)
}

/// Checks a behaviour the compiler does not have yet, named by a test whose
/// name begins `gap_`. It fails once `closed` is true: whoever closes the
/// gap then asserts the behaviour and drops the prefix.
pub(crate) fn assert_gap(closed: bool, emitted: &dyn std::fmt::Debug) {
    assert!(!closed, "this gap is closed: assert it\n{emitted:?}");
}

/// How often the program called each function, a runtime routine such as
/// `nat.allocate` among them.
#[derive(Debug)]
pub(crate) struct Called {
    pub(crate) status: u32,
    pub(crate) written: String,
    pub(crate) stored_bytes: u64,
    /// Block copies run.
    pub(crate) copies: u64,
    calls: BTreeMap<String, u64>,
}

impl Called {
    /// Calls of every function named `name` or `name.` and more, as each
    /// element layout's copy of a routine is.
    pub(crate) fn calls_to(&self, name: &str) -> u64 {
        self.calls
            .iter()
            .filter(|(called, _)| {
                called
                    .strip_prefix(name)
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
            })
            .map(|(_, count)| count)
            .sum()
    }
}

pub(crate) fn run_counting_calls(entry: &std::path::Path, input: &[u8]) -> Called {
    Executable::load(entry).count_calls(input)
}

pub(crate) type Directory = BTreeMap<String, Vec<u8>>;

pub(crate) struct ExitedAmongFiles {
    pub(crate) status: u32,
    pub(crate) written: String,
    pub(crate) files: Directory,
}

pub(crate) fn run_with_files(entry: &std::path::Path, files: Directory) -> ExitedAmongFiles {
    let program = Executable::load(entry);
    let mut streams = Streams {
        files,
        ..Streams::default()
    };
    let status = program.run_on(&mut streams);
    ExitedAmongFiles {
        status,
        written: String::from_utf8(streams.output).expect("text written"),
        files: streams.files,
    }
}

pub(crate) struct FileUsage {
    pub(crate) left_open: usize,
    /// How many times it read, wrote or closed a file it had closed.
    pub(crate) misused: usize,
}

pub(crate) struct Tracked {
    pub(crate) status: u32,
    pub(crate) usage: FileUsage,
}

pub(crate) fn run_tracking_files(barb: barb::Program) -> Tracked {
    let mut streams = Streams::default();
    let status = Executable::prepare(barb).run_on(&mut streams);
    let usage = FileUsage {
        left_open: streams.open.iter().flatten().count(),
        misused: streams.misused,
    };
    Tracked { status, usage }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Checked<T> {
    pub(crate) failed: Vec<T>,
    pub(crate) count: usize,
}

impl Checked<String> {
    pub(crate) const fn all_passed(count: usize) -> Self {
        Self {
            failed: Vec::new(),
            count,
        }
    }
}

struct FailedExpectation {
    /// Formatted as `path:line`.
    at: String,
    said: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Floats {
    Native,
    /// By the operation's body: the standard library's own arithmetic.
    ByDefinitions,
}

/// A file's expectations share these steps of the reference interpreter.
const EXPECTATION_FUEL: u64 = 100_000_000;

/// What each comparison saw goes to standard error, which a failing test
/// shows.
pub(crate) fn test_file(entry: &std::path::Path) -> Checked<String> {
    run_expectations(entry, Floats::Native, EXPECTATION_FUEL)
}

pub(crate) fn test_file_by_definitions(entry: &std::path::Path) -> Checked<String> {
    // Software arithmetic takes the interpreter many steps an operation.
    run_expectations(entry, Floats::ByDefinitions, 20_000_000_000)
}

fn run_expectations(entry: &std::path::Path, floats: Floats, fuel: u64) -> Checked<String> {
    run_expectations_reporting(entry, floats, fuel, faun_frontend::Reporting::Each)
}

/// The entry prints only the expectations that do not hold, all at once, as
/// the backends' tests do for the standard library's.
pub(crate) fn test_file_reporting_failures(entry: &std::path::Path) -> Checked<String> {
    run_expectations_reporting(
        entry,
        Floats::Native,
        EXPECTATION_FUEL,
        faun_frontend::Reporting::Failures,
    )
}

fn run_expectations_reporting(
    entry: &std::path::Path,
    floats: Floats,
    fuel: u64,
    reporting: faun_frontend::Reporting,
) -> Checked<String> {
    let Checked { failed, count } = evaluate_expectations(entry, floats, fuel, reporting)
        .unwrap_or_else(|error| panic!("{error}"));
    for unheld in &failed {
        eprintln!("{}", unheld.said);
    }
    Checked {
        failed: failed.into_iter().map(|unheld| unheld.at).collect(),
        count,
    }
}

/// All the expectations share `fuel` steps of the reference interpreter.
pub(crate) fn test_file_within(
    entry: &std::path::Path,
    fuel: u64,
) -> Result<Checked<String>, String> {
    let Checked { failed, count } =
        evaluate_expectations(entry, Floats::Native, fuel, faun_frontend::Reporting::Each)?;
    Ok(Checked {
        failed: failed.into_iter().map(|unheld| unheld.said).collect(),
        count,
    })
}

fn format_location(location: &faun_frontend::diagnostic::Location) -> String {
    format!(
        "{}:{}",
        location.path.file_name().unwrap().to_string_lossy(),
        location.line
    )
}

fn evaluate_expectations(
    entry: &std::path::Path,
    floats: Floats,
    fuel: u64,
    reporting: faun_frontend::Reporting,
) -> Result<Checked<FailedExpectation>, String> {
    let faun_frontend::WithWarnings {
        output: mut tests,
        warnings,
    } = faun_frontend::lower_tests_to_barb_using(
        entry,
        &faun_driver::platform(&X86_64_LINUX),
        packages(entry),
        None,
        reporting,
    )
    .unwrap_or_else(|error| panic!("{}", error.message));
    assert_eq!(warnings, [], "{}", entry.display());
    if floats == Floats::ByDefinitions {
        barb::test_support::walk_floats(&mut tests.barb);
    }
    let count = tests.expectations.len();
    let program = Executable::prepare(std::mem::take(&mut tests.barb));
    let mut streams = Streams::default();
    let outcome = program.evaluate(&mut streams, fuel);
    let result = tests.parse_output(&streams.output)?;
    match outcome {
        Ok(spent) => assert_eq!(spent.status, 0),
        Err(Error::FuelExhausted) => {
            return Err(describe_fuel_exhaustion(
                &tests.expectations,
                &streams.fuel_per_record(fuel),
                fuel,
            ));
        }
        Err(error) => panic!("{error:?}"),
    }
    let failed = if result.failed.is_empty() {
        Vec::new()
    } else {
        describe_failures(tests, result.failed)
    };
    Ok(Checked { failed, count })
}

/// Evaluates the `failed` expectations again and draws what they saw.
fn describe_failures(tests: faun_frontend::Tests, failed: Vec<usize>) -> Vec<FailedExpectation> {
    explain(tests, failed)
        .into_iter()
        .map(|failure| {
            let at = format_location(&failure.expectation.location);
            let directory = failure
                .expectation
                .location
                .path
                .parent()
                .map(PathBuf::from);
            let said = failure
                .relative_to(&directory.unwrap_or_default())
                .to_string();
            FailedExpectation { at, said }
        })
        .collect()
}

/// What each of the expectations at `indexes` saw, whether or not it is false.
pub(crate) fn explain(
    tests: faun_frontend::Tests,
    indexes: Vec<usize>,
) -> Vec<faun_frontend::Failure> {
    let count = indexes.len();
    let mut explained = tests
        .explain(indexes, &faun_driver::platform(&X86_64_LINUX))
        .unwrap_or_else(|error| panic!("{error}"));
    let program = Executable::prepare(std::mem::take(&mut explained.barb));
    let mut streams = Streams::default();
    let spent = program
        .evaluate(&mut streams, 10 * EXPECTATION_FUEL)
        .unwrap_or_else(|error| panic!("{error:?}"));
    assert_eq!(spent.status, 0);
    let records = streams.output.split(|&byte| byte == 0x1e);
    assert_eq!(
        records.count(),
        count + 1,
        "each expectation ends one record"
    );
    explained.read(&streams.output)
}

/// `spent` contains what each expectation before the exhausted one took, in
/// order.
fn describe_fuel_exhaustion(
    expectations: &[faun_frontend::Expectation],
    spent: &[u64],
    fuel: u64,
) -> String {
    let Some(exhausted) = expectations.get(spent.len()) else {
        return format!("the expectations ran out of their {fuel} steps after the last one");
    };
    let mut said = format!(
        "{}: this expectation ran out of fuel, the {fuel} steps of the reference \
         interpreter a file's expectations share",
        format_location(&exhausted.location)
    );
    let most = spent.iter().enumerate().max_by_key(|&(_, &steps)| steps);
    if let Some((at, steps)) = most {
        let before: u64 = spent.iter().sum();
        let _ = write!(
            said,
            "; the {} before it took {before}, the most {} with {steps}",
            spent.len(),
            format_location(&expectations[at].location)
        );
    }
    said
}

/// The byte at `place` in the argument at `argument`, of the one argument a
/// program is run with: its name.
fn argument_byte(argument: usize, place: usize) -> u64 {
    assert_eq!(
        argument, 0,
        "a program run with one argument reads no other"
    );
    u64::from(b"program\0"[place])
}

struct Spent {
    status: u32,
    fuel: u64,
    calls: BTreeMap<String, u64>,
    stored_bytes: u64,
    copies: u64,
}

/// Compile once per fixture. Each evaluation starts with fresh memory,
/// streams and counters, even when two inputs use the same code.
pub(crate) struct Executable {
    program: faun_machine::ir::Program,
}

impl Executable {
    pub(crate) fn load(entry: &std::path::Path) -> Self {
        faun_driver::load_standard();
        let barb =
            lower_to_barb(entry, &X86_64_LINUX).unwrap_or_else(|error| panic!("{}", error.message));
        Self::prepare(barb)
    }

    fn prepare(barb: barb::Program) -> Self {
        let optimized = faun_driver::optimize(barb, &X86_64_LINUX);
        let machine = faun_machine::lower_to_machine_ir(&optimized, &X86_64_LINUX.routines())
            .unwrap_or_else(|error| panic!("{error}"));
        let program = X86_64_LINUX
            .prepare(&machine)
            .unwrap_or_else(|error| panic!("{error}"));
        Self { program }
    }

    fn run_on(&self, streams: &mut Streams) -> u32 {
        self.evaluate(streams, 100_000_000).unwrap().status
    }

    fn measure(&self, mut streams: Streams) -> (Exited, Spent) {
        let spent = self
            .evaluate(&mut streams, 100_000_000)
            .unwrap_or_else(|error| panic!("{error:?}"));
        let exited = Exited {
            status: spent.status,
            written: String::from_utf8(streams.output).expect("text written"),
        };
        (exited, spent)
    }

    pub(crate) fn run(&self, input: &[u8]) -> Exited {
        self.measure(Streams::reading(input)).0
    }

    pub(crate) fn failing_writes(&self, input: &[u8], errno: u64) -> Exited {
        let mut streams = Streams::reading(input);
        streams.errno = Some(errno);
        self.measure(streams).0
    }

    /// The read after all of `input` fails, where it would return the end.
    pub(crate) fn failing_reads(&self, input: &[u8], errno: u64) -> Exited {
        let mut streams = Streams::reading(input);
        streams.read_errno = Some(errno);
        self.measure(streams).0
    }

    pub(crate) fn count_fuel(&self, input: &[u8]) -> Counted {
        let (Exited { status, written }, spent) = self.measure(Streams::reading(input));
        Counted {
            status,
            written,
            fuel: spent.fuel,
        }
    }

    pub(crate) fn count_calls(&self, input: &[u8]) -> Called {
        let (Exited { status, written }, spent) = self.measure(Streams::reading(input));
        Called {
            status,
            written,
            stored_bytes: spent.stored_bytes,
            copies: spent.copies,
            calls: spent.calls,
        }
    }

    fn evaluate(&self, streams: &mut Streams, fuel: u64) -> Result<Spent, Error> {
        let prepared = &self.program;
        let evaluation = evaluate::evaluate(
            prepared,
            prepared.entry(),
            &[],
            evaluate::Config {
                fuel,
                ..evaluate::Config::default()
            },
            streams,
        )?;
        let halted = evaluation.halted().expect("a program that exits");
        let mut calls = BTreeMap::new();
        for (function, &count) in prepared.functions().iter().zip(&evaluation.counts.calls) {
            *calls
                .entry(prepared.name(function.name).to_owned())
                .or_default() += count;
        }
        Ok(Spent {
            status: u32::try_from(&halted[0]).expect("a status"),
            fuel: fuel - evaluation.fuel_remaining,
            calls,
            stored_bytes: evaluation.counts.stored_bytes,
            copies: evaluation.counts.copies,
        })
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A host that returns as Linux does: a count or a descriptor, or `-errno`.
#[derive(Default)]
struct Streams {
    input: std::collections::VecDeque<u8>,
    output: Vec<u8>,
    errno: Option<u64>,
    read_errno: Option<u64>,
    files: Directory,
    /// Each descriptor past the standard three, in order.
    open: Vec<Option<OpenFile>>,
    misused: usize,
    /// The fuel left as each record separator, `0x1e`, was written to
    /// standard output: as each expectation finished, in a test build.
    records: Vec<u64>,
}

struct OpenFile {
    name: String,
    at: usize,
    append: bool,
}

/// Linux's `open` flags, as far as the host module needs them.
const O_CREAT: u64 = 0o100;
const O_EXCL: u64 = 0o200;
const O_TRUNC: u64 = 0o1000;
const O_APPEND: u64 = 0o2000;

impl Streams {
    fn reading(input: &[u8]) -> Self {
        Self {
            input: input.iter().copied().collect(),
            ..Self::default()
        }
    }

    fn fuel_per_record(&self, fuel: u64) -> Vec<u64> {
        let mut left = fuel;
        self.records
            .iter()
            .map(|&now| {
                let took = left - now;
                left = now;
                took
            })
            .collect()
    }

    fn find_open(&mut self, fd: u64) -> Option<&mut OpenFile> {
        let at = usize::try_from(fd.checked_sub(3)?).ok()?;
        let found = self.open.get_mut(at)?.as_mut();
        if found.is_none() {
            self.misused += 1;
        }
        found
    }

    fn open(&mut self, name: &[u8], flags: u64) -> Result<u64, u64> {
        let name = String::from_utf8(name.to_vec()).map_err(|_| 22u64)?;
        // Rejects a path outside the directory, as `RESOLVE_BENEATH` does.
        if name.starts_with('/') || name.split('/').any(|part| part == "..") {
            return Err(18);
        }
        match self.files.get_mut(&name) {
            Some(_) if flags & O_CREAT != 0 && flags & O_EXCL != 0 => return Err(17),
            Some(bytes) if flags & O_TRUNC != 0 => bytes.clear(),
            Some(_) => {}
            None if flags & O_CREAT != 0 => {
                self.files.insert(name.clone(), Vec::new());
            }
            None => return Err(2),
        }
        self.open.push(Some(OpenFile {
            name,
            at: 0,
            append: flags & O_APPEND != 0,
        }));
        Ok(u64::try_from(self.open.len()).expect("a descriptor") + 2)
    }

    fn read_from(&mut self, fd: u64, requested: usize) -> Result<Vec<u8>, u64> {
        if fd == 0 {
            if self.input.is_empty()
                && let Some(errno) = self.read_errno
            {
                return Err(errno);
            }
            return Ok((0..requested)
                .map_while(|_| self.input.pop_front())
                .collect());
        }
        let opened = self.find_open(fd).ok_or(9u64)?;
        let (name, from) = (opened.name.clone(), opened.at);
        let contents = &self.files[&name];
        let from = from.min(contents.len());
        let taken = contents[from..(from + requested).min(contents.len())].to_vec();
        self.find_open(fd).expect("open").at = from + taken.len();
        Ok(taken)
    }

    fn write_to(&mut self, fd: u64, bytes: &[u8]) -> Result<usize, u64> {
        match fd {
            1 if self.errno.is_some() => return Err(self.errno.expect("a failing write")),
            1 => self.output.extend_from_slice(bytes),
            2 => {}
            _ => {
                let opened = self.find_open(fd).ok_or(9u64)?;
                let (name, append, from) = (opened.name.clone(), opened.append, opened.at);
                let contents = self.files.get_mut(&name).expect("an open file");
                let from = if append { contents.len() } else { from };
                let to = from + bytes.len();
                contents.resize(contents.len().max(to), 0);
                contents[from..to].copy_from_slice(bytes);
                self.find_open(fd).expect("open").at = to;
            }
        }
        Ok(bytes.len())
    }

    /// The size of a file, or of what is left of standard input, as a file
    /// redirected there says.
    fn size(&mut self, fd: u64) -> Result<u64, u64> {
        let size = if fd == 0 {
            self.input.len()
        } else {
            let name = self.find_open(fd).ok_or(9u64)?.name.clone();
            self.files[&name].len()
        };
        Ok(u64::try_from(size).expect("a size"))
    }

    fn close(&mut self, fd: u64) -> Result<u64, u64> {
        let at = usize::try_from(fd.checked_sub(3).ok_or(9u64)?).map_err(|_| 9u64)?;
        if let Some(opened @ Some(_)) = self.open.get_mut(at) {
            *opened = None;
            return Ok(0);
        }
        self.misused += 1;
        Err(9)
    }
}

/// How many bytes a routine filled at `at`, or its error.
fn filled(memory: &mut Memory<'_>, at: u64, bytes: Result<Vec<u8>, u64>) -> Result<u64, u64> {
    let bytes = bytes?;
    memory.write(at, &bytes).map_err(|_| 14u64)?;
    Ok(u64::try_from(bytes.len()).expect("a count"))
}

/// The bytes of `count` address and length pairs at `pairs`, each piece whole,
/// as `writev` writes to a file.
fn gathered(memory: &Memory<'_>, pairs: u64, count: u64) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::new();
    for at in 0..count {
        let pair = memory.read(pairs + 16 * at, 16)?.to_vec();
        let [address, len] =
            [0, 8].map(|from| u64::from_le_bytes(pair[from..from + 8].try_into().expect("a word")));
        let len = usize::try_from(len).expect("a count");
        bytes.extend_from_slice(memory.read(address, len)?);
    }
    Ok(bytes)
}

impl Host for Streams {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        memory: &mut Memory<'_>,
    ) -> Result<HostResult, Error> {
        let word = |value: &BigUint| u64::try_from(value).expect("a word");
        let count = |value: &BigUint| usize::try_from(word(value)).expect("a count");
        let result = match name {
            "exit!" => return Ok(HostResult::Halt(args.to_vec())),
            "read!" => filled(
                memory,
                word(&args[1]),
                self.read_from(word(&args[0]), count(&args[2])),
            ),
            "size!" => self.size(word(&args[0])),
            "write_pieces!" => {
                let bytes = gathered(memory, word(&args[1]), word(&args[2]))?;
                self.write_to(word(&args[0]), &bytes)
                    .map(|written| u64::try_from(written).expect("a count"))
            }
            // Never a short write.
            "write!" => {
                let bytes = memory.read(word(&args[1]), count(&args[2]))?.to_vec();
                if word(&args[0]) == 1 {
                    let ended = bytes.split(|&byte| byte == 0x1e).skip(1).count();
                    let fuel = memory.fuel_remaining();
                    self.records.extend(std::iter::repeat_n(fuel, ended));
                }
                self.write_to(word(&args[0]), &bytes)
                    .map(|written| u64::try_from(written).expect("a count"))
            }
            "open!" => {
                // A name arrives ended by a nul byte, as Linux reads it.
                let name = memory.read(word(&args[0]), count(&args[1]))?;
                let name = name.strip_suffix(&[0]).unwrap_or(name).to_vec();
                self.open(&name, word(&args[2]))
            }
            "close!" => self.close(word(&args[0])),
            // The one argument is the program's name.
            "argument_count!" => Ok(1),
            "argument_byte!" => Ok(argument_byte(count(&args[0]), count(&args[1]))),
            _ => return Err(Error::Host(name.to_owned())),
        };
        Ok(HostResult::Return(vec![BigUint::from(
            result.unwrap_or_else(|errno| 0u64.wrapping_sub(errno)),
        )]))
    }
}
