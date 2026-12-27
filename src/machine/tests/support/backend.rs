//! Shared backend conformance tests. Each target supplies its runner and size
//! baselines; every test here still runs independently against every emitter.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};

use faun_driver::test_support as faun;
use faun_machine::ir::{Binary, Class, Op, Program, ValueId};
use faun_machine::programs::{self, image};
use faun_machine::targets::Target;

use super::{RUNNER, TARGET};

#[path = "backend/arithmetic.rs"]
mod arithmetic;
#[path = "backend/corpus.rs"]
mod corpus;
#[path = "backend/examples.rs"]
mod examples;
#[path = "backend/execution.rs"]
mod execution;
#[path = "backend/tail_calls.rs"]
mod tail_calls;

#[path = "expressions.rs"]
mod expressions;

#[path = "ladder.rs"]
mod ladder;
pub(super) use ladder::EXIT_ZERO;
use ladder::LADDER;

/// The `src` directory, found from whichever crate includes this file:
/// `machine` itself, or a target under `src/targets`.
fn crates() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|dir| dir.join("machine/tests/support").is_dir())
        .expect("a crate inside the src directory")
        .to_path_buf()
}

fn written() -> PathBuf {
    crates().join("machine/tests/support/examples")
}

/// Compile a Faun program for this target through the primary frontend.
pub(super) fn read(text: &str) -> Result<Program, String> {
    faun::lower(text, &TARGET)
}

/// The same, lowered without optimizing.
pub(super) fn read_unoptimized(text: &str) -> Result<Program, String> {
    faun::unoptimized(text, &TARGET)
}

pub(super) fn execute(program: &Program) -> (i32, String) {
    execute_counts(program, &[1]).remove(0)
}

fn execute_counts(program: &Program, counts: &[u16]) -> Vec<(i32, String)> {
    let cases: Vec<_> = counts.iter().map(|&count| (count, &[][..])).collect();
    execute_cases(program, &cases)
}

pub(super) fn execute_with_input(program: &Program, input: &[u8]) -> (i32, String) {
    execute_cases(program, &[(1, input)]).remove(0)
}

/// Emit once, then run that artifact for each argument/input case. Exercise
/// raw emission after explicitly establishing its preconditions; integration
/// tests separately cover the checked compilation wrappers.
#[expect(
    clippy::too_many_lines,
    reason = "one test artifact's write/run/cleanup lifecycle"
)]
fn execute_cases(program: &Program, cases: &[(u16, &[u8])]) -> Vec<(i32, String)> {
    static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
    let dir = scratch("faun");
    let path = TARGET
        .image_file()
        .write(&image(&TARGET, program), &dir.join("program"))
        .expect("somewhere to write it");
    let results = cases
        .iter()
        .map(|&(argc, input)| {
            assert!(argc >= 1, "the program name is an argument");
            let mut command = RUNNER.map_or_else(
                || Command::new(&path),
                |runner| {
                    let mut command = Command::new(runner);
                    command.arg(&path);
                    command
                },
            );
            command
                .args((1..argc).map(|_| "dummy"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let mut child = unless_busy(|| command.spawn()).expect("a machine to run it");
            child
                .stdin
                .take()
                .expect("piped stdin")
                .write_all(input)
                .expect("input for the program");
            let output = child.wait_with_output().expect("a machine to finish");
            let code = output.status.code().unwrap_or_else(|| {
                panic!(
                    "the program was signalled: {}",
                    String::from_utf8_lossy(&output.stderr)
                )
            });
            (
                code,
                String::from_utf8(output.stdout).expect("what it wrote, as text"),
            )
        })
        .collect();
    fs::remove_dir_all(&dir).expect("the scratch directory to go");
    results
}

pub(super) fn status(program: &Program) -> i32 {
    execute(program).0
}

/// Files by name, as a program finds or leaves them where it runs.
type Directory = std::collections::BTreeMap<String, Vec<u8>>;

/// Emit `program` and run it where `files` lie, in a directory of their
/// own: the status it exits with, and the files as it left them. A WASI
/// runner is passed that directory as the one the program runs in.
fn execute_among(program: &Program, files: &Directory) -> (i32, Directory) {
    let dir = scratch("faun-files");
    let work = dir.join("work");
    fs::create_dir_all(&work).expect("a directory to run in");
    for (name, bytes) in files {
        fs::write(work.join(name), bytes).expect("a file to start with");
    }
    let path = TARGET
        .image_file()
        .write(&image(&TARGET, program), &dir.join("program"))
        .expect("somewhere to write it");
    let mut command = RUNNER.map_or_else(
        || Command::new(&path),
        |runner| {
            let mut command = Command::new(runner);
            if runner == "wasmtime" {
                command.args(["run", "--dir", "."]);
            }
            command.arg(&path);
            command
        },
    );
    command.current_dir(&work).stdin(Stdio::null());
    let output = unless_busy(|| command.output()).expect("a machine to run it");
    let code = output.status.code().expect("a program that exits");
    let left = fs::read_dir(&work)
        .expect("the files it left")
        .map(|entry| {
            let entry = entry.expect("a file it left");
            (
                entry.file_name().into_string().expect("a name"),
                fs::read(entry.path()).expect("the fixture file must be readable"),
            )
        })
        .collect();
    fs::remove_dir_all(&dir).expect("the scratch directory to go");
    (code, left)
}

/// Runs a program just written, again while the kernel still counts its file
/// as open for writing.
///
/// Tests run beside each other, and a process forked by one of them holds
/// every file the others had open at that moment. The exec of a file so
/// held is rejected until that process is on its way, which is a race
/// between tests rather than anything a program did.
pub(super) fn unless_busy<T>(mut run: impl FnMut() -> io::Result<T>) -> io::Result<T> {
    for _ in 0..64 {
        match run() {
            Err(error) if error.kind() == io::ErrorKind::ExecutableFileBusy => {
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            result => return result,
        }
    }
    run()
}

/// A directory of its own, made, named for this process and the moment.
pub(super) fn scratch(prefix: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "{prefix}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("a clock after the epoch")
            .as_nanos()
    ));
    fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

/// The program a target is passed once the machine passes have read it.
///
/// Most of the corpus is measured and run as written, which is the question
/// "what does a backend do with this"; a shape only the passes produce has
/// to be asked for separately.
fn optimized(program: &Program) -> Program {
    faun_machine::ir::optimize(program, TARGET.word())
}

/// The image of a program that needs no preparation for this target.
pub(super) fn bytes(program: &Program) -> Vec<u8> {
    image(&TARGET, program)
}

pub(super) fn wide(value: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let value = b.constant(Class::Word, value);
        b.ret(&[value]);
    });
    program
}

pub(super) fn narrow(bits: u16) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        b.constant(Class::fixed(bits), 1);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    program
}
