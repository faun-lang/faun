//! Shared backend conformance tests. Each target supplies its runner and size
//! baselines; every test here still runs independently against every emitter.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};

use faun_driver::test_support as faun;
use faun_machine::ir::{Binary, Class, Op, Program, ValueId};
use faun_machine::programs;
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

pub(super) const EXIT_ZERO: &str = "main!(host) -> host.exit!(0)";

/// Programs built at the tier a target reads, for what a backend does with
/// IR it was passed.
fn corpus() -> [(&'static str, Program); 12] {
    [
        ("two and two", programs::two_and_two()),
        ("hello world", programs::hello_world()),
        ("a call", programs::calls_a_function()),
        ("recursion", programs::recurses()),
        ("values across a call", programs::values_survive_a_call()),
        ("a global", programs::counts_in_a_global()),
        ("a computed length", programs::writes_computed_length()),
        ("eight bits", programs::wraps_at_eight_bits()),
        ("a flag", programs::branches_on_a_flag_it_read()),
        ("a carried total", programs::carries_a_total_into_an_arm(3)),
        ("a step first", programs::counts_down_before_it_branches(3)),
        ("a long arm", programs::a_branch_over_a_long_arm(40, true)),
    ]
}

/// A program reading the count of its arguments as `count`, then `body`.
macro_rules! counted {
    ($body:literal) => {
        concat!(
            "main!(host) -> (\n  args = host.args!()\n  count = args.size()\n",
            $body,
            "\n)\n"
        )
    };
}

/// The simplest programs there are, each nearly the least a program can
/// do and the next doing one thing more: what they are for is the
/// question "is this as small as it can be", which nobody can answer
/// about a program doing four things at once. Arithmetic comes before
/// branching: the two wrapping rungs work something out from the count
/// without asking anything about it, and the guarded ones ask, with
/// limits small enough that what the guard proves is a few bits.
/// Every rung that reads the count reads it as this does and then leaves
/// with nothing worked out from it: reading the arguments builds their list,
/// which is the same code in each, so a rung's own work is what it adds to
/// this.
pub(super) const COUNTED_NOTHING: &str = counted!("  host.exit!(0)");

pub(super) const LADDER: [(&str, &str); 9] = [
    ("a constant", EXIT_ZERO),
    ("the count", counted!("  host.exit!(U8.wrap(count))")),
    (
        "the count and a constant",
        counted!("  host.exit!(U8.wrap(count + 4))"),
    ),
    (
        "the low bits of a sum",
        counted!("  host.exit!(U8.wrap(count + count))"),
    ),
    (
        "the count under a guard",
        counted!(
            "  kept = if count < 4 then count else host.exit!(0)\n  host.exit!(U8.wrap(kept))"
        ),
    ),
    (
        "the count and more",
        counted!(
            "  kept = if count < 4 then count else host.exit!(0)\n  host.exit!(U8.wrap(kept + 4))"
        ),
    ),
    // `a` feeds both `b` and the final addition: a target with one
    // accumulator has to choose which side to load first, and need not
    // store the side it already holds. `b` is `a` with the count's bits
    // turned over rather than the count added, so that no rearranging of
    // sums makes the three one product: what is asked is where two values
    // wanted twice are kept, and that stays the question.
    (
        "a shared intermediate",
        counted!(
            "  kept = if count < 32 then count else host.exit!(0)\n  a = kept + 3\n  b = a.xor(kept)\n  host.exit!(U8.wrap(a + b))"
        ),
    ),
    // The first loop: a count going down to zero and a total going up
    // by it. By hand it is the total in the accumulator, the count where
    // it is stepped, and three instructions a turn.
    (
        "a count down",
        "total : (Nat, Nat) -> Nat
         total(0, sum) -> sum
         total(left, sum) -> total(left - 1, sum + left)

         main!(host) -> (
           args = host.args!()
           count = args.size()
           kept = if count < 12 then count else host.exit!(0)
           host.exit!(U8.wrap(total(kept, 0)))
         )",
    ),
    (
        "a greeting",
        include_str!("../../../../examples/minimal-hello.fn"),
    ),
];

/// A program that leaves with one more than what standard output took of
/// an empty write: what the examples read as a count nothing knows before
/// the program runs, which allocates nothing.
pub(super) const WROTE_NOTHING: &str = "main!(host) -> (
  wrote = host.stdout.write_some!([])
  count = wrote.ok_or(0) + 1
  host.exit!(U8.wrap(count))
)
";

/// The examples whose sizes are recorded.
const EXAMPLES: [&str; 10] = [
    "exit",
    "two-and-two",
    "double",
    "leave",
    "bool",
    "nat",
    "width",
    "argc",
    "expressions",
    "hello",
];

/// Each program's image on each target the shared tests run on: x86-64,
/// the 6502 and wasm32. Lower these when emission improves; explain any
/// increase. An exit status is a `U8`, so an example whose status is worked
/// out from a `Nat` takes it modulo 256; where the arm that bounds it is
/// not seen to, that is real work.
///
/// On x86-64, two-operand IMUL does not reserve or clobber RAX/RCX/RDX,
/// which removes register transfers in the runtime multiply and
/// natural-number examples; a known multiplier is taken into the
/// instruction: three, five and nine as a LEA, which also takes a number
/// added next. A program that writes ignores `SIGPIPE` before anything
/// else, so a write to a closed pipe answers `BrokenPipe` as it does on
/// every other target: 21 bytes on every such program, and 4 more to put
/// the stack back where it reads its arguments. A program whose calls can
/// iterate handles the fault at the end of its stack, saying `stack
/// overflow` and exiting with status 3 rather than ending with `SIGSEGV`
/// and nothing said: 129 bytes on every such program, 25 of them telling
/// that fault from any other.
///
/// On the 6502, a program whose calls can iterate says `stack
/// overflow` on standard error and exits with status 3 where its calls run
/// out of stack, rather than wrapping the hardware stack and hanging: 39
/// bytes on every such program for the routine, the arguments it hands
/// `write` and the message, and 5 on each function in a cycle, which checks
/// the stack pointer on the way in.
///
/// A print that cannot be written ends the program with status 1, so
/// "hello" checks its write and calls `exit`: 1 byte on x86-64, 11 on the
/// 6502 and 65 on wasm32. Waiting where standard output is full and never
/// waits is another 43 on x86-64.
///
/// Two programs are baselines, and the programs that read what they read
/// are recorded by what they add to them. The rungs that read the count
/// build the list of arguments first, a few thousand bytes alike in each,
/// so each is recorded past "reading the count", which reads it the same way
/// and leaves with zero. The examples that work on a count nothing knows
/// read it from an empty write, and each is recorded past "an empty write",
/// which leaves with that count.
const SIZES: &[(&str, [isize; 3])] = &[
    // Targets with ample code space build the argument list with a buffer
    // begun for its first element, managed queue compaction and inline append.
    ("reading the count", [6240, 3372, 4698]),
    ("an empty write", [290, 64, 203]),
    // The ladder, as the compiler builds it: a rise is the compiler getting
    // worse at the one thing small enough to read. Where the count is read,
    // a rung's arm that leaves early now lies past the loop that builds the
    // list, too far for a short branch, and the count is a full word: the
    // guarded rungs and the count down are larger than when the count came
    // straight from the host.
    ("a constant", [127, 17, 36]),
    ("the count", [0, 8, 16]),
    ("the count and a constant", [0, 11, 19]),
    ("the low bits of a sum", [0, 9, 19]),
    ("the count under a guard", [32, 27, 26]),
    ("the count and more", [32, 29, 29]),
    ("a shared intermediate", [32, 37, 41]),
    ("a count down", [64, 67, 95]),
    ("a greeting", [249, 51, 137]),
    // Built at the tier a target reads, as the rest are.
    ("two and two", [132, 40, 99]),
    ("hello world", [179, 61, 138]),
    ("a call", [141, 78, 113]),
    ("recursion", [302, 255, 141]),
    // On x86-64, treating all caller-saved registers as clobbered
    // costs 20 bytes here even though this callee uses few of them.
    ("values across a call", [233, 237, 168]),
    ("a global", [224, 109, 132]),
    ("a computed length", [236, 108, 152]),
    ("eight bits", [133, 41, 104]),
    ("a flag", [203, 90, 124]),
    ("a carried total", [149, 75, 152]),
    ("a step first", [203, 79, 165]),
    // On x86-64 each of the forty additions of one carries its byte rather
    // than reading a register that already holds the number.
    ("a long arm", [300, 559, 237]),
    // The examples.
    ("exit", [128, 17, 96]),
    ("two-and-two", [128, 17, 96]),
    ("double", [128, 17, 96]),
    ("leave", [128, 17, 96]),
    ("bool", [11, 39, 13]),
    ("nat", [21, 66, 21]),
    ("width", [12, 35, 15]),
    ("argc", [14, 41, 28]),
    ("expressions", [14, 39, 21]),
    ("hello", [308, 201, 311]),
    // One runtime call, full-result comparison, startup and image headers:
    // these detect reintroduced value-counting regions above the targets.
    ("runtime Mul", [167, 209, 142]),
    ("runtime Div", [181, 247, 150]),
    ("runtime Mod", [176, 245, 148]),
];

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

    faun_machine::ir::validate(program).expect("a well-formed program");
    TARGET
        .accepts(program)
        .expect("this target must support the test program");
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
    let dir = scratch("faun");
    let path = TARGET
        .write(&TARGET.emit(program), &dir.join("program"))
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
        .write(&TARGET.emit(program), &dir.join("program"))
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
    faun_machine::ir::optimize(program)
}

/// The image of a program this target accepts as it stands: emitting one it
/// does not, such as one holding a list not yet prepared, would panic inside
/// the target rather than say so.
pub(super) fn bytes(program: &Program) -> Vec<u8> {
    TARGET
        .accepts(program)
        .expect("this target must support the test program");
    TARGET.emit(program)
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
        let value = b.constant(Class::fixed(bits), 1);
        b.ret(&[value]);
    });
    program
}
