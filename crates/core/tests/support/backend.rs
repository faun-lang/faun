//! Shared backend conformance tests. Each target supplies its runner and size
//! baselines; every test here still runs independently against every emitter.

use super::{backend_core as faun_core, faun};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};

use faun_core::ir::{Binary, Class, Op, Program, ValueId};
use faun_core::programs;
use faun_core::targets::Target;

use super::{RUNNER, TARGET};

#[path = "backend/arithmetic.rs"]
mod arithmetic;
#[path = "backend/corpus.rs"]
mod corpus;
#[path = "backend/examples.rs"]
mod examples;
#[path = "backend/execution.rs"]
mod execution;

#[path = "expressions.rs"]
mod expressions;

pub(super) const EXIT_ZERO: &str = "import std.host {Host}

                                   main! : Host -> []
                                   main!(host) -> host.exit!(0)";

/// Programs built at the tier a target reads, for what a backend does with
/// IR it was handed.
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
            "import std.host {Host}\n\nmain! : Host -> []\nmain!(host) -> (\n  count = host.args.len()\n",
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
    // The first loop: a count going down to nought and a total going up
    // by it. By hand it is the total in the accumulator, the count where
    // it is stepped, and three instructions a turn.
    (
        "a count down",
        "import std.host {Host}

         total : (Nat, Nat) -> Nat
         total(0, sum) -> sum
         total(left, sum) -> total(left - 1, sum + left)

         main! : Host -> []
         main!(host) -> (
           count = host.args.len()
           kept = if count < 12 then count else host.exit!(0)
           host.exit!(U8.wrap(total(kept, 0)))
         )",
    ),
    (
        "a greeting",
        include_str!("../../../frontend/examples/minimal-hello.fn"),
    ),
];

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
/// go round handles the fault at the end of its stack, saying `stack
/// overflow` and exiting with status 3 rather than ending with `SIGSEGV`
/// and nothing said: 129 bytes on every such program, 25 of them telling
/// that fault from any other.
///
/// On the 6502, a program that grows its heap pays 38 bytes for `grow`
/// refusing to pass the frames, and for the frame pointer being set for it
/// to be measured against, which is what lets the heap have all the memory
/// the frames leave. A program whose calls can go round says `stack
/// overflow` on standard error and exits with status 3 where its calls run
/// out of stack, rather than wrapping the hardware stack and hanging: 39
/// bytes on every such program for the routine, the arguments it hands
/// `write` and the message, and 5 on each function in a cycle, which checks
/// the stack pointer on the way in.
const SIZES: &[(&str, [usize; 3])] = &[
    // The ladder, as the compiler builds it: a rise is the compiler getting
    // worse at the one thing small enough to read.
    ("a constant", [127, 17, 36]),
    ("the count", [129, 31, 152]),
    ("the count and a constant", [132, 34, 159]),
    ("the low bits of a sum", [131, 32, 159]),
    ("the count under a guard", [137, 41, 170]),
    ("the count and more", [142, 46, 173]),
    ("a shared intermediate", [152, 54, 185]),
    ("a count down", [171, 88, 245]),
    ("a greeting", [178, 51, 140]),
    // Built at the tier a target reads, and written favouring size, as
    // the rest are.
    ("two and two", [132, 40, 99]),
    ("hello world", [179, 61, 141]),
    ("a call", [141, 78, 113]),
    ("recursion", [303, 260, 141]),
    ("values across a call", [233, 390, 168]),
    ("a global", [224, 118, 148]),
    ("a computed length", [201, 178, 168]),
    ("eight bits", [133, 49, 104]),
    ("a flag", [205, 90, 131]),
    ("a carried total", [148, 75, 152]),
    ("a step first", [201, 79, 168]),
    ("a long arm", [265, 559, 237]),
    // The examples.
    ("exit", [128, 17, 96]),
    ("two-and-two", [128, 17, 96]),
    ("double", [128, 17, 96]),
    ("leave", [128, 17, 96]),
    ("bool", [158, 68, 196]),
    ("nat", [220, 155, 317]),
    ("width", [146, 52, 182]),
    ("argc", [154, 60, 195]),
    ("expressions", [150, 56, 189]),
    ("hello", [227, 190, 254]),
    // One runtime call, full-result comparison, startup and image headers:
    // these detect reintroduced value-counting regions above the targets.
    ("runtime Mul", [164, 209, 142]),
    ("runtime Div", [196, 247, 150]),
    ("runtime Mod", [194, 245, 148]),
];

/// The `crates` directory, found from whichever crate includes this file:
/// `core` itself, or a target under `crates/targets`.
fn crates() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|dir| dir.join("core/tests/support").is_dir())
        .expect("a crate inside the crates directory")
        .to_path_buf()
}

fn written() -> PathBuf {
    crates().join("core/tests/support/examples")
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

    faun_core::ir::validate(program).expect("a well-formed program");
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
            let mut child = command.spawn().expect("a machine to run it");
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
/// runner is handed that directory as the one the program runs in.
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
    let output = command
        .current_dir(&work)
        .stdin(Stdio::null())
        .output()
        .expect("a machine to run it");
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

/// A directory of its own, made, named for this process and the moment.
fn scratch(prefix: &str) -> PathBuf {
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

/// The program a target is handed once the machine passes have read it.
///
/// Most of the corpus is measured and run as written, which is the question
/// "what does a backend do with this"; a shape only the passes produce has
/// to be asked for separately.
fn optimized(program: &Program) -> Program {
    faun_core::ir::optimize(program)
}

/// The image `program` makes favouring size, which the sizes recorded
/// here hold to: a build favouring speed may spend bytes on it.
pub(super) fn bytes(program: &Program) -> Vec<u8> {
    TARGET.emit_with(
        program,
        faun_core::targets::Favour::Size,
        faun_core::targets::SymbolTable::Omitted,
    )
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
