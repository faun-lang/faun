//! The macOS target for Apple Silicon, through the real CLI.
//!
//! Its programs run only on an Apple Silicon Mac, where `faun run` runs them
//! in place, so elsewhere these tests are ignored. CI runs them on one:
//!
//! ```sh
//! cargo test -p faun --test macos
//! ```
mod support;

// Sockets, the poller, HTTP, tasks and the standard streams, which build for this
// machine's own target.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "programs/http.rs"]
mod http;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "programs/network.rs"]
mod network;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "programs/streams.rs"]
mod streams;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "programs/tasks.rs"]
mod tasks;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use support::{Package, Ran};

const TARGET: &str = "aarch64-macos";

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn run(entry: &Path, args: &[&str], input: &[u8]) -> Ran {
    support::faun(&["run", "--target", TARGET], entry, args, input)
}

fn run_within(package: &Package) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_faun"));
    command
        .args(["run", "--target", TARGET])
        .arg(package.entry())
        .current_dir(package.entry().parent().unwrap());
    command
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn probes_match_the_interpreter() {
    support::assert_probes_match_the_interpreter(TARGET);
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn expectations_hold() {
    for package in [
        "syntax/main.fn",
        "floats/f64.fn",
        "floats/f32.fn",
        "libraries/select/src/select.fn",
    ] {
        let entry = repository("examples").join(package);
        let tested = support::faun(&["test", "--target", TARGET], &entry, &[], b"");
        assert_eq!(tested.status, Some(0), "{package}: {}", tested.stderr);
    }
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn arguments_arrive_whole() {
    let package = Package::new(
        "macos-arguments",
        r#"main!(host) -> (
          lines = host.args!().drop(1).map(|bytes| (
            argument = Str.from_utf8(bytes).ok_or("")
            "[${argument}]"
          ))
          host.print_lines!(lines)
          host.exit!(U8.wrap(199 + host.args!().size()))
        )"#,
    );
    let args = [
        "a b",
        "q\"uote",
        r"back\slash",
        "",
        "\u{e9}\u{20ac}\u{1f600}",
        "tab\there",
    ];
    for count in [0, 1, args.len()] {
        let ran = run(&package.entry(), &args[..count], b"");
        let expected: Vec<String> = args[..count].iter().map(|arg| format!("[{arg}]")).collect();
        assert_eq!(ran.stdout.lines().collect::<Vec<_>>(), expected);
        assert_eq!(ran.status, Some(200 + i32::try_from(count).unwrap()));
    }
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn streams_carry_every_byte() {
    let package = Package::new(
        "macos-streams",
        r#"main!(host) -> (
          read = host.stdin.read_all!()
          wrote = host.stdout.write!(read.ok_or([]))
          _ = host.stderr.write!("${wrote}".to_utf8())
          host.exit!(0)
        )"#,
    );
    let input: Vec<u8> = (0..1_000_003_u32)
        .map(|at| (at % 251).to_le_bytes()[0])
        .collect();
    let output = support::pipe(run_within(&package).stderr(Stdio::piped()), &input);
    assert_eq!(output.stdout, input);
    assert_eq!(output.stderr, b"Ok({})");
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn stack_overflow_is_reported() {
    let package = Package::new(
        "macos-overflow",
        r#"down : Nat -> Nat
        down(0) -> 0
        down(n) -> 1 + down(n - 1) * 3 % 7
        main!(host) -> (
          args = host.args!()
          depth = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.println!("${down(depth)}")
          host.exit!(0)
        )"#,
    );
    let shallow = run(&package.entry(), &["40000"], b"");
    assert_eq!((shallow.status, shallow.stdout.as_str()), (Some(0), "5\n"));
    let deep = run(&package.entry(), &["100000000"], b"");
    assert_eq!(
        (deep.status, deep.stderr.as_str()),
        (Some(3), "stack overflow\n")
    );
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn clock_sleeps_and_entropy_draws() {
    let package = Package::new(
        "macos-clock",
        r"main!(host) -> (
          before = host.monotonic_clock.now!()
          host.monotonic_clock.sleep!(Duration.of_milliseconds(60))
          after = host.monotonic_clock.now!()
          time = host.wall_clock.now!()
          drawn = host.entropy.bytes!(70000)
          bytes = drawn.ok_or([])
          slept = after.since(before) >= Duration.of_milliseconds(60)
          late = time > Timestamp.of_unix_nanoseconds(Int.of_nat(1700000000000000000))
          fresh = bytes.size() == 70000 & bytes.keep(32) != bytes.drop(32).keep(32)
          host.exit!(if slept & late & fresh then 0 else 1)
        )",
    );
    assert_eq!(run(&package.entry(), &[], b"").status, Some(0));
}

const FILES: &str = r#"import faun.host {Host, Files, InputFile, OutputFile, EditFile, OutputMode.*, EditMode.*, OpenError}

edit! : (Files, Str) => Str
edit!(files, name) -> (
  opened = files.open_edit!(name, Existing)
  closed!(opened)
)

closed! : Result(EditFile, OpenError) => Str
closed!(Error(error)) -> "${error}"
closed!(Ok(file)) -> (
  closed = file.close!()
  "${closed}"
)

put! : (Files, Str, OutputMode) => Str
put!(files, name, mode) -> (
  opened = files.open_output!(name, mode)
  written!(opened)
)

written! : Result(OutputFile, OpenError) => Str
written!(Error(error)) -> "${error}"
written!(Ok(file)) -> (
  _ = file.write!("ab".to_utf8())
  closed = file.close!()
  "${closed}"
)

get! : (Files, Str) => Str
get!(files, name) -> (
  opened = files.open!(name)
  read!(opened)
)

read! : Result(InputFile, OpenError) => Str
read!(Error(error)) -> "${error}"
read!(Ok(file)) -> (
  text = file.read_text!()
  _ = file.close!()
  "${text}"
)

main!(host) -> (
  args = host.args!()
  act!(host, args.drop(1).map(|arg| Str.from_utf8(arg).ok_or("")))
  host.exit!(0)
)

act! : (Host, List(Str)) => {}
act!(host, ["get", name, *rest]) -> (
  said = get!(host.files, name)
  host.println!(said)
  act!(host, rest)
)
act!(host, ["overwrite", name, *rest]) -> (
  said = put!(host.files, name, Overwrite)
  host.println!(said)
  act!(host, rest)
)
act!(host, ["append", name, *rest]) -> (
  said = put!(host.files, name, Append)
  host.println!(said)
  act!(host, rest)
)
act!(host, ["new", name, *rest]) -> (
  said = put!(host.files, name, CreateNew)
  host.println!(said)
  act!(host, rest)
)
act!(host, ["edit", name, *rest]) -> (
  said = edit!(host.files, name)
  host.println!(said)
  act!(host, rest)
)
act!(host, ["rename", names, *rest]) -> (
  names = names.split_once(">").ok_or({before: "", after: ""})
  said = host.files.rename!(names.before, names.after)
  host.println!("${said}")
  act!(host, rest)
)
act!(host, ["remove", name, *rest]) -> (
  said = host.files.remove!(name)
  host.println!("${said}")
  act!(host, rest)
)
act!(_, _) -> {}
"#;

/// Passes each step to the program as a word and a name, and returns what the
/// program prints. It runs in the package's directory.
fn act(package: &Package, steps: &[(&str, &str)]) -> Vec<String> {
    let args = steps.iter().flat_map(|&step| <[&str; 2]>::from(step));
    let output = run_within(package).arg("--").args(args).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let said = String::from_utf8(output.stdout).unwrap();
    said.lines().map(str::to_owned).collect()
}

/// Runs each step and checks what it prints.
fn check(package: &Package, cases: &[(&str, &str, &str)]) {
    let steps = cases
        .iter()
        .map(|&(act, name, _)| (act, name))
        .collect::<Vec<_>>();
    let said = act(package, &steps);
    for (&(act, name, expected), said) in cases.iter().zip(&said) {
        // macOS 15 rejects a name that leads out of the directory with
        // `EACCES`. That error also covers files that can't be read, so the
        // program prints `Denied`.
        if expected.replace("Escapes", "Denied") == *said {
            continue;
        }
        assert_eq!(said, expected, "{act} {name}");
    }
    assert_eq!(said.len(), cases.len());
}

/// A file is read using its size, so a large file must arrive whole.
#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn files_open_by_mode_and_name() {
    let package = Package::new("macos-files", FILES);
    let directory = package.entry().parent().unwrap().to_owned();
    std::fs::create_dir(directory.join("sub")).unwrap();
    let big = "x".repeat(300_000);
    std::fs::write(directory.join("big.txt"), &big).unwrap();
    let wide = "sub/\u{e9}\u{20ac}\u{1f600} x.txt";
    let big_said = format!("Ok(\"{big}\")");
    let cases = [
        ("overwrite", "a.txt", "Ok({})"),
        ("append", "a.txt", "Ok({})"),
        ("get", "a.txt", "Ok(\"abab\")"),
        ("overwrite", "a.txt", "Ok({})"),
        ("get", "./sub/../a.txt", "Ok(\"ab\")"),
        ("new", "a.txt", "AlreadyExists"),
        ("new", wide, "Ok({})"),
        ("get", wide, "Ok(\"ab\")"),
        ("get", "big.txt", big_said.as_str()),
        ("edit", "none", "Missing"),
        ("get", "no/file", "Missing"),
        ("overwrite", "sub", "IsADirectory"),
        ("get", "../a.txt", "Escapes"),
        ("get", "sub/../../a.txt", "Escapes"),
        ("get", "/a.txt", "Escapes"),
    ];
    check(&package, &cases);
    assert!(directory.join(wide).exists());
}

/// A rename step has both names in one argument, separated by `>`.
#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn files_are_renamed_and_removed() {
    let package = Package::new("macos-renaming", FILES);
    let directory = package.entry().parent().unwrap().to_owned();
    std::fs::create_dir(directory.join("sub")).unwrap();
    let cases = [
        ("new", "a.txt", "Ok({})"),
        ("rename", "a.txt>sub/b.txt", "Ok({})"),
        ("get", "a.txt", "Missing"),
        ("overwrite", "a.txt", "Ok({})"),
        ("append", "a.txt", "Ok({})"),
        ("rename", "a.txt>sub/b.txt", "Ok({})"),
        ("get", "sub/b.txt", "Ok(\"abab\")"),
        ("rename", "sub/b.txt>b", "Ok({})"),
        ("rename", "none>c", "Error(Missing)"),
        ("rename", "b>no/b", "Error(Missing)"),
        ("rename", "b>../b", "Error(Escapes)"),
        ("rename", "../b>b", "Error(Escapes)"),
        ("rename", "b>/b", "Error(Escapes)"),
        ("remove", "sub/../../b", "Error(Escapes)"),
        ("remove", "none", "Error(Missing)"),
        ("remove", "sub", "Error(Denied)"),
        ("remove", "b", "Ok({})"),
        ("get", "b", "Missing"),
        ("rename", "sub>moved", "Ok({})"),
    ];
    check(&package, &cases);
    assert!(directory.join("moved").is_dir());
}

/// The flag that has the system refuse it is newer than any other call a
/// program makes, and an older system ignores it.
#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn links_never_leave_the_directory() {
    let package = Package::new("macos-links", FILES);
    std::fs::create_dir(package.entry().with_file_name("sub")).unwrap();
    let link = package.entry().with_file_name("above");
    std::os::unix::fs::symlink("..", link).unwrap();
    let steps = [
        ("overwrite", "above/out"),
        ("remove", "above/out"),
        ("rename", "above/out>in"),
        ("rename", "in>above/out"),
    ];
    for said in act(&package, &steps) {
        let refused = ["Denied", "Escapes", "Error(Denied)", "Error(Escapes)"];
        assert!(refused.contains(&said.as_str()), "{said}");
    }
}

#[test]
#[cfg_attr(
    not(all(target_os = "macos", target_arch = "aarch64")),
    ignore = "runs only on an Apple Silicon Mac"
)]
fn environment_is_what_was_passed() {
    let program = repository("src/cli/tests/processes/environment.fn");
    let ran = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["run", "--target", TARGET])
        .arg(program)
        .envs([("A", "one"), ("EMPTY", ""), ("TWICE", "1")])
        .output()
        .unwrap();
    let written = String::from_utf8(ran.stdout).unwrap();
    let (_, values) = written.split_once(' ').unwrap();
    assert_eq!(
        values,
        "[Ok([111, 110, 101]), Ok([]), Error(Missing), Error(Missing), Ok([49])]\n"
    );
}
