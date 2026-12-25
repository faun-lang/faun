//! The x86-64 Windows target, through the real CLI.
//!
//! These tests run on Windows, as CI runs them, and are ignored elsewhere.
mod support;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use support::{Package, Ran};

const TARGET: &str = "x86_64-windows";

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
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn probes_match_the_interpreter() {
    support::assert_probes_match_the_interpreter(TARGET);
}

#[test]
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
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
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn arguments_arrive_whole() {
    let package = Package::new(
        "windows-arguments",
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
        r"end\",
        r"two\\",
        r#"x\"y"#,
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
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn streams_carry_every_byte() {
    let package = Package::new(
        "windows-streams",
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
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn stack_overflow_is_reported() {
    let package = Package::new(
        "windows-overflow",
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
    // Wine loses the exception if the stack isn't aligned when it runs out. The
    // alignment depends on the program.
    if cfg!(windows) {
        let deep = run(&package.entry(), &["100000000"], b"");
        assert_eq!(
            (deep.status, deep.stderr.as_str()),
            (Some(3), "stack overflow\n")
        );
    }
}

#[test]
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn clock_sleeps_and_entropy_draws() {
    let package = Package::new(
        "windows-clock",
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
        assert_eq!(said, expected, "{act} {name}");
    }
    assert_eq!(said.len(), cases.len());
}

#[test]
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn files_open_by_mode_and_name() {
    let package = Package::new("windows-files", FILES);
    std::fs::create_dir(package.entry().with_file_name("sub")).unwrap();
    let wide = "sub/\u{e9}\u{20ac}\u{1f600} x.txt";
    let cases = [
        ("overwrite", "a.txt", "Ok({})"),
        ("append", "a.txt", "Ok({})"),
        ("get", "a.txt", "Ok(\"abab\")"),
        ("overwrite", "a.txt", "Ok({})"),
        ("get", "./sub/../a.txt", "Ok(\"ab\")"),
        ("new", "a.txt", "AlreadyExists"),
        ("new", wide, "Ok({})"),
        ("get", wide, "Ok(\"ab\")"),
        ("edit", "none", "Missing"),
        ("get", "no/file", "Missing"),
        ("overwrite", "sub", "IsADirectory"),
        ("get", "../a.txt", "Escapes"),
        ("get", "sub/../../a.txt", "Escapes"),
        ("get", "/a.txt", "Escapes"),
        ("get", "C:/a.txt", "Escapes"),
        ("new", "con", "Malformed"),
        ("new", "sub/nul.txt", "Malformed"),
        ("new", "dot.", "Malformed"),
    ];
    check(&package, &cases);
    assert!(package.entry().with_file_name(wide).exists());
}

/// A rename step has both names in one argument, separated by `>`.
#[test]
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn files_are_renamed_and_removed() {
    let package = Package::new("windows-renaming", FILES);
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
        ("remove", "sub", "Error(IsADirectory)"),
        ("remove", "b", "Ok({})"),
        ("get", "b", "Missing"),
        ("rename", "sub>moved", "Ok({})"),
    ];
    check(&package, &cases);
    assert!(directory.join("moved").is_dir());
}

/// Wine follows links even when a program asks it not to, so this runs only on
/// Windows.
#[cfg(windows)]
#[test]
fn links_are_refused() {
    let package = Package::new("windows-links", FILES);
    let outside = Package::new("windows-outside", "main!(host) -> host.exit!(0)");
    let link = package.entry().with_file_name("link");
    let made = Command::new("cmd")
        .args(["/c", "mklink", "/J"])
        .arg(&link)
        .arg(outside.entry().parent().unwrap())
        .output()
        .unwrap();
    assert!(
        made.status.success(),
        "{}",
        String::from_utf8_lossy(&made.stdout)
    );
    assert_eq!(act(&package, &[("get", "link/main.fn")]), ["Escapes"]);
    let steps = [
        ("rename", "link/main.fn>main"),
        ("rename", "main.fn>link/new"),
        ("remove", "link/main.fn"),
    ];
    assert_eq!(act(&package, &steps), ["Error(Escapes)"; 3]);
    std::fs::remove_dir(link).unwrap();
}

/// The test needs its own console, which only Windows can give it.
#[cfg(windows)]
#[test]
fn typed_text_arrives_whole() {
    use std::os::windows::process::CommandExt;
    const CREATE_NEW_CONSOLE: u32 = 0x10;

    let package = Package::new(
        "windows-typed",
        r#"import faun.host {OutputFile, OutputMode.*, OpenError}

        main!(host) -> (
          first = host.stdin.read_line!()
          rest = host.stdin.read_text!()
          opened = host.files.open_output!("typed.txt", CreateNew)
          save!(opened, "${first} ${rest}")
          host.exit!(0)
        )

        save! : (Result(OutputFile, OpenError), Str) => {}
        save!(Error(_), _) -> {}
        save!(Ok(file), text) -> (
          _ = file.write!(text.to_utf8())
          _ = file.close!()
          {}
        )"#,
    );
    let program = package.entry().with_file_name("typed.exe");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "-o"])
        .arg(&program)
        .arg(package.entry())
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let typed = Command::new("powershell")
        .args(["-NoProfile", "-ExecutionPolicy", "Bypass", "-File"])
        .arg(repository("src/cli/tests/windows/type.ps1"))
        .arg(&program)
        .current_dir(package.entry().parent().unwrap())
        .creation_flags(CREATE_NEW_CONSOLE)
        .output()
        .unwrap();
    assert!(
        typed.status.success(),
        "{}",
        String::from_utf8_lossy(&typed.stderr)
    );
    let text = std::fs::read_to_string(package.entry().with_file_name("typed.txt")).unwrap();
    assert_eq!(
        text,
        "Ok(Line(\"\u{e9}\u{20ac}\u{1f600} x\")) Ok(\"two\\r\\n\")"
    );
}

/// Absolute paths on Windows can have a prefix that nobody types, which error
/// messages must leave out.
#[cfg(windows)]
#[test]
fn error_shows_plain_path() {
    let package = Package::new("windows-path-shown", "main!(host) -> missing");
    let checked = support::faun(&["check"], &package.entry(), &[], b"");
    assert_eq!(checked.status, Some(1));
    assert!(checked.stderr.contains(":\\"), "{}", checked.stderr);
    assert!(!checked.stderr.contains(r"\\?\"), "{}", checked.stderr);
}

#[test]
#[cfg_attr(not(windows), ignore = "runs only on Windows")]
fn environment_names_ignore_case() {
    let package = Package::new(
        "windows-environment",
        r#"main!(host) -> (
          environment = host.environment!()
          values = ["FAUN_ONE", "faun_one", "FAUN_NONE"].map(|name| environment.get(name).ok_or([]))
          host.exit!(if values == ["é".to_utf8(), "é".to_utf8(), []] then 0 else 1)
        )"#,
    );
    let status = run_within(&package).env("Faun_One", "é").status().unwrap();
    assert_eq!(status.code(), Some(0));
}
