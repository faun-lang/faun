//! The x86-64 Windows target, through the real CLI.
//!
//! On Windows these tests run. Elsewhere a program needs Wine, half a gigabyte
//! to fetch, so they are ignored unless asked for in the flake's `windows`
//! shell:
//!
//! ```sh
//! nix develop .#windows --command \
//!   cargo nextest run -p faun --test windows --run-ignored all
//! ```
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

/// Starts `faun run` in the package's own directory.
fn run_within(package: &Package) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_faun"));
    command
        .args(["run", "--target", TARGET])
        .arg(package.entry())
        .current_dir(package.entry().parent().unwrap());
    command
}

/// Each probe prints what its twin prints, by another way there, so nothing
/// but the programs says what is right.
#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn probes_match_their_twins() {
    let mut count = 0;
    for entry in std::fs::read_dir(repository("probes")).unwrap() {
        let probe = entry.unwrap().path();
        let Ok(sizes) = std::fs::read_to_string(probe.join("sizes")) else {
            continue;
        };
        let size = sizes
            .lines()
            .find_map(|line| line.strip_prefix("x86_64-linux "))
            .unwrap_or("100")
            .trim();
        let [main, twin] = ["main.fn", "twin.fn"].map(|name| run(&probe.join(name), &[size], b""));
        assert_eq!(main.status, Some(0), "{}: {}", probe.display(), main.stderr);
        assert_eq!(main.stdout, twin.stdout, "{}", probe.display());
        count += 1;
    }
    assert!(count >= 40, "{count} probes");
}

#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn expectations_hold() {
    for package in [
        "syntax/main.fn",
        "floats/f64.fn",
        "floats/f32.fn",
        "libraries/json/src/json.fn",
        "libraries/datetime/src/datetime.fn",
        "libraries/flate/src/flate.fn",
    ] {
        let entry = repository("crates/frontend/examples").join(package);
        let tested = support::faun(&["test", "--target", TARGET], &entry, &[], b"");
        assert_eq!(tested.status, Some(0), "{package}: {}", tested.stderr);
    }
}

#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn arguments_arrive_whole() {
    let package = Package::new(
        "windows-arguments",
        r#"main!(host) -> (
          lines = host.args.drop(1).map(|bytes| (
            argument = Str.from_utf8(bytes).ok_or("")
            "[${argument}]"
          ))
          host.print_lines!(lines)
          host.exit!(U8.of_nat(199 + host.args.len()))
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
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn streams_carry_every_byte() {
    let package = Package::new(
        "windows-streams",
        r#"main!(host) -> (
          read = host.stdin.read_to_end!()
          wrote = host.stdout.write_all!(read.ok_or([]))
          _ = host.stderr.write_all!("${wrote}".to_utf8())
          host.exit!(0)
        )"#,
    );
    let input: Vec<u8> = (0..1_000_003_u32)
        .map(|at| (at % 251).to_le_bytes()[0])
        .collect();
    let output = support::pipe(run_within(&package).stderr(Stdio::piped()), &input);
    assert_eq!(output.stdout, input);
    assert_eq!(output.stderr, b"Ok(1000003)");
}

#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn stack_overflow_is_reported() {
    let package = Package::new(
        "windows-overflow",
        r#"down : Nat -> Nat
        down(0) -> 0
        down(n) -> 1 + down(n - 1) * 3 % 7
        main!(host) -> (
          depth = Nat.from_utf8(host.args.get(1).ok_or([])).ok_or(0)
          host.println!("${down(depth)}")
          host.exit!(0)
        )"#,
    );
    let shallow = run(&package.entry(), &["40000"], b"");
    assert_eq!((shallow.status, shallow.stdout.as_str()), (Some(0), "5\n"));
    // Wine loses the exception where the stack is not aligned when it runs
    // out, which depends on the program.
    if cfg!(windows) {
        let deep = run(&package.entry(), &["100000000"], b"");
        assert_eq!(
            (deep.status, deep.stderr.as_str()),
            (Some(3), "stack overflow\n")
        );
    }
}

#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
fn clock_sleeps_and_entropy_draws() {
    let package = Package::new(
        "windows-clock",
        r"main!(host) -> (
          before = host.monotonic.now!()
          host.monotonic.sleep!(Duration.of_millis(60))
          after = host.monotonic.now!()
          time = host.wall_clock.now!()
          drawn = host.entropy.bytes!(70000)
          bytes = drawn.ok_or([])
          slept = after.since(before) >= Duration.of_millis(60)
          late = time > Timestamp.of_unix_nanos(Int.of_nat(1700000000000000000))
          fresh = bytes.len() == 70000 & bytes.take(32) != bytes.drop(32).take(32)
          host.exit!(if slept & late & fresh then 0 else 1)
        )",
    );
    assert_eq!(run(&package.entry(), &[], b"").status, Some(0));
}

const FILES: &str = r#"import std.host {Host, Files, File, Mode.*, OpenError}

open! : (Files, Str, Mode) => Str
open!(files, name, mode) -> (
  opened = files.open!(name, mode)
  closed!(opened)
)

closed! : Result(File, OpenError) => Str
closed!(Err(error)) -> "${error}"
closed!(Ok(file)) -> (
  closed = file.close!()
  "${closed}"
)

put! : (Files, Str, Mode) => Str
put!(files, name, mode) -> (
  opened = files.open!(name, mode)
  written!(opened)
)

written! : Result(File, OpenError) => Str
written!(Err(error)) -> "${error}"
written!(Ok(file)) -> (
  _ = file.write_all!("ab".to_utf8())
  closed = file.close!()
  "${closed}"
)

get! : (Files, Str) => Str
get!(files, name) -> (
  opened = files.open!(name, Read)
  read!(opened)
)

read! : Result(File, OpenError) => Str
read!(Err(error)) -> "${error}"
read!(Ok(file)) -> (
  text = file.read_to_str!()
  _ = file.close!()
  "${text}"
)

main! : Host => []
main!(host) -> (
  act!(host, host.args.drop(1).map(|arg| Str.from_utf8(arg).ok_or("")))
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
  said = open!(host.files, name, Edit)
  host.println!(said)
  act!(host, rest)
)
act!(_, _) -> {}
"#;

/// Runs each step, as a word and a name, where `package` is.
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

#[test]
#[cfg_attr(not(windows), ignore = "needs Wine, which the `windows` shell has")]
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
        ("edit", "none", "NotFound"),
        ("get", "no/file", "NotFound"),
        ("overwrite", "sub", "IsADirectory"),
        ("get", "../a.txt", "Escapes"),
        ("get", "sub/../../a.txt", "Escapes"),
        ("get", "/a.txt", "Escapes"),
        ("get", "C:/a.txt", "Escapes"),
        ("new", "con", "Other(51)"),
        ("new", "sub/nul.txt", "Other(51)"),
        ("new", "dot.", "Other(51)"),
    ];
    let steps = cases.map(|(act, name, _)| (act, name));
    let said = act(&package, &steps);
    for ((act, name, expected), said) in cases.into_iter().zip(&said) {
        assert_eq!(said, expected, "{act} {name}");
    }
    assert_eq!(said.len(), cases.len());
    assert!(package.entry().with_file_name(wide).exists());
}

/// Wine follows a link it was told not to, so only Windows can say.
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
    std::fs::remove_dir(link).unwrap();
}

/// A console of its own, which only Windows gives a test.
#[cfg(windows)]
#[test]
fn typed_text_arrives_whole() {
    use std::os::windows::process::CommandExt;
    const CREATE_NEW_CONSOLE: u32 = 0x10;

    let package = Package::new(
        "windows-typed",
        r#"import std.host {File, Mode.*, OpenError}

        main!(host) -> (
          read = host.stdin.read_to_str!()
          opened = host.files.open!("typed.txt", CreateNew)
          save!(opened, read.ok_or("not text"))
          host.exit!(0)
        )

        save! : (Result(File, OpenError), Str) => {}
        save!(Err(_), _) -> {}
        save!(Ok(file), text) -> (
          _ = file.write_all!(text.to_utf8())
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
        .arg(repository("crates/cli/tests/windows/type.ps1"))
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
    assert_eq!(text, "\u{e9}\u{20ac}\u{1f600} x\r\ntwo\r\n");
}

/// Windows's absolute paths have a prefix that nobody writes.
#[cfg(windows)]
#[test]
fn error_shows_plain_path() {
    let package = Package::new("windows-path-shown", "main!(host) -> missing");
    let checked = support::faun(&["check"], &package.entry(), &[], b"");
    assert_eq!(checked.status, Some(1));
    assert!(checked.stderr.contains(":\\"), "{}", checked.stderr);
    assert!(!checked.stderr.contains(r"\\?\"), "{}", checked.stderr);
}
