//! Runs the commands as a shell does.
#![cfg(unix)]

use std::{
    fs,
    io::{BufRead as _, BufReader, Write as _},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

/// The target for the machine that runs the tests.
const HOST: &str = if cfg!(target_os = "macos") {
    "aarch64-macos"
} else if cfg!(target_arch = "aarch64") {
    "aarch64-linux"
} else {
    "x86_64-linux"
};

/// Exits with the number of its arguments, which include its own name.
const COUNT: &str = "main!(h) -> h.exit!(U8.wrap(h.args!().size()))\n";

/// A folder for one test, deleted with the value.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("commands-{}", std::process::id()))
            .join(name);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_tiny-core"));
        command.current_dir(&self.0).env("TMPDIR", &self.0);
        command.args(args);
        command
    }

    /// The exit status, standard output and standard error.
    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let Output {
            status,
            stdout,
            stderr,
        } = self.command(args).output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (status.code().unwrap(), text(stdout), text(stderr))
    }

    #[track_caller]
    fn rejects(&self, args: &[&str], status: i32, error: &str) {
        let expected = (status, String::new(), format!("error: {error}\n"));
        assert_eq!(self.run(args), expected, "{args:?}");
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).ok();
    }
}

#[test]
fn run_passes_on_arguments_and_the_exit_status() {
    let folder = Folder::new("run");
    folder.write("main.fn", COUNT);
    for (args, status) in [
        (&["run"][..], 1),
        (&["run", "main.fn"], 1),
        (&["run", "."], 1),
        (&["run", "main.fn", "a", "--help"], 3),
        (&["run", "main.fn", "--", "a"], 3),
        (&["run", "--target", HOST, "main.fn", "-o"], 2),
    ] {
        let expected = (status, String::new(), String::new());
        assert_eq!(folder.run(args), expected, "{args:?}");
    }
    let left = fs::read_dir(&folder.0).unwrap().count();
    assert_eq!(left, 1, "`run` leaves nothing in the temporary folder");
}

#[test]
fn read_named_input() {
    let folder = Folder::new("files");
    folder.write(
        "main.fn",
        r#"import faun {close_after!}

main!(h) -> (
  h.args!().get(1).try_map(Str.from_utf8) is Ok(path)
    else return h.exit!(2)
  h.files.open!(path) is Ok(lines) else return h.exit!(3)
  close_after!(lines, .fold_lines!(0, |n, _| n + 1)) is Ok(n)
    else return h.exit!(4)
  h.println!("${n}")
  h.exit!(0)
)
"#,
    );
    folder.write("é", &format!("{}\r\nlast", "x".repeat(8191)));
    let (status, lines, _) = folder.run(&["run", "main.fn", "é"]);
    assert_eq!((status, lines.as_str()), (0, "2\n"));
    assert_eq!(folder.run(&["run"]).0, 2);
    assert_eq!(folder.run(&["run", "main.fn", "missing"]).0, 3);
    let absolute = folder.0.join("é");
    let name = absolute.to_str().unwrap();
    assert_eq!(folder.run(&["run", "main.fn", name]).0, 3);
    assert_eq!(folder.run(&["run", "main.fn", "../files/é"]).0, 3);
    fs::write(folder.0.join("bad"), [0xff]).unwrap();
    assert_eq!(folder.run(&["run", "main.fn", "bad"]).0, 4);
}

#[test]
fn a_target_refuses_what_its_library_lacks() {
    let folder = Folder::new("lacking");
    folder.write(
        "main.fn",
        r#"main!(h) -> (
  h.directories.open!("a") is Ok(_) else return h.exit!(1)
  h.exit!(0)
)
"#,
    );
    let build = |target| folder.run(&["build", "--target", target, "main.fn"]);
    assert_eq!(build("aarch64-linux").0, 0);
    let (status, _, error) = build("aarch64-macos");
    assert_eq!(status, 1);
    assert!(error.contains("the library's `directories`"), "{error}");
}

#[test]
fn check_loads_the_same_definitions_as_build() {
    let folder = Folder::new("check_modules");
    for text in [
        include_str!("../../tests/programs/numbers/trigonometry.fn"),
        include_str!("../../tests/programs/records/undeclared.fn"),
    ] {
        folder.write("main.fn", text);
        let (status, _, error) = folder.run(&["check"]);
        assert_eq!(status, 0, "{error}");
    }
}

#[test]
fn build_names_and_replaces_the_executable() {
    let folder = Folder::new("build");
    folder.write("main.fn", COUNT);
    folder.write("hello.fn", COUNT);
    for (args, output) in [
        (&["build"][..], "build"),
        (&["build", "hello.fn"], "hello"),
        (&["build", "hello.fn"], "hello"),
        (&["build", "-o", "x", "hello.fn"], "x"),
        (&["build", "hello.fn", "--output=y"], "y"),
        (&["build", "hello.fn", "-oz", "--target", HOST], "z"),
    ] {
        let expected = (0, format!("wrote {output}\n"), String::new());
        assert_eq!(folder.run(args), expected, "{args:?}");
        let program = Command::new(folder.0.join(output)).arg("a").status();
        assert_eq!(program.unwrap().code(), Some(2), "{args:?}");
    }
}

/// It has the headers, `main!` and one system call, and no part of the runtime.
#[test]
fn a_program_that_only_exits_stays_small() {
    let folder = Folder::new("small");
    folder.write("main.fn", "main!(h) -> h.exit!(0)\n");
    for target in ["x86_64-linux", "aarch64-linux"] {
        let built = folder.run(&["build", "--target", target, "main.fn", "-o", "small"]);
        assert_eq!(built.0, 0, "{}", built.2);
        let size = fs::metadata(folder.0.join("small")).unwrap().len();
        assert!(size <= 200, "{target}: {size} bytes");
    }
}

/// Other code is slow until the program clears the vector registers, so no jump
/// out of the loop can skip that.
#[test]
fn a_vector_loop_ends_by_clearing_its_registers() {
    const CLEAR: [u8; 3] = [0xc5, 0xf8, 0x77]; // vzeroupper
    let folder = Folder::new("vectors");
    folder.write(
        "main.fn",
        "step : (List(F64), List(F64)) -> List(F64)
step(xs, ys) -> xs.map2(ys, |x, y| x * 0.5 + y)
main!(host) -> host.run!(|{args}| (
  xs = List.range(args.size() * 99).map(|i| F64.round_of_nat(i))
  9.times(xs, |ys| step(xs, ys)).sum().to_fixed(3)
))
",
    );
    let built = folder.run(&["build", "--target", "x86_64-linux", "main.fn", "-o", "out"]);
    assert_eq!(built.0, 0, "{}", built.2);
    let code = fs::read(folder.0.join("out")).unwrap();
    let ends = (5..code.len()).filter(|&i| code[i..].starts_with(&CLEAR));
    let skipped = |&i: &usize| code[i - 2] == 0xeb || code[i - 5] == 0xe9;
    assert!(ends.clone().next().is_some());
    assert_eq!(ends.filter(skipped).count(), 0);
}

/// The program collects its output, but not while it waits for more input.
#[test]
fn map_lines_answers_each_line() {
    let folder = Folder::new("answer");
    let program = "main!(host) -> (
  done = host.stdin.map_lines!(host.stdout, |line| line)
  host.exit!(if done.is_ok() then 0 else 1)
)
";
    folder.write("main.fn", program);
    assert_eq!(folder.run(&["build", "-o", "x"]).0, 0);
    let mut child = Command::new(folder.0.join("x"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    for text in ["a", "b"] {
        writeln!(input, "{text}").unwrap();
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        assert_eq!(line, format!("{text}\n"));
    }
    drop(input);
    assert!(child.wait().unwrap().success());
}

#[test]
fn build_prints_the_time_of_each_stage() {
    let folder = Folder::new("time");
    folder.write("main.fn", COUNT);
    let (status, _, times) = folder.run(&["build", "--time"]);
    assert_eq!(status, 0);
    let stages: Vec<_> = times
        .lines()
        .map(|line| {
            let [stage, time, "ms"] = line.split_whitespace().collect::<Vec<_>>()[..] else {
                panic!("{line}");
            };
            time.parse::<f64>().unwrap();
            stage
        })
        .collect();
    let expected = ["read", "load", "compile", "finish", "write", "total"];
    assert_eq!(stages, expected);
}

#[test]
fn build_keeps_sources_and_folders() {
    let folder = Folder::new("keep");
    folder.write("main.fn", COUNT);
    folder.write("other.fn", COUNT);
    fs::create_dir(folder.0.join("out")).unwrap();
    for file in ["main.fn", "other.fn"] {
        let error = format!("output `{file}` is a source file");
        folder.rejects(&["build", "-o", file], 1, &error);
        assert_eq!(fs::read_to_string(folder.0.join(file)).unwrap(), COUNT);
    }
    let error = "cannot write `out`: Is a directory (os error 21)";
    folder.rejects(&["build", "-o", "out"], 1, error);
}

#[test]
fn check_writes_no_executable() {
    let folder = Folder::new("check");
    folder.write("main.fn", COUNT);
    let checked = (0, "checked main.fn\n".to_owned(), String::new());
    assert_eq!(folder.run(&["check"]), checked);
    assert_eq!(fs::read_dir(&folder.0).unwrap().count(), 1);
    folder.write("main.fn", "main!(h) -> h.exit!(True)\n");
    assert_eq!(folder.run(&["check"]).0, 1);
}

#[test]
fn errors_show_the_source() {
    let folder = Folder::new("errors");
    folder.write(
        "main.fn",
        "f(x) -> x + True\nmain!(h) -> h.exit!(U8.wrap(f(1)))\n",
    );
    folder.write("broken.fn", "main!(h) ->\n    h.exit!(1\n");
    for (file, error) in [("main.fn", MIXED), ("broken.fn", UNCLOSED)] {
        folder.rejects(&["check", file], 1, error);
    }
    let colored = folder.command(&["check"]).env("FORCE_COLOR", "1").output();
    assert!(colored.unwrap().stderr.contains(&b'\x1b'));
}

const MIXED: &str = "expected an integer
 --> main.fn:1:13
  |
1 | f(x) -> x + True
  |             ^^^^";

const UNCLOSED: &str = "this `(` needs a closing `)`
 --> broken.fn:2:12
  |
2 |     h.exit!(1
  |            ^";

#[test]
fn a_missing_source_file_is_named() {
    let folder = Folder::new("missing");
    for (args, file) in [
        (&["check"][..], "main.fn"),
        (&["check", "."], "./main.fn"),
        (&["check", "x.fn"], "x.fn"),
    ] {
        let error = format!("cannot read `{file}`: No such file or directory (os error 2)");
        folder.rejects(args, 1, &error);
    }
}

#[test]
fn wrong_arguments_exit_with_2() {
    let folder = Folder::new("wrong");
    let help = "\n  = help: see `tiny-core --help`";
    for (args, error, help) in [
        (
            &["biuld"][..],
            "unknown command `biuld`",
            "\n  = help: did you mean `build`?",
        ),
        (&["frobnicate"], "unknown command `frobnicate`", help),
        (&["check", "-o", "x"], "invalid option '-o'", help),
        (&["build", "a", "b"], "unexpected argument \"b\"", help),
        (&["build", "-o"], "missing argument for option '-o'", help),
        (
            &["build", "--target", "vax"],
            "unknown target `vax`, expected x86_64-linux, aarch64-macos, aarch64-linux or wasm32-wasi",
            "",
        ),
    ] {
        folder.rejects(args, 2, &format!("{error}{help}"));
    }
}

#[test]
fn help_is_printed_when_asked_for() {
    let folder = Folder::new("help");
    let help = folder.run(&["--help"]);
    assert_eq!(help.0, 0);
    assert!(help.1.contains("Usage: tiny-core run"));
    for args in [&[][..], &["-h"], &["run", "--help"], &["build", "x", "-h"]] {
        assert_eq!(folder.run(args), help, "{args:?}");
    }
}

#[test]
fn linux_programs_only_pay_for_the_helpers_they_call() {
    let folder = Folder::new("small");
    for target in ["x86_64-linux", "aarch64-linux"] {
        // The ELF headers take 176 bytes. Leave room for entry, main and
        // `exit`, and for a single write in the last program.
        for (source, limit) in [
            ("main!(h) -> h.exit!(0)", 280),
            (COUNT, 280),
            (r#"main!(h) -> h.run!(|{args}| "hi")"#, 768),
        ] {
            folder.write("main.fn", source);
            let result = folder
                .command(&["build", "--target", target, "main.fn", "-o", "program"])
                .env("PATH", &folder.0)
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
            let size = fs::metadata(folder.0.join("program")).unwrap().len();
            assert!(size < limit, "{target} built {size} bytes for {source}");
        }
    }
}

/// Every step makes large numbers in one way, and nothing keeps them.
#[cfg(target_os = "linux")]
const NUMBERS: &str = r#"Row = {key: Nat, weight: F64}
Cell : [Empty, One(Nat, List(Nat))]
cell : Nat -> Cell
cell(n) -> if n % 3 == 0 then Empty else One(n, [n, 1])
size : Cell -> Nat
size(Empty) -> 0
size(One(n, ns)) -> n + ns.sum()
step : (Nat, Nat) -> Nat
step(i, x) -> (
  xs = [x, i, x * x]
  rows = [{key: x, weight: 1.5}].append({key: i, weight: 2.5})
  words = U64.wrap(x) | 0x8000000000000000
  (
    (x / 7 + x % (x - 1) + x * i + (x - i))
      + xs.set(1, x + 1).reverse().sum()
      + xs.get(x * 3 + i).ok_or(2)
      + rows.update(0, |row| {key: row.key + i, *row}).map(.key).sum()
      + size(cell(x + i))
      + words.to_nat() + (if x > 5 then 1 else 0)
  ) % (1 << 100) + (1 << 99)
)
main!(host) -> host.run!(|{args}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  "${List.range(n).fold(1 << 90, |x, i| step(i, x)) % 1000003}"
))"#;

#[test]
#[cfg(target_os = "linux")]
fn large_numbers_give_their_memory_back() {
    let folder = Folder::new("numbers");
    folder.write("main.fn", NUMBERS);
    let result = folder.run(&["build", "main.fn", "-o", "program"]);
    assert_eq!(result.0, 0, "{result:?}");
    // The stack reserves 128 MiB. A step that lost 40 bytes would need more.
    let result = Command::new("sh")
        .args(["-c", "ulimit -v 150000; exec ./program 500000"])
        .current_dir(&folder.0)
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
}

#[test]
#[cfg(target_os = "linux")]
fn lists_that_grow_in_turn_use_the_same_memory() {
    let folder = Folder::new("grow-in-turn");
    folder.write(
        "main.fn",
        r#"fill : (Nat, List(Nat)) -> List(Nat)
fill(count, items) if items.size() == count then items
fill(count, items) -> fill(count, items.append(items.size()))

main!(host) -> host.run!(|{args}| (
  rounds = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  "${List.range(rounds).fold(0, |sum, i| sum + fill(100000 + i, []).size())}"
))
"#,
    );
    let result = folder.run(&["build", "main.fn", "-o", "program"]);
    assert_eq!(result.0, 0, "{result:?}");
    // The stack reserves 128 MiB. A hundred lists of 1 MiB would need more.
    let result = Command::new("sh")
        .args(["-c", "ulimit -v 170000; exec ./program 100"])
        .current_dir(&folder.0)
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
}

#[test]
fn check_files_in_uncalled_functions() {
    let folder = Folder::new("unused-file");
    let source = r#"import faun.host {Files, IoError}

unused! : Files => Result(Nat, IoError)
unused!(files) -> (
  file = files.open!("a.txt")?
  Ok(0)
)

main!(h) -> h.exit!(0)
"#;
    let args = ["check", "main.fn"];
    folder.write("main.fn", source);
    let (status, _, message) = folder.run(&args);
    assert_eq!(status, 1);
    assert!(message.contains("still needs to be closed"), "{message}");
    folder.write(
        "main.fn",
        &source.replace("Ok(0)", "file.close!()?\n  Ok(0)"),
    );
    assert_eq!(folder.run(&args).0, 0);
}

#[test]
fn a_later_argument_can_return_before_the_call_takes_the_file() {
    let folder = Folder::new("file-argument");
    folder.write(
        "main.fn",
        r#"import faun.host {Files, InputFile, IoError}

close_both! : (InputFile, InputFile) => {}
close_both!(a, b) -> (
  _ = a.close!()
  _ = b.close!()
  {}
)

test! : Files => Result({}, IoError)
test!(files) -> Ok(close_both!(files.open!("one")?, files.open!("two")?))

main!(h) -> h.exit!(0)
"#,
    );
    let (status, _, message) = folder.run(&["check", "main.fn"]);
    assert_eq!(status, 1);
    assert!(message.contains("earlier file argument"), "{message}");
}

#[test]
fn dbg_writes_during_run_and_is_silent_in_the_executable() {
    let folder = Folder::new("debug");
    folder.write(
        "main.fn",
        include_str!("../../../src/cli/tests/warned/a_dbg_left_in.fn"),
    );
    let (status, out, err) = folder.run(&["run"]);
    assert_eq!((status, out.as_str()), (0, "8\n"));
    assert!(
        err.ends_with("[main.fn:5] \"started\" = \"started\"\n[main.fn:2] n * 2 = 8  (n = 4)\n"),
        "{err}"
    );
    let (status, _, warnings) = folder.run(&["build", "-o", "built"]);
    assert_eq!(status, 0);
    assert_eq!(
        warnings.matches("warning: this `dbg` is left in").count(),
        2
    );
    let result = Command::new(folder.0.join("built")).output().unwrap();
    assert_eq!(result.stdout, b"8\n");
    assert!(result.stderr.is_empty());
}

#[test]
fn dbg_needs_inspect_in_an_unused_definition() {
    let folder = Folder::new("debug-unused");
    folder.write(
        "main.fn",
        "Shape : [Dot, Box(Nat)]\nshow(n) -> dbg(Box(n))\nmain!(host) -> host.exit!(0)\n",
    );
    for command in ["check", "run", "build"] {
        let (status, _, err) = folder.run(&[command]);
        assert_eq!(status, 1, "{err}");
        assert!(err.contains("no member inspect"), "{err}");
    }
}

/// `faun test` wrote the text beside each file.
#[test]
fn failed_expectations_show_their_values() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/failures");
    for name in ["values", "types", "long", "no_inspect", "dbg"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tiny-core"))
            .current_dir(&folder)
            .args(["test", &format!("{name}.fn")])
            .output()
            .unwrap();
        let expected = fs::read_to_string(folder.join(name).with_extension("txt")).unwrap();
        assert_eq!(String::from_utf8(output.stderr).unwrap(), expected);
        assert_eq!((output.status.code(), output.stdout.len()), (Some(1), 0));
    }
}

#[test]
fn test_runs_each_file_of_a_package() {
    let folder = Folder::new("expectations");
    let main = "import halves {half}\n\nexpect half(6) == 3\n\nmain!(host) -> host.exit!(7)\n";
    folder.write("main.fn", main);
    let halves = "export {half}\n\nhalf : Nat -> Nat\nhalf(n) -> n / 2\n\nexpect half(7) == ";
    folder.write("halves.fn", &format!("{halves}3\n"));
    let passed = (0, "2 expectations pass\n".to_owned(), String::new());
    assert_eq!(folder.run(&["test"]), passed);

    folder.write("halves.fn", &format!("{halves}4\n"));
    let (status, _, drawn) = folder.run(&["test"]);
    assert_eq!(status, 1);
    assert!(
        drawn.ends_with(
            " halves.fn:6:1

expect half(7) == 4
       |       |
       3       False

error: 1 of 2 expectations fails
"
        ),
        "{drawn}"
    );
}

#[test]
fn test_names_the_expectation_that_stops_the_program() {
    let folder = Folder::new("stopped");
    let text = "first : List(Nat) -> Nat
first([]) -> first([]) + 1
first([x, *_]) -> x

expect first([1]) == 2

expect first([]) == 2

expect 1 == 2
";
    folder.write("main.fn", text);
    let (status, _, message) = folder.run(&["test"]);
    assert_eq!(status, 1);
    assert!(message.contains("expect first([1]) == 2\n       |          |\n"));
    let stopped = "error: this expectation stops the program\n --> main.fn:7:1\n";
    assert!(message.contains(stopped), "{message}");
}

/// A call that gives `Map.empty` no type for its keys can't show it.
#[test]
fn a_failure_without_values_says_why() {
    let folder = Folder::new("unexplained");
    let text = "expect Map.empty.fold(7, |n, _, _| n) == 8\n\nexpect 1 + 1 == 3\n";
    folder.write("main.fn", text);
    let (status, _, message) = folder.run(&["test"]);
    assert_eq!(status, 1);
    assert!(message.contains("       2   False\n"), "{message}");
    assert!(message.contains("so no values are shown"), "{message}");
}
