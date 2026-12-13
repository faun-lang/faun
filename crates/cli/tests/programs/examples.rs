//! The example programs, run on the reference interpreter with the input
//! each is written for.

use crate::support;
use crate::support::{Checked, Exited, Ran};

use std::path::{Path, PathBuf};

fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

#[test]
fn advent_2015_day_one_examples() {
    let cases: &[(&str, &str)] = &[
        ("(())", "Ok({part1: 0, part2: 0})\n"),
        ("(()(()(", "Ok({part1: 3, part2: 0})\n"),
        (")", "Ok({part1: -1, part2: 1})\n"),
        ("()())", "Ok({part1: -1, part2: 5})\n"),
        ("))(((((", "Ok({part1: 3, part2: 1})\n"),
    ];
    for (input, expected) in cases {
        let Exited { status, written } =
            support::run_file(&example("aoc/201501.fn"), input.as_bytes());
        assert_eq!((status, written.as_str()), (0, *expected), "{input}");
    }
}

#[test]
fn word_squares_print_by_line() {
    let words = "ghijklmno\nabcdefghi\ndefxyzjkl\ndefxyzzzz\n";
    assert_eq!(
        support::run_file(&example("squares.fn"), words.as_bytes()),
        Exited {
            status: 0,
            written: "abcdefghi,defxyzjkl,ghijklmno\n".to_owned()
        }
    );
}

#[test]
fn word_squares_skip_short_words() {
    assert_eq!(
        support::run_file(&example("squares.fn"), b"a\n"),
        Exited {
            status: 0,
            written: String::new()
        }
    );
}

#[test]
fn word_break_uses_utf8_suffixes() {
    let Checked { failed, count } =
        support::test_file(&example("libraries/trie/examples/segment.fn"));
    assert!(failed.is_empty(), "{failed:?}");
    assert!(count >= 5, "all word-break cases should run");
}

#[test]
fn minimal_hello_prints_hello() {
    assert_eq!(
        support::run_file(&example("minimal-hello.fn"), b""),
        Exited {
            status: 0,
            written: "Hello, world!".to_owned()
        }
    );
}

#[test]
fn streams_return_count_or_error() {
    let package = support::Package::new(
        "streams",
        "import std.host {Host, IoError}

         main! : Host => []
         main!(host) -> (
           read = host.stdin.read_to_str!()
           text = read.ok_or(\"unreadable\")
           wrote = host.stdout.write_all!(text.to_utf8())
           host.exit!(U8.of_nat(status(wrote)))
         )

         status : Result(Nat, IoError) -> Nat
         status(Ok(n)) -> n % 100
         status(Err(BrokenPipe)) -> 101
         status(Err(NoSpace)) -> 102
         status(Err(_)) -> 103",
    );
    let long = "ab".repeat(700);
    assert_eq!(
        support::run_file(&package.entry(), long.as_bytes()),
        Exited {
            status: 1400 % 100,
            written: long.clone()
        }
    );
    // These bytes are not UTF-8, so the program cannot read them as text.
    assert_eq!(
        support::run_file(&package.entry(), &[0x66, 0xC0, 0x80]),
        Exited {
            status: 10,
            written: "unreadable".to_owned()
        }
    );
    // 32 and 28 are Linux's EPIPE and ENOSPC, as the host module reads them.
    for (errno, status) in [(32, 101), (28, 102), (5, 103)] {
        assert_eq!(
            support::run_with_failing_writes(&package.entry(), b"x", Some(errno)).status,
            status
        );
    }
}

#[test]
fn helper_takes_stream_or_fake() {
    let package = support::Package::new(
        "fake-stream",
        "Marked : [Marked(Host, Nat)].(
           write_all! : (Marked, List(U8)) => Result(Nat, [Full])
           write_all!(Marked(_, room), bytes) if bytes.len() > room then Err(Full)
           write_all!(Marked(host, _), bytes) -> (
             text = Str.from_utf8(bytes).ok_or(\"\")
             printed = host.print!(\"<${text}>\")
             Ok(bytes.len())
           )
         )

         say!(out, text) -> out.write_all!(text.to_utf8())

         shout! : (o, Str) => Result(Nat, e) where
           o.write_all! : (o, List(U8)) => Result(Nat, e)
         shout!(out, text) -> out.write_all!(\"${text}!\".to_utf8())

         main! : Host => []
         main!(host) -> (
           a = say!(host.stdout, \"a\")
           b = say!(Marked(host, 9), \"b\")
           c = shout!(host.stdout, \"c\")
           d = shout!(Marked(host, 9), \"d\")
           full = say!(Marked(host, 1), \"too long\")
           host.exit!(if full == Err(Full) & a == Ok(1) & d == Ok(2) then 0 else 1)
         )",
    );
    assert_eq!(
        support::run_file(&package.entry(), b""),
        Exited {
            status: 0,
            written: "a<b>c!<d!>".to_owned()
        }
    );
}

/// The status is 0 whichever variant of the `Result` the program returns.
#[test]
fn runners_print_result() {
    let constant_app = support::Package::new(
        "run",
        "import std.host {Host}

         answer : {args: List(List(U8)), *} -> Nat
         answer(_) -> 42

         main! : Host => []
         main!(host) -> host.run!(answer)",
    );
    assert_eq!(
        support::run_file(&constant_app.entry(), b""),
        Exited {
            status: 0,
            written: "42\n".to_owned()
        }
    );

    let checking = support::Package::new(
        "run-stdin",
        "import std.host {Host}

         check : {stdin: List(U8), *} -> Result(Nat, Str)
         check({stdin, *}) if stdin.len() > 3 then Err(\"too long\")
         check({stdin, *}) -> Ok(stdin.len())

         main! : Host => []
         main!(host) -> host.run_stdin!(check)",
    );
    assert_eq!(
        support::run_file(&checking.entry(), b"ab"),
        Exited {
            status: 0,
            written: "Ok(2)\n".to_owned()
        }
    );
    assert_eq!(
        support::run_file(&checking.entry(), b"abcd"),
        Exited {
            status: 0,
            written: "Err(\"too long\")\n".to_owned()
        }
    );
}

#[test]
fn effect_line_continues() {
    let package = support::Package::new(
        "statements",
        "main! : Host => []
         main!(host) -> (
           host.println!(\"Hello, world!\")
           name = \"Faun\"
           host.print!(\"Hi, \")
           greet!(host, name)
           host.exit!(3)
         )

         greet! : (Host, Str) => {}
         greet!(host, name) -> (
           host.println!(name)
           {}
         )",
    );
    assert_eq!(
        support::run_file(&package.entry(), b""),
        Exited {
            status: 3,
            written: "Hello, world!\nHi, Faun\n".to_owned()
        }
    );
}

#[test]
fn forwarded_failure_continues() {
    let package = support::Package::new(
        "passed-on",
        "import std.host {WriteError}

         main! : Host => []
         main!(host) -> (
           _ = greet!(host)
           host.exit!(3)
         )

         greet! : Host => Result({}, WriteError)
         greet!(host) -> (
           host.print!(\"Hi, \")?
           host.println!(\"Faun\")?
           Ok({})
         )",
    );
    assert_eq!(
        support::run_file(&package.entry(), b""),
        Exited {
            status: 3,
            written: "Hi, Faun\n".to_owned()
        }
    );
}

/// The reference interpreter has no arguments to read, so this test runs
/// the program on the machine.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn runners_pass_arguments() {
    let run = |package: &support::Package, args: &[&str]| run(package, args, "");
    let counting = support::Package::new(
        "run-args",
        "count : {args: List(List(U8))} -> Nat
         count({args}) -> args.len()

         main!(host) -> host.run!(count)",
    );
    assert_eq!(
        run(&counting, &["a", "b"]),
        Answered {
            status: Some(0),
            written: "3\n".to_owned()
        }
    );

    let second = support::Package::new(
        "run-result-args",
        "second : {args: List(List(U8))} -> Result(Str, [OutOfBounds, InvalidUtf8])
         second({args}) -> Str.from_utf8(args.get(1)?)

         main!(host) -> host.run!(second)",
    );
    assert_eq!(
        run(&second, &["hello"]),
        Answered {
            status: Some(0),
            written: "Ok(\"hello\")\n".to_owned()
        }
    );
    assert_eq!(
        run(&second, &[]),
        Answered {
            status: Some(0),
            written: "Err(OutOfBounds)\n".to_owned()
        }
    );
}

#[derive(Debug, PartialEq, Eq)]
struct Answered {
    status: Option<i32>,
    written: String,
}

fn run(package: &support::Package, args: &[&str], input: &str) -> Answered {
    let Ran {
        status,
        stdout: written,
        ..
    } = support::faun(&["run"], &package.entry(), args, input.as_bytes());
    Answered { status, written }
}

/// Nothing rejects the loop, so the build succeeds.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn diverging_call_hangs() {
    let package = support::Package::new(
        "hang",
        "spin : Nat -> Nat
         spin(n) -> spin(n)

         main!(host) -> (
           host.println!(\"before\")
           host.println!(spin(3).to_str())
           host.exit!(0)
         )",
    );
    let binary = package.entry().with_file_name("hang");
    let built = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("build")
        .arg(format!("--output={}", binary.display()))
        .arg(package.entry())
        .status()
        .unwrap();
    assert!(built.success());
    let mut child = std::process::Command::new(&binary)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
    std::io::BufRead::read_line(&mut stdout, &mut line).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(200));
    let running = child.try_wait().unwrap().is_none();
    child.kill().unwrap();
    child.wait().unwrap();
    assert_eq!(line, "before\n");
    assert!(running, "the program exited rather than hanging");
}

/// The 6502 passes arguments past the fourth in a cell its caller creates,
/// and the call ends the caller, so nothing may be released after it.
#[test]
fn diverging_five_argument_call() {
    let package = support::Package::new(
        "never-five",
        "count! : (Host, U16, U16, U16, U16, U16) => []
         count!(host, a, b, c, d, e) -> (
           read = host.stdin.read!(4)
           read is Ok(chunk) else return host.exit!(1)
           if chunk is Data(bytes) then count!(host, b, c, d, e, a + U16.of_nat(bytes.len()))
           else (
             host.println!((a.to_nat() + b.to_nat() + c.to_nat() + d.to_nat() + e.to_nat()).to_str())
             host.exit!(0)
           )
         )

         main! : Host => []
         main!(host) -> count!(host, 1, 2, 3, 4, 5)",
    );
    for target in support::MACHINES {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = run_on(target, &package.entry(), b"hello world\n");
        assert_eq!(
            (status, written.as_str()),
            (Some(0), "27\n"),
            "{target}: {said}"
        );
    }
}

/// The 6502 once computed the arm's result into one byte of the `if`'s
/// place and left the byte above unchanged, so `223` printed as `65503`.
#[test]
fn arm_byte_prints_unchanged() {
    let package = support::Package::new(
        "arm-byte",
        "main! : Host => []
         main!(host) -> (
           n = host.args.len() * 4030 + 1
           bits = U64.of_nat(n % 512).shift_left(n % 32)
           kept = if n % 32 < 23 then bits else bits.shift_right(32)
           host.println!(kept.to_nat().to_str())
           host.exit!(0)
         )",
    );
    for target in support::MACHINES {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = run_on(target, &package.entry(), b"");
        assert_eq!(
            (status, written.as_str()),
            (Some(0), "223\n"),
            "{target}: {said}"
        );
    }
}

/// Counts run from 0 to 70, past every word's width, where a word shifts
/// to 0. Each type is its own program, so the 6502's image contains one
/// type's shifts.
#[test]
fn shift_operators_match_methods() {
    for (name, width, expected) in [
        ("Nat", 64, "0 0 2 1 18446744073709551616 0\n"),
        ("U8", 8, "0 0 2 1 0 0\n"),
        ("U16", 16, "0 0 2 1 0 0\n"),
        ("U32", 32, "0 0 2 1 0 0\n"),
        ("U64", 64, "0 0 2 1 0 0\n"),
    ] {
        let package =
            support::Package::new(&format!("shift-{name}"), &write_shift_program(name, width));
        for target in support::MACHINES {
            let Ran {
                status,
                stdout: written,
                stderr: said,
            } = run_on(target, &package.entry(), b"");
            assert_eq!(
                (status, written.as_str()),
                (Some(0), expected),
                "{name} on {target}: {said}"
            );
        }
    }
}

fn write_shift_program(name: &str, width: u32) -> String {
    let of = |nat: &str| match name {
        "Nat" => nat.to_owned(),
        _ => format!("{name}.of_nat({nat} % {})", 1_u128 << width),
    };
    format!(
        "differ : (Nat, Nat) -> Nat
         differ(x, n) -> if n > 70 then 0 else (
           w = {x}
           same = w << n == w.shift_left(n) & w >> n == w.shift_right(n)
           (if same then 0 else 1) + differ(x, n + 1)
         )

         nat : {name} -> Nat
         nat(w) -> {nat}

         main! : Host => []
         main!(host) -> (
           x = host.args.len() * 0x8421842184218421
           w = {one}
           top = w << {last}
           host.println!([
             differ(x, 0),
             differ(x * x + 7, 0),
             nat(w << 1),
             nat(top >> {last}),
             nat(w << {width}),
             nat(top >> {width}),
           ].map(|n| n.to_str()).join(\" \"))
           host.exit!(0)
         )",
        x = of("x"),
        one = of("host.args.len()"),
        last = width - 1,
        nat = if name == "Nat" { "w" } else { "w.to_nat()" },
    )
}

/// Both sorts leave ties in the order given, so they agree.
#[test]
fn records_sort_by_key_or_cmp() {
    let package = support::Package::new(
        "record-sort",
        "Item : {id: Nat, score: Nat}.(
           cmp : (Item, Item) -> Order
           cmp(Item(a), Item(b)) -> a.score.cmp(b.score).or(a.id.cmp(b.id))
         )

         items : Nat -> List({id: Nat, score: Nat})
         items(n) -> List.range(n).map(|i| {id: i, score: i * 7 % 5})

         main! : Host => []
         main!(host) -> (
           n = 8 + host.args.len()
           keyed = items(n).sort_on(|r| r.score).map(|r| r.id)
           written = items(n).map(|r| Item(r)).sort().map(|Item(r)| r.id)
           host.println!(\"${keyed} ${written == keyed}\")
           host.exit!(0)
         )",
    );
    for target in support::MACHINES {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = run_on(target, &package.entry(), b"");
        assert_eq!(
            (status, written.as_str()),
            (Some(0), "[0, 5, 3, 8, 1, 6, 4, 2, 7] True\n"),
            "{target}: {said}"
        );
    }
}

fn run_on(target: &str, entry: &Path, input: &[u8]) -> Ran {
    support::faun(&["run", "--target", target], entry, &[], input)
}

/// The stack is limited to eight megabytes, as a shell usually starts it,
/// so the call runs out of room wherever this runs.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn reports_stack_overflow() {
    let package = support::Package::new(
        "deep",
        "import std {Succ}

         again : Nat -> Nat
         again(0) -> 0
         again(Succ(n)) -> again(n) * 3 % 7 + 1

         main!(host) -> (
           host.println!(again(10000000 + host.args.len()).to_str())
           host.exit!(0)
         )",
    );
    let output = std::process::Command::new("sh")
        .arg("-c")
        .arg("ulimit -s 8192 && exec \"$0\" run \"$1\"")
        .arg(env!("CARGO_BIN_EXE_faun"))
        .arg(package.entry())
        .output()
        .unwrap();
    assert_eq!(String::from_utf8(output.stdout).unwrap(), "");
    assert_eq!(
        String::from_utf8(output.stderr).unwrap(),
        "stack overflow\n"
    );
    assert_eq!(output.status.code(), Some(3));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const WAITS: &str = "waits : {args: List(List(U8)), stdin: List(U8)} -> Nat
    waits(input) -> input.stdin.len()

    main!(host) -> host.run_stdin!(waits)";

/// `faun run` exits with 128 plus the signal's number, as a shell does. No
/// Faun program can raise a signal, so this one waits on standard input,
/// which is held open, until the test kills it.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn reports_signal_exit() {
    use std::time::{Duration, Instant};

    let package = support::Package::new("signalled", WAITS);
    let entry = package.entry();
    let package_name = entry.parent().unwrap().file_name().unwrap();
    let package_name = package_name.to_str().unwrap().to_owned();
    let mut faun = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(package.entry())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_mins(1);
    let started = poll_until(deadline, || {
        find_running_program(faun.id(), &package_name).map_or_else(
            || faun.try_wait().unwrap().map(Err),
            |program| Some(Ok(program)),
        )
    });
    let Some(Ok(program)) = started else {
        faun.kill().ok();
        let output = faun.wait_with_output().unwrap();
        panic!("the program never ran: {output:?}");
    };
    let killed = std::process::Command::new("sh")
        .args(["-c", "kill -KILL \"$0\"", &program.to_string()])
        .status();
    assert!(killed.unwrap().success());
    let Some(status) = poll_until(deadline, || faun.try_wait().unwrap()) else {
        faun.kill().ok();
        panic!("`faun run` went on after its program was killed");
    };
    let output = faun.wait_with_output().unwrap();
    assert_eq!(
        String::from_utf8(output.stderr).unwrap(),
        "signal 9 stopped the program\n"
    );
    assert_eq!(status.code(), Some(128 + 9));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn poll_until<T>(deadline: std::time::Instant, mut poll: impl FnMut() -> Option<T>) -> Option<T> {
    while std::time::Instant::now() < deadline {
        if let Some(value) = poll() {
            return Some(value);
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    None
}

/// A child counts only once its first argument is the image `faun` wrote,
/// named after the package, so `faun` about to become the program is not
/// taken for it.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn find_running_program(faun: u32, package: &str) -> Option<u32> {
    let image = format!("faun-run-{faun}/{package}");
    for entry in std::fs::read_dir("/proc").ok()? {
        let Ok(entry) = entry else {
            continue;
        };
        let Some(pid) = entry
            .file_name()
            .to_str()
            .and_then(|name| name.parse().ok())
        else {
            continue;
        };
        // A process may end while it is read; it is then skipped.
        let Ok(stat) = std::fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        // The parent is the second field after the name. The name ends at
        // the last `)`, since a name may contain one.
        let after_name = stat.rsplit_once(')').map_or("", |(_, rest)| rest);
        let parent = after_name.split_whitespace().nth(1);
        if parent != Some(faun.to_string().as_str()) {
            continue;
        }
        let Ok(command) = std::fs::read(entry.path().join("cmdline")) else {
            continue;
        };
        let first = command.split(|&byte| byte == 0).next().unwrap_or_default();
        if String::from_utf8_lossy(first).ends_with(&image) {
            return Some(pid);
        }
    }
    None
}

#[test]
fn stdin_runner_passes_input() {
    let both = support::Package::new(
        "run-input",
        "both : {args: List(List(U8)), stdin: List(U8)} -> Str
         both({args, stdin}) -> (
           text = Str.from_utf8(stdin).ok_or(\"\")
           \"${args.len()} ${text}\"
         )

         main!(host) -> host.run_stdin!(both)",
    );
    assert_eq!(
        run(&both, &["a"], "in"),
        Answered {
            status: Some(0),
            written: "2 in\n".to_owned()
        }
    );
    let named = support::Package::new(
        "run-result-input",
        "named : {args: List(List(U8)), stdin: List(U8)} -> Result(Str, [OutOfBounds, InvalidUtf8])
         named({args, stdin}) -> (
           name = Str.from_utf8(args.get(1)?)?
           text = Str.from_utf8(stdin).ok_or(\"\")
           Ok(\"${name}: ${text}\")
         )

         main!(host) -> host.run_stdin!(named)",
    );
    assert_eq!(
        run(&named, &["x"], "y"),
        Answered {
            status: Some(0),
            written: "Ok(\"x: y\")\n".to_owned()
        }
    );
    assert_eq!(
        run(&named, &[], "y"),
        Answered {
            status: Some(0),
            written: "Err(OutOfBounds)\n".to_owned()
        }
    );
}

#[test]
fn ported_programs_pass() {
    let mut files = Vec::new();
    let probes = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../eval/probes");
    let mut pending = vec![example("aoc"), example("libraries"), probes];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "fn")
                && !is_inner_module(&path)
            {
                files.push(path);
            }
        }
    }
    files.sort();
    assert!(files.len() >= 40, "{files:?}");
    // Each file is its own program, and together they are most of the
    // suite's time: run on one thread, the slowest waits on all the rest.
    std::thread::scope(|scope| {
        let runs: Vec<_> = files
            .iter()
            .map(|file| (file, scope.spawn(|| support::test_file(file))))
            .collect();
        for (file, run) in runs {
            let Checked { failed, .. } = run
                .join()
                .unwrap_or_else(|_| panic!("{} panicked", file.display()));
            assert_eq!(failed, Vec::<String>::new(), "{}", file.display());
        }
    });
}

/// An inner module resolves its imports from its library's root,
/// `src/<library>.fn`, so it is no package by itself.
fn is_inner_module(path: &Path) -> bool {
    let Some(src) = path.parent() else {
        return false;
    };
    if src.file_name().is_none_or(|name| name != "src") {
        return false;
    }
    let library = src.parent().and_then(Path::file_name);
    library != path.file_stem()
}

#[test]
fn syntax_examples_pass() {
    let Checked { failed, count } = support::test_file(&example("syntax/main.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 182);
}

/// These run as `faun test` does, since their floats are the machine's own.
///
/// The unsigned copy infers every type the signed one writes.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn nbody_examples_pass() {
    for path in ["benchmarks-game/n-body/main.fn", "nbody-untyped/main.fn"] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("test")
            .arg(example(path))
            .output()
            .unwrap();
        let said = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{path}: {said}");
        assert_eq!(said, "3 expectations pass\n", "{path}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn spectralnorm_passes() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("test")
        .arg(example("benchmarks-game/spectral-norm/main.fn"))
        .output()
        .unwrap();
    let said = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{said}");
    assert_eq!(said, "3 expectations pass\n");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
// At n = 1280 the second record fills exactly one 64-line block.
// Exercise a partial final line and continuation into a second write.
fn check_fasta_line_breaks(image: &Path) {
    for n in [0_usize, 1279, 1280, 1281] {
        let output = std::process::Command::new(image)
            .arg(n.to_string())
            .output()
            .unwrap();
        assert!(output.status.success() && output.stderr.is_empty());
        let text = std::str::from_utf8(&output.stdout).unwrap();
        assert!(text.ends_with('\n'));
        let mut lines = text.lines();
        for (header, length) in [
            (">ONE Homo sapiens alu", 2 * n),
            (">TWO IUB ambiguity codes", 3 * n),
            (">THREE Homo sapiens frequency", 5 * n),
        ] {
            assert_eq!(lines.next(), Some(header));
            for start in (0..length).step_by(60) {
                assert_eq!(lines.next().unwrap().len(), 60.min(length - start));
            }
        }
        assert_eq!(lines.next(), None);
    }
}

// The widths cover the first escaping iterate and every possible width of
// the trailing byte.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn check_mandelbrot_rows(image: &Path) {
    for n in [0_u16, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 57, 101] {
        let mut expected = format!("P4\n{n} {n}\n").into_bytes();
        for y in 0..n {
            let ci = 2.0 * f64::from(y) / f64::from(n) - 1.0;
            let mut row = vec![0; usize::from(n.div_ceil(8))];
            for x in 0..n {
                let cr = 2.0 * f64::from(x) / f64::from(n) - 1.5;
                let (mut re, mut im) = (0.0, 0.0);
                let escaped = (0..50).any(|_| {
                    let rr = re * re;
                    let ii = im * im;
                    let next_im = 2.0 * re * im;
                    (re, im) = (rr - ii + cr, next_im + ci);
                    let magnitude_squared = (re * re, im * im);
                    magnitude_squared.0 + magnitude_squared.1 > 4.0
                });
                if !escaped {
                    row[usize::from(x / 8)] |= 0x80 >> (x % 8);
                }
            }
            expected.extend(row);
        }
        let output = std::process::Command::new(image)
            .arg(n.to_string())
            .output()
            .unwrap();
        assert!(output.status.success() && output.stderr.is_empty());
        assert_eq!(output.stdout, expected, "Mandelbrot at width {n}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn benchmarks_game_expectations_hold() {
    for name in [
        "binary-trees",
        "fannkuch-redux",
        "fasta",
        "k-nucleotide",
        "mandelbrot",
        "n-body",
        "pidigits",
        "spectral-norm",
    ] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("test")
            .arg(example("benchmarks-game").join(name).join("main.fn"))
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{name}: {report}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn benchmarks_game_output_matches() {
    let game = example("benchmarks-game");
    let built = std::env::temp_dir().join(format!("faun-game-{}", std::process::id()));
    std::fs::create_dir_all(&built).unwrap();
    for (name, size) in [
        ("binary-trees", "10"),
        ("fannkuch-redux", "7"),
        ("fasta", "1000"),
        ("k-nucleotide", "1000"),
        ("mandelbrot", "200"),
        ("n-body", "1000"),
        ("pidigits", "27"),
        ("spectral-norm", "100"),
    ] {
        let image = built.join(name);
        let status = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("build")
            .arg(format!("--output={}", image.display()))
            .arg(game.join(name).join("main.fn"))
            .status()
            .unwrap();
        assert!(status.success(), "{name} builds");
        match name {
            "fasta" => check_fasta_line_breaks(&image),
            "mandelbrot" => check_mandelbrot_rows(&image),
            _ => {}
        }
        let mut run = std::process::Command::new(&image);
        if name == "k-nucleotide" {
            let fasta = std::fs::File::open(game.join("fasta/1000.out")).unwrap();
            run.stdin(fasta);
        } else {
            run.arg(size);
        }
        let output = run.output().unwrap();
        let expected = std::fs::read(game.join(name).join(format!("{size}.out"))).unwrap();
        assert!(output.stdout == expected, "{name} at {size}");
    }
    std::fs::remove_dir_all(&built).unwrap();
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn newton_finds_sqrt_two() {
    let Checked { failed, count } = support::test_file(&example("newton.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 3);

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(example("newton.fn"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "Ok(1.4142135623730951)\n"
    );
}

#[test]
fn quicksort_sorts_numbers_and_strings() {
    let Checked { failed, count } = support::test_file(&example("quicksort.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 2);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn sat_solver_colours_australia() {
    let Checked { failed, count } = support::test_file(&example("sat.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 7);

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(example("sat.fn"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "WA  Red\nNT  Green\nSA  Blue\nQ   Red\nNSW Green\nV   Red\nT   Red\n"
    );
}

/// A timing measures only a program whose expectations pass.
#[test]
fn benchmark_programs_pass() {
    for name in ["bench/grep.fn", "bench/sat.fn"] {
        let Checked { failed, count } = support::test_file(&example(name));
        assert_eq!(failed, Vec::<String>::new(), "{name}");
        assert_eq!(count, 1, "{name}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn regex_matches_by_derivatives() {
    let Checked { failed, count } = support::test_file(&example("regex.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 6);

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .args([
            "run",
            example("regex.fn").to_str().unwrap(),
            "a(b|c)*d",
            "ad",
            "abcbd",
            "abx",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "yes  ad\nyes  abcbd\nno   abx\n"
    );
}

#[test]
fn components_group_reachable() {
    let Checked { failed, count } = support::test_file(&example("components.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 3);
}

/// The standings are the ones Ori's README shows for seed 42 over a hundred
/// rounds.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn rps_arena_matches_ori() {
    let Checked { failed, count } = support::test_file(&example("rps-arena/main.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 18);

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(example("rps-arena/main.fn"))
        .args(["--", "42", "100"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "seed 42, 100 rounds per match\n\
         bot            wins  draws losses\n\
         beat_last       210    133     57\n\
         freq            192     68    140\n\
         random          125    135    140\n\
         rotate           98    205     97\n\
         always_rock      68     73    259\n"
    );
}

#[test]
fn open_returns_error_kind() {
    let package = support::Package::new(
        "files",
        "import std.host {Files, File, IoError, Mode.*}

         main! : Host => []
         main!(host) -> (
           status = met!(host.files)
           host.exit!(U8.of_nat(status))
         )

         met! : Files => Nat
         met!(files) -> (
           missing = files.open!(\"missing.txt\", Read)
           again = files.open!(\"here.txt\", CreateNew)
           above = files.open!(\"../above.txt\", Read)
           kept = files.open!(\"here.txt\", Append)
           said!(missing, again, above, kept)
         )

         said! : (Result(File, IoError), Result(File, IoError), Result(File, IoError), Result(File, IoError)) => Nat
         said!(Err(NotFound), Err(AlreadyExists), Err(Escapes), Ok(file)) -> (
           wrote = file.write_all!(\"!\".to_utf8())
           closed = file.close!()
           0
         )
         said!(missing, again, above, kept) -> (
           a = close_any!(missing)
           b = close_any!(again)
           c = close_any!(above)
           d = close_any!(kept)
           1
         )

         close_any! : Result(File, IoError) => Nat
         close_any!(Ok(file)) -> (
           closed = file.close!()
           0
         )
         close_any!(Err(_)) -> 0",
    );
    let files = [("here.txt".to_owned(), b"there".to_vec())].into();
    let ran = support::run_with_files(&package.entry(), files);
    assert_eq!(ran.status, 0);
    assert_eq!(ran.files["here.txt"], b"there!");
}

/// Linux returns 100000 bytes in more than one draw.
///
/// The 6502 has no generator, so a program asking for one is rejected there.
#[test]
fn entropy_draws_exact_count() {
    let package = support::Package::new(
        "entropy",
        "import std.host {EntropyError}

         main! : Host => []
         main!(host) -> (
           none = host.entropy.bytes!(0)
           a = host.entropy.bytes!(32)
           b = host.entropy.bytes!(32)
           big = host.entropy.bytes!(100000)
           printed = host.println!(\"${a}\")
           host.exit!(checked(none, a, b, big))
         )

         checked : (Result(List(U8), EntropyError), Result(List(U8), EntropyError), Result(List(U8), EntropyError), Result(List(U8), EntropyError)) -> U8
         checked(Ok([]), Ok(a), Ok(b), Ok(big)) if a.len() == 32 & b.len() == 32 & big.len() == 100000 & a != b then 0
         checked(_, _, _, _) -> 1",
    );
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let run = || support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        let Ran {
            status: first,
            stdout: drawn,
            stderr: error,
        } = run();
        assert_eq!(first, Some(0), "{target}: {error}");
        let Ran {
            status: second,
            stdout: again,
            stderr: error,
        } = run();
        assert_eq!(second, Some(0), "{target}: {error}");
        assert_ne!(drawn, again, "{target}: two runs drew the same bytes");
    }
    let built = build_for_6502(&package);
    let error = built.stderr;
    assert_ne!(built.status, Some(0));
    assert!(
        error.contains("`std.host` does not export `EntropyError`"),
        "{error}"
    );
}

fn build_for_6502(package: &support::Package) -> Ran {
    support::faun(
        &["build", "--target", "mos6502-sim65"],
        &package.entry(),
        &[],
        b"",
    )
}

#[test]
fn entropy_seeds_differ() {
    let deal = example("libraries/random/examples/deal.fn");
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let run = || support::faun(&["run", "--target", target], &deal, &[], b"");
        let Ran {
            status,
            stdout: first,
            stderr: error,
        } = run();
        assert_eq!(status, Some(0), "{target}: {error}");
        let mut cards: Vec<u32> = first
            .split_whitespace()
            .map(|card| card.parse().unwrap())
            .collect();
        cards.sort_unstable();
        assert_eq!(cards, (0..52).collect::<Vec<_>>(), "{target}: {first}");
        let Ran {
            status,
            stdout: second,
            stderr: error,
        } = run();
        assert_eq!(status, Some(0), "{target}: {error}");
        assert_ne!(first, second, "{target}: two runs dealt alike");
    }
}

/// The 6502 has no clock, so a program reading one is rejected there.
#[test]
fn monotonic_clock_never_decreases() {
    let package = support::Package::new(
        "monotonic",
        "import std.host {Host, Monotonic}

         main! : Host => []
         main!(host) -> (
           first = host.monotonic.now!()
           second = host.monotonic.now!()
           third = host.monotonic.now!()
           ordered = first <= second & second <= third
           measured = second.since(first) >= Duration.zero & first.since(third) <= Duration.zero
           printed = host.println!(\"${third.since(first)}\")
           host.exit!((ordered & measured).select(0, 1))
         )",
    );
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: printed,
            stderr: error,
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
        assert!(
            ["ns\n", "µs\n", "ms\n", "s\n"]
                .iter()
                .any(|unit| printed.ends_with(unit)),
            "{target}: {printed}"
        );
    }
    let built = build_for_6502(&package);
    let error = built.stderr;
    assert_ne!(built.status, Some(0));
    assert!(
        error.contains("`std.host` does not export `Monotonic`"),
        "{error}"
    );
}

/// The 6502 has no clock, so a program reading one is rejected there.
#[test]
fn wall_clock_returns_time() {
    let package = support::Package::new(
        "wall_clock",
        "import std.host {Host, WallClock}

         main! : Host => []
         main!(host) -> (
           now = host.wall_clock.now!()
           printed = host.println!(\"${now.unix_secs()} ${now}\")
           host.exit!(0)
         )",
    );
    let seconds = || {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("after the epoch")
            .as_secs()
    };
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let before = seconds();
        let Ran {
            status,
            stdout: printed,
            stderr: error,
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        let after = seconds();
        assert_eq!(status, Some(0), "{target}: {error}");
        let (read, written) = printed.trim_end().split_once(' ').expect("two fields");
        let read: u64 = read.parse().expect("whole seconds");
        assert!((before..=after).contains(&read), "{target}: {printed}");
        assert!(
            written.len() >= 20 && written.ends_with('Z') && written.as_bytes()[10] == b'T',
            "{target}: {printed}"
        );
    }
    let built = build_for_6502(&package);
    let error = built.stderr;
    assert_ne!(built.status, Some(0));
    assert!(
        error.contains("`std.host` does not export `WallClock`"),
        "{error}"
    );
}

/// Nothing says how late a sleep may wake, so nothing here asks.
#[test]
fn sleep_never_wakes_early() {
    let package = support::Package::new(
        "sleep",
        "import std.host {Host, Monotonic}

         main! : Host => []
         main!(host) -> (
           clock = host.monotonic
           start = clock.now!()
           slept = clock.sleep!(Duration.of_millis(20))
           after = clock.now!()
           deadline = after.plus(Duration.of_millis(10))
           until = clock.sleep_until!(deadline)
           done = clock.now!()
           past = clock.sleep_until!(start)
           negative = clock.sleep!(Duration.of_secs(-1))
           long_enough = after.since(start) >= Duration.of_millis(20)
           on_time = done >= deadline
           host.exit!((long_enough & on_time).select(0, 1))
         )",
    );
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stderr: error,
            ..
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
    }
}

#[test]
fn effect_calls_callback_in_order() {
    let package = support::Package::new(
        "callbacks",
        "import std.host {Stdout}

         shout! : (Stdout, Str) => {}
         shout!(out, word) -> (
           wrote = out.write_all!(\"${word}!\\n\".to_utf8())
           {}
         )

         twice! : (Stdout, Str, (Stdout, Str) => {}) => {}
         twice!(out, word, visit!) -> (
           first = visit!(out, word)
           second = [word].each!(|again| visit!(out, again))
           {}
         )

         main! : Host => []
         main!(host) -> (
           walked = [\"one\", \"two\"].each!(|word| shout!(host.stdout, word))
           again = twice!(host.stdout, \"three\", shout!)
           host.exit!(0)
         )",
    );
    for target in support::MACHINES {
        let Ran {
            status,
            stdout: printed,
            stderr: error,
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
        assert_eq!(printed, "one!\ntwo!\nthree!\nthree!\n", "{target}");
    }
}

/// An empty list left by dropping too many must start inside its buffer, as
/// a push writes before where it starts.
#[test]
fn push_after_dropping_past_end() {
    let package = support::Package::new(
        "drop-past-end",
        "main! : Host => []
         main!(host) -> (
           n = host.args.len()
           left = [n].drop(300).drop(100)
           pushed = [n + 4, n + 5, *left]
           host.println!(\"${pushed.fold(0, |total, x| total * 100 + x) - n * 101}\")
           host.exit!(0)
         )",
    );
    for target in support::MACHINES {
        let Ran {
            status,
            stdout: printed,
            stderr: error,
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
        assert_eq!(printed, "405\n", "{target}");
    }
}

/// A known divisor becomes a multiplication, and equality asked through an
/// order becomes equality alone.
#[test]
fn constant_division_and_equality() {
    let package = support::Package::new(
        "constant-division",
        "whole : Nat -> Bool
         whole(n) -> n / 3 * 3 + n % 3 == n & n % 3 < 3
           & n / 7 * 7 + n % 7 == n & n % 7 < 7
           & n / 10 * 10 + n % 10 == n & n % 10 < 10
           & n / 27 * 27 + n % 27 == n & n % 27 < 27

         bytes : List(U8)
         bytes = ['a', 'b', 'c', 'b']

         main! : Host => []
         main!(host) -> (
           count = host.args.len() * 300
           small = List.range(count).all(|n| whole(n % 300))
           large = List.range(count).all(|n| whole(n * 1000003))
           same = List.range(count).count(|n| bytes.get(n % 5) == Ok('b'))
           different = List.range(count).count(|n| bytes.get(n % 5) != Ok('b'))
           host.println!(\"${small} ${large} ${same / host.args.len()} ${different / host.args.len()}\")
           host.exit!(0)
         )",
    );
    // It is too large for the 6502.
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: printed,
            stderr: error,
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
        assert_eq!(printed, "True True 120 180\n", "{target}");
    }
}

#[test]
fn callback_is_passed_effect() {
    let package = support::Package::new(
        "callback-of-callback",
        "hand! : ((Str, Str => {}) => {}, Str => {}) => {}
         hand!(through!, say!) -> through!(\"a\", say!)

         twice! : (Str, Str => {}) => {}
         twice!(word, say!) -> (
           say!(word)
           say!(word)
         )

         say_to! : (Str, Host) => {}
         say_to!(word, host) -> (
           host.println!(word)
           {}
         )

         main! : Host => []
         main!(host) -> (
           hand!(twice!, |word| say_to!(word, host))
           hand!(|word, say!| say!(word.concat(\"b\")), |word| say_to!(word, host))
           hand!(|_, _| {}, |word| say_to!(word, host))
           host.exit!(0)
         )",
    );
    let Ran {
        status,
        stdout: printed,
        stderr: error,
    } = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{error}");
    assert_eq!(printed, "a\na\nab\n");
}

#[test]
fn effect_lambda_writes_to_captured_file() {
    let package = support::Package::new(
        "effect-lambdas",
        "import std.host {Mode.*}

         main! : Host => []
         main!(host) -> (
           opened = host.files.open!(\"words.txt\", Overwrite)
           opened is (
             Ok(file) then (
               [\"one\", \"two\"].each!(|word| (
                 _ = file.write_all!(word.to_utf8())
                 [1, 2].each!(|n| host.println!(\"${word} ${n}\"))
               ))
               _ = file.close!()
               host.exit!(0)
             )
             Err(_) then host.exit!(1)
           )
         )",
    );
    let entry = package.entry();
    let directory = entry.parent().unwrap();
    // A program opens only files below where it runs.
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(&entry)
        .current_dir(directory)
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{error}");
    assert_eq!(output.stdout, b"one 1\none 2\ntwo 1\ntwo 2\n");
    let written = std::fs::read_to_string(directory.join("words.txt")).unwrap();
    assert_eq!(written, "onetwo");
}

/// A read returns a count or `-errno` beside its bytes; cutting an error's
/// high bits off would leave it a count of zero, the end.
#[test]
fn failed_read_returns_error() {
    let package = support::Package::new(
        "read-a-directory",
        "import std.host {Files, File, Mode.*, OpenError, ReadError, Chunk}

         main! : Host => []
         main!(host) -> (
           opened = host.files.open!(\".\", Read)
           status = tried!(opened)
           host.exit!(status)
         )

         tried! : Result(File, OpenError) => U8
         tried!(Err(_)) -> 1
         tried!(Ok(file)) -> (
           got = file.read!(100)
           closed = file.close!()
           said(got)
         )

         said : Result(Chunk, ReadError) -> U8
         said(Err(_)) -> 0
         said(Ok(End)) -> 2
         said(Ok(Data(_))) -> 3",
    );
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stderr: error,
            ..
        } = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {error}");
    }
}

#[test]
fn appends_are_linear() {
    let package = support::Package::new(
        "appends",
        "import std {Succ}

         built : (Nat, List(Nat)) -> List(Nat)
         built(0, values) -> values
         built(Succ(n), values) -> built(n, values.append(n % 7))

         main! : Host => []
         main!(host) -> (
           values = built(20000, [])
           host.exit!(U8.of_nat(values.len() % 256 + values.get(19999).ok_or(9)))
         )",
    );
    assert_eq!(package.run(), 20000 % 256);
}

/// Sixty levels are 2^60 leaves, which building them all would never finish.
///
/// Leaving the rest out is allowed rather than promised, so this tests the
/// compiler, not the language.
#[test]
fn first_answer_stops_search() {
    let package = support::Package::new(
        "first-of-all",
        "import std {Succ}

         leaves : (Nat, Nat) -> List(Nat)
         leaves(0, k) -> [k]
         leaves(Succ(n), k) -> leaves(n, 2 * k).concat(leaves(n, 2 * k + 1))

         main! : Host => []
         main!(host) -> host.exit!(U8.of_nat(leaves(60, 7).first().ok_or(0) % 256))",
    );
    assert_eq!(package.run(), 0);
}

/// On a tree of sixteen, the expected leaves were computed manually.
///
/// This tests the compiler, not the language.
#[test]
fn first_answer_stops_walk() {
    let package = support::Package::new(
        "walked-first",
        "import std {Succ}

         leaves : (Nat, Nat) -> List(Nat)
         leaves(0, k) -> [k]
         leaves(Succ(n), k) -> leaves(n, 2 * k).concat(leaves(n, 2 * k + 1))

         main! : Host => []
         main!(host) -> (
           deep = [
             leaves(60, 1).filter(|n| n % 2 == 1).first() == Ok(1152921504606846977),
             leaves(60, 2).map(|n| n % 1000).first() == Ok(952),
             !leaves(60, 3).is_empty(),
             leaves(60, 4).find(|n| n % 3 == 0) == Ok(4611686018427387906),
             leaves(60, 5).any(|n| n % 5 == 0),
           ]
           small = [
             leaves(4, 1).filter(|n| n % 2 == 1).first() == Ok(17),
             leaves(4, 2).map(|n| n % 1000).first() == Ok(32),
             leaves(4, 4).find(|n| n % 3 == 0) == Ok(66),
             leaves(4, 6).filter(|n| n > 200).first() == Err(Empty),
             leaves(4, 7).find(|n| n > 200) == Err(NotFound),
             !leaves(4, 8).any(|n| n > 200),
           ]
           host.exit!(U8.of_nat(deep.count(|held| held) * 10 + small.count(|held| held)))
         )",
    );
    assert_eq!(package.run(), 56);
}

/// A copy of the long list per join would not finish two hundred thousand
/// joins.
#[test]
fn joins_before_list_are_linear() {
    let package = support::Package::new(
        "joins-before",
        "import std {Succ}

         built : (Nat, List(Nat)) -> List(Nat)
         built(0, values) -> values
         built(Succ(n), values) -> built(n, [n % 7, 1].concat(values))

         main! : Host => []
         main!(host) -> (
           values = built(200000, [])
           host.exit!(U8.of_nat(values.len() % 256 + values.get(0).ok_or(9)))
         )",
    );
    assert_eq!(package.run(), 400_000 % 256);
}
