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
    let day =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../machine/tests/support/aoc/201501.fn");
    let program = support::Executable::load(&day);
    for (input, expected) in cases {
        let Exited { status, written } = program.run(input.as_bytes());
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
fn quiz_asks_again_and_stops_where_the_input_ends() {
    let quiz = support::Executable::load(&example("quiz.fn"));
    for (input, expected) in [
        (
            "15\nsix\n54\r\n1000",
            "7 + 8 = Right.\n6 * 9 = Write a number.\n6 * 9 = Right.\n\
             2 ^ 10 = No, 1024.\n2 of 3 right.\n",
        ),
        ("15\n", "7 + 8 = Right.\n6 * 9 = 1 of 3 right.\n"),
    ] {
        let Exited { status, written } = quiz.run(input.as_bytes());
        assert_eq!((status, written.as_str()), (0, expected));
    }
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
fn streams_return_success_or_error() {
    let package = support::Package::new(
        "streams",
        "import faun.host {Host, IoError}

         main!(host) -> (
           read = host.stdin.read_text!()
           text = read.ok_or(\"unreadable\")
           wrote = host.stdout.write!(text.to_utf8())
           host.exit!(status(wrote))
         )

         status : Result({}, IoError) -> U8
         status(Ok({})) -> 0
         status(Error(BrokenPipe)) -> 101
         status(Error(NoSpace)) -> 102
         status(Error(_)) -> 103",
    );
    let program = package.compile();
    let long = "ab".repeat(700);
    assert_eq!(
        program.run(long.as_bytes()),
        Exited {
            status: 0,
            written: long.clone()
        }
    );
    // These bytes are not UTF-8, so the program cannot read them as text.
    assert_eq!(
        program.run(&[0x66, 0xC0, 0x80]),
        Exited {
            status: 0,
            written: "unreadable".to_owned()
        }
    );
    // 32 and 28 are Linux's EPIPE and ENOSPC, as the host module reads them.
    for (errno, status) in [(32, 101), (28, 102), (5, 103)] {
        assert_eq!(program.failing_writes(b"x", errno).status, status);
    }
}

#[test]
fn helper_takes_stream_or_fake() {
    let package = support::Package::new(
        "fake-stream",
        "Marked : [Marked(Host, Nat)].(
           write! : (Marked, List(U8)) => Result({}, [Full])
           write!(Marked(_, room), bytes) if bytes.size() > room then Error(Full)
           write!(Marked(host, _), bytes) -> (
             text = Str.from_utf8(bytes).ok_or(\"\")
             host.print!(\"<${text}>\")
             Ok({})
           )
         )

         say!(out, text) -> out.write!(text.to_utf8())

         shout! : (o, Str) => Result({}, e) where
           o.write! : (o, List(U8)) => Result({}, e)
         shout!(out, text) -> out.write!(\"${text}!\".to_utf8())

         main!(host) -> (
           a = say!(host.stdout, \"a\")
           b = say!(Marked(host, 9), \"b\")
           c = shout!(host.stdout, \"c\")
           d = shout!(Marked(host, 9), \"d\")
           full = say!(Marked(host, 1), \"too long\")
           host.exit!(if full == Error(Full) & a == Ok({}) & d == Ok({}) then 0 else 1)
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

/// `run!` and `run_stdin!` print whatever value the app returns. An `Error` is
/// printed like any other value, and the status is 0.
#[test]
fn runners_print_result() {
    let constant_app = support::Package::new(
        "run",
        "answer : {args: List(List(U8)), *} -> Nat
         answer(_) -> 42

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
        "check : {stdin: List(U8), *} -> Result(Nat, Str)
         check({stdin, *}) if stdin.size() > 3 then Error(\"too long\")
         check({stdin, *}) -> Ok(stdin.size())

         main!(host) -> host.run_stdin!(check)",
    );
    let program = checking.compile();
    assert_eq!(
        program.run(b"ab"),
        Exited {
            status: 0,
            written: "Ok(2)\n".to_owned()
        }
    );
    assert_eq!(
        program.run(b"abcd"),
        Exited {
            status: 0,
            written: "Error(\"too long\")\n".to_owned()
        }
    );
}

/// When the app returns an `Error`, `try_run!` and `try_run_stdin!` report it
/// on standard error and exit with status 1. They print nothing to standard
/// output.
#[test]
fn try_runners_report_error() {
    let app = "check(size) if size > 3 then Error(\"too long\")
         check(size) -> Ok(size)
         ";
    for (name, main, long) in [
        (
            "try-run",
            "main!(host) -> host.try_run!(|{args, *}| check(args.size()))",
            &["b", "c", "d"][..],
        ),
        (
            "try-run-stdin",
            "main!(host) -> host.try_run_stdin!(|{args, stdin}| check(args.size() + stdin.size()))",
            &["d"],
        ),
    ] {
        let input: &[u8] = if name == "try-run" { b"" } else { b"ab" };
        let package = support::Package::new(name, &format!("{app}\n{main}\n"));
        for target in ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"] {
            let run = ["run", "--target", target];
            let short = support::faun(&run, &package.entry(), &[], input);
            let expected = if name == "try-run" { "1\n" } else { "3\n" };
            assert_eq!(
                short.status,
                Some(0),
                "{name} on {target}: {}",
                short.stderr
            );
            assert_eq!(short.stdout, expected, "{name} on {target}");
            assert_eq!(short.stderr, "", "{name} on {target}");
            let failed = support::faun(&run, &package.entry(), long, input);
            assert_eq!(failed.status, Some(1), "{name} on {target}");
            assert_eq!(failed.stdout, "", "{name} on {target}");
            assert_eq!(failed.stderr, "error: too long\n", "{name} on {target}");
        }
    }
}

#[test]
fn effect_line_continues() {
    let package = support::Package::new(
        "statements",
        "main!(host) -> (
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
        "import faun.host {WriteError}

         main!(host) -> (
           _ = greet!(host)
           host.exit!(3)
         )

         greet! : Host => Result({}, WriteError)
         greet!(host) -> (
           host.stdout.write!(\"Hi, \".to_utf8())?
           host.stdout.write!(\"Faun\\n\".to_utf8())?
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

/// Printing returns `{}`, so the program can't see that a print failed. The
/// program ends there with status 1, whatever status it would have exited with.
#[test]
fn printing_finishes_when_output_fails() {
    let package = support::Package::new(
        "print-fails",
        "main!(host) -> (
           host.print!(\"a\")
           host.println!(\"b\")
           shown!(host, [\"c\", \"d\"])
           host.exit!(7)
         )

         shown! : (Host, List(Str)) => {}
         shown!(host, lines) -> host.print_lines!(lines)",
    );
    let program = package.compile();
    assert_eq!(
        program.run(b""),
        Exited {
            status: 7,
            written: "ab\nc\nd\n".to_owned()
        }
    );
    // 32 and 28 are Linux's EPIPE and ENOSPC, as the host module reads them.
    for errno in [32, 28, 5] {
        assert_eq!(program.failing_writes(b"", errno).status, 1);
    }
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
         count({args}) -> args.size()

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
        "second : {args: List(List(U8))} -> Result(Str, [OutOfBounds, NotUtf8])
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
            written: "Error(OutOfBounds)\n".to_owned()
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

/// Returns whether a program built from `source` prints `before` and then keeps
/// running.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn hangs(name: &str, source: &str) -> bool {
    let package = support::Package::new(name, source);
    let binary = package.entry().with_file_name(name);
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
    running
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn diverging_call_hangs() {
    assert!(hangs(
        "hang",
        "spin : Nat -> Nat
         spin(n) -> spin(n)

         main!(host) -> (
           host.println!(\"before\")
           host.println!(spin(3).inspect())
           host.exit!(0)
         )",
    ));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn endless_list_hangs_where_its_length_is_read() {
    assert!(hangs(
        "endless",
        "ones : Nat -> List(Nat)
         ones(n) -> [1, *ones(n)]

         main!(host) -> (
           host.println!(\"before\")
           host.println!(\"${ones(0) == []} ${ones(0).size()}\")
           host.exit!(0)
         )",
    ));
}

/// Each entry has a name, definitions whose base case is never reached, and an
/// expression that calls them.
///
/// The expression reads only a value or a size that is known in advance, so the
/// compiler could wrongly leave the call out.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const MISSED_BASE_CASES: [[&str; 3]; 5] = [
    [
        "missed-number",
        "walk(n, m) -> if n == 1000 then 7 else walk(n, m)",
        "walk(n, 1)",
    ],
    [
        "missed-size",
        "walk(n) -> if n == 1000 then [] else walk(n)",
        "walk(n).size()",
    ],
    [
        "missed-empty",
        "walk(n) -> if n == 1000 then [] else walk(n)",
        "walk(n) == []",
    ],
    [
        "missed-argument",
        "walk(n, xs) -> if n == 1000 then xs else walk(n, xs)",
        "walk(n, [n, 2]).size()",
    ],
    [
        "missed-guard",
        "walk(n, m) -> if n == 1000 then 7 else walk(n, m)

         pick(a, b) -> if a < 10 then b + 1 else a * b + 3",
        "pick(walk(n, 1), n) + pick(walk(n, 2), n + 1)",
    ],
];

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn recursion_missing_its_base_case_hangs() {
    for [name, definitions, read] in MISSED_BASE_CASES {
        let source = format!(
            "{definitions}

             main!(host) -> (
               n = host.args!().size()
               host.println!(\"before\")
               host.println!(\"${{{read}}}\")
               host.exit!(0)
             )"
        );
        assert!(hangs(name, &source), "{name}");
    }
}

#[test]
fn drops_recursion_known_to_end_where_its_result_is_known() {
    let package = support::Package::new(
        "counted-down",
        "import faun {Succ}

         walk : (Nat, Nat) -> Nat
         walk(0, _) -> 7
         walk(Succ(n), m) -> walk(n, m + 1)

         main!(host) -> (
           host.println!(\"${walk(host.args!().size(), 1)}\")
           host.exit!(0)
         )",
    );
    let lowered = support::faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(lowered.status, Some(0), "{}", lowered.stderr);
    assert!(!lowered.stdout.contains("walk"), "{}", lowered.stdout);
}

/// The call never returns, so nothing may be released after it. The five
/// numbers move one place on each call, so an argument that is overwritten too
/// early changes the sum.
#[test]
fn diverging_five_argument_call() {
    let package = support::Package::new(
        "never-five",
        "count! : (Host, U16, U16, U16, U16, U16) => []
         count!(host, a, b, c, d, e) -> (
           read = host.stdin.read_some!(4)
           read is Ok(chunk) else return host.exit!(1)
           if chunk is Data(bytes) then count!(host, b, c, d, e, a + U16.wrap(bytes.size()))
           else (
             host.println!((a.to_nat() + b.to_nat() + c.to_nat() + d.to_nat() + e.to_nat()).inspect())
             host.exit!(0)
           )
         )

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

/// The arm's result is one byte, and the value of the `if` is two bytes wide.
/// The 6502 must clear the high byte too. If it left that byte unchanged, `223`
/// would print as `65503`.
#[test]
fn arm_byte_prints_unchanged() {
    let package = support::Package::new(
        "arm-byte",
        "main!(host) -> (
           args = host.args!()
           n = args.size() * 4030 + 1
           bits = U64.wrap(n % 512).shift_left(n % 32)
           kept = if n % 32 < 23 then bits else bits.shift_right(32)
           host.println!(kept.to_nat().inspect())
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

/// Shift counts run from 0 to 70, which is past the width of every fixed-width
/// type. Shifting by the width or more gives 0.
///
/// Each type is tested in a program of its own, so that the 6502's image
/// contains the shifts of only one type.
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
        _ => format!("{name}.wrap({nat} % {})", 1_u128 << width),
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

         main!(host) -> (
           args = host.args!()
           x = args.size() * 0x8421842184218421
           w = {one}
           top = w << {last}
           host.println!([
             differ(x, 0),
             differ(x * x + 7, 0),
             nat(w << 1),
             nat(top >> {last}),
             nat(w << {width}),
             nat(top >> {width}),
           ].map(|n| n.inspect()).join(\" \"))
           host.exit!(0)
         )",
        x = of("x"),
        one = of("args.size()"),
        last = width - 1,
        nat = if name == "Nat" { "w" } else { "w.to_nat()" },
    )
}

/// Both sorts leave ties in the order given, so they agree.
#[test]
fn records_sort_by_key_or_compare() {
    let package = support::Package::new(
        "record-sort",
        "Item : {id: Nat, score: Nat}.(
           compare : (Item, Item) -> Order
           compare(Item(a), Item(b)) -> a.score.compare(b.score).or(a.id.compare(b.id))
         )

         items : Nat -> List({id: Nat, score: Nat})
         items(n) -> List.range(n).map(|i| {id: i, score: i * 7 % 5})

         main!(host) -> (
           args = host.args!()
           n = 8 + args.size()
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

/// The stack is limited to eight megabytes, a shell's usual limit, so that the
/// recursion runs out of stack wherever the test runs.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn reports_stack_overflow() {
    let package = support::Package::new(
        "deep",
        "import faun {Succ}

         again : Nat -> Nat
         again(0) -> 0
         again(Succ(n)) -> again(n) * 3 % 7 + 1

         main!(host) -> (
           args = host.args!()
           host.println!(again(10000000 + args.size()).inspect())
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
    waits(input) -> input.stdin.size()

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

/// Returns the process of the program that `faun run` started.
///
/// The child is a copy of `faun` until it becomes the program. So a child
/// counts only once its first argument is the image that `faun` wrote, which is
/// named after the package.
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
        // The process may have ended since the directory was listed.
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
           \"${args.size()} ${text}\"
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
        "named : {args: List(List(U8)), stdin: List(U8)} -> Result(Str, [OutOfBounds, NotUtf8])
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
            written: "Error(OutOfBounds)\n".to_owned()
        }
    );
}

/// Bash passes `--priority=h` to the script as three words.
#[cfg(unix)]
#[test]
fn bash_completes_the_arguments_of_a_program() {
    let built = support::BuiltExamples::new("clap", &["commands"]);
    let script = std::process::Command::new(built.0.join("commands"))
        .args(["completions", "bash"])
        .output()
        .unwrap();
    assert!(script.status.success());
    let mut script = String::from_utf8(script.stdout).unwrap();
    script.push_str(
        r#"
complete_words() {
  COMP_WORDS=("$@") COMP_CWORD=$(($# - 1))
  _complete_tasks
  echo "${COMPREPLY[*]}"
}
complete_words tasks ''
complete_words tasks add --p
complete_words tasks --file list add -p ''
complete_words tasks add --priority = h
complete_words tasks completions z
"#,
    );
    let ran = std::process::Command::new("bash")
        .args(["-c", &script])
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8(ran.stdout).unwrap(),
        "add done list completions\n--priority\nlow high\nhigh\nzsh\n"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn probes_match_the_interpreter() {
    support::assert_probes_match_the_interpreter("x86_64-linux");
}

#[test]
fn ported_programs_pass() {
    let mut files = Vec::new();
    let probes = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/probes");
    let mut pending = vec![example("libraries"), probes];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "fn")
                && !is_inner_module(&path)
                && !is_for_another_target(&path)
            {
                files.push(path);
            }
        }
    }
    files.sort();
    assert!(files.len() >= 40, "{files:?}");
    // Each file is a program of its own, and together they take most of the
    // suite's time, so they run in parallel.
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

/// The macOS entries run only on a Mac but can be built anywhere. A program
/// must load `AppKit` only if it opens a window, even though any poller can
/// wait for a window.
#[test]
fn macos_programs_load_appkit_only_for_a_window() {
    let directory = support::Package::new("macos-images", "main!(host) -> host.exit!(0)");
    let image = directory.entry().with_file_name("image");
    let build = [
        "build",
        "--target",
        "aarch64-macos",
        "-o",
        image.to_str().unwrap(),
    ];
    for (entry, has_window) in [
        ("pixels/examples/aarch64-macos.fn", true),
        ("pixels/examples/knock/aarch64-macos.fn", true),
        ("poller/examples/echo.fn", false),
    ] {
        let ran = support::faun(&build, &example("libraries").join(entry), &[], b"");
        assert_eq!(ran.status, Some(0), "{entry}: {}", ran.stderr);
        let bytes = std::fs::read(&image).unwrap();
        let loads = bytes.windows(6).any(|name| name == b"AppKit");
        assert_eq!(loads, has_window, "{entry}");
    }
}

/// Returns whether the entry is named for a target other than this machine's,
/// such as `aarch64-macos.fn`. Such an entry uses parts of the host that only
/// its target has, so it is tested only there.
fn is_for_another_target(path: &Path) -> bool {
    let own = if cfg!(target_os = "macos") {
        "aarch64-macos"
    } else if cfg!(target_os = "windows") {
        "x86_64-windows"
    } else {
        "x86_64-linux"
    };
    let targets = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../library/targets");
    path.file_stem()
        .and_then(|stem| stem.to_str())
        .is_some_and(|stem| stem != own && targets.join(stem).is_dir())
}

/// Returns whether the file is an inner module of a library. Its imports are
/// resolved from the library's root, `src/<library>.fn`, so it can't be tested
/// as a package by itself.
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
    assert_eq!(count, 211);
}

/// This is the n-body program of the benchmarks game without its types, so the
/// compiler has to infer all of them. It is run as `faun test` runs it, because
/// its floats are the machine's own.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn nbody_untyped_passes() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("test")
        .arg(example("nbody-untyped/main.fn"))
        .output()
        .unwrap();
    let said = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{said}");
    assert_eq!(said, "3 expectations pass\n");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn greeting_greets_whoever_is_named() {
    for (args, expected) in [
        (&[][..], "Hello, stranger!\n"),
        (&["Ada"][..], "Hello, Ada!\n"),
    ] {
        let ran = support::faun(&["run"], &example("greeting.fn"), args, b"");
        assert_eq!(
            (ran.status, ran.stdout.as_str()),
            (Some(0), expected),
            "{args:?}"
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn fizzbuzz_counts_to_the_number_given() {
    let ran = support::faun(&["run"], &example("fizzbuzz.fn"), &["15"], b"");
    assert_eq!(
        (ran.status, ran.stdout.as_str()),
        (
            Some(0),
            "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n"
        )
    );
    let ran = support::faun(&["run"], &example("fizzbuzz.fn"), &[], b"");
    assert_eq!((ran.status, ran.stdout.as_str()), (Some(2), ""));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn bottles_count_down_to_none() {
    let ran = support::faun(&["run"], &example("bottles.fn"), &[], b"");
    assert_eq!(ran.status, Some(0));
    let verses: Vec<&str> = ran.stdout.split("\n\n").collect();
    assert_eq!(verses.len(), 100);
    assert_eq!(
        verses[0],
        "99 bottles of beer on the wall, 99 bottles of beer.\n\
         Take one down and pass it around, 98 bottles of beer on the wall."
    );
    assert_eq!(
        verses[97..].join("\n\n"),
        "2 bottles of beer on the wall, 2 bottles of beer.\n\
         Take one down and pass it around, 1 bottle of beer on the wall.\n\n\
         1 bottle of beer on the wall, 1 bottle of beer.\n\
         Take one down and pass it around, no more bottles of beer on the wall.\n\n\
         No more bottles of beer on the wall, no more bottles of beer.\n\
         Go to the store and buy some more, 99 bottles of beer on the wall.\n"
    );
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
fn bencode_parses_canonical_values() {
    let Checked { failed, count } = support::test_file(&example("bencode.fn"));
    assert_eq!(failed, Vec::<String>::new());
    assert_eq!(count, 6);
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
        "import faun.host {CloseError, Files, InputFile, OutputFile, IoError, OutputMode.*}

         main!(host) -> (
           status = met!(host.files)
           host.exit!(U8.wrap(status))
         )

         met! : Files => Nat
         met!(files) -> (
           missing = files.open!(\"missing.txt\")
           again = files.open_output!(\"here.txt\", CreateNew)
           above = files.open!(\"../above.txt\")
           kept = files.open_output!(\"here.txt\", Append)
           said!(missing, again, above, kept)
         )

         said! : (Result(InputFile, IoError), Result(OutputFile, IoError), Result(InputFile, IoError), Result(OutputFile, IoError)) => Nat
         said!(Error(Missing), Error(AlreadyExists), Error(Escapes), Ok(file)) -> (
           wrote = file.write!(\"!\".to_utf8())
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

         close_any! : Result(f, IoError) => Nat where f.close! : f => Result({}, CloseError)
         close_any!(Ok(file)) -> (
           closed = file.close!()
           0
         )
         close_any!(Error(_)) -> 0",
    );
    let files = [("here.txt".to_owned(), b"there".to_vec())].into();
    let ran = support::run_with_files(&package.entry(), files);
    assert_eq!(ran.status, 0);
    assert_eq!(ran.files["here.txt"], b"there!");
}

/// Linux returns 100000 bytes in more than one draw.
///
/// The 6502 has no random generator, so a program that asks for one is rejected
/// there.
#[test]
fn entropy_draws_exact_count() {
    let package = support::Package::new(
        "entropy",
        "import faun.host {EntropyError}

         main!(host) -> (
           none = host.entropy.bytes!(0)
           a = host.entropy.bytes!(32)
           b = host.entropy.bytes!(32)
           big = host.entropy.bytes!(100000)
           host.println!(\"${a}\")
           host.exit!(checked(none, a, b, big))
         )

         checked : (Result(List(U8), EntropyError), Result(List(U8), EntropyError), Result(List(U8), EntropyError), Result(List(U8), EntropyError)) -> U8
         checked(Ok([]), Ok(a), Ok(b), Ok(big)) if a.size() == 32 & b.size() == 32 & big.size() == 100000 & a != b then 0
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
        error.contains("`faun.host` does not export `EntropyError`"),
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
        "import faun.host {Host, MonotonicClock}

         main!(host) -> (
           first = host.monotonic_clock.now!()
           second = host.monotonic_clock.now!()
           third = host.monotonic_clock.now!()
           ordered = first <= second & second <= third
           measured = second.since(first) >= Duration.zero & first.since(third) <= Duration.zero
           host.println!(third.since(first).to_text())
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
        error.contains("`faun.host` does not export `MonotonicClock`"),
        "{error}"
    );
}

/// The 6502 has no clock, so a program reading one is rejected there.
#[test]
fn wall_clock_returns_time() {
    let package = support::Package::new(
        "wall_clock",
        "import faun.host {Host, WallClock}

         main!(host) -> (
           now = host.wall_clock.now!()
           host.println!(\"${now.to_unix_nanoseconds() / 1000000000} ${now.to_rfc3339()}\")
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
        error.contains("`faun.host` does not export `WallClock`"),
        "{error}"
    );
}

/// A sleep may wake up late by any amount, so this test checks only that it
/// doesn't wake up early.
#[test]
fn sleep_never_wakes_early() {
    let package = support::Package::new(
        "sleep",
        "import faun.host {Host, MonotonicClock}

         main!(host) -> (
           clock = host.monotonic_clock
           start = clock.now!()
           slept = clock.sleep!(Duration.of_milliseconds(20))
           after = clock.now!()
           deadline = after.shift(Duration.of_milliseconds(10))
           until = clock.sleep_until!(deadline)
           done = clock.now!()
           past = clock.sleep_until!(start)
           negative = clock.sleep!(Duration.of_seconds(-1))
           long_enough = after.since(start) >= Duration.of_milliseconds(20)
           on_time = done >= deadline
           host.exit!((long_enough & on_time).select(0, 1))
         )",
    );
    // On macOS, `sleep!` is a loop of the host's own. It can run only on a Mac,
    // so on other machines the program is only built.
    let image = package.entry().with_file_name("sleep");
    let image = image.to_str().unwrap();
    let mac: &[&str] = if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        &["run", "--target", "aarch64-macos"]
    } else {
        &["build", "--target", "aarch64-macos", "-o", image]
    };
    let linux: &[&str] = &["run", "--target", "x86_64-linux"];
    for command in [linux, &["run", "--target", "wasm32-wasi"], mac] {
        let Ran {
            status,
            stderr: error,
            ..
        } = support::faun(command, &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{command:?}: {error}");
    }
}

#[test]
fn effect_calls_callback_in_order() {
    let package = support::Package::new(
        "callbacks",
        "import faun.host {Stdout}

         shout! : (Stdout, Str) => {}
         shout!(out, word) -> (
           wrote = out.write!(\"${word}!\\n\".to_utf8())
           {}
         )

         twice! : (Stdout, Str, (Stdout, Str) => {}) => {}
         twice!(out, word, visit!) -> (
           first = visit!(out, word)
           second = [word].each!(|again| visit!(out, again))
           {}
         )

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

#[test]
fn try_each_stops_at_the_first_error() {
    let package = support::Package::new(
        "try-each",
        r#"
        main!(host) -> (
          bytes = host.stdin.read_all!().ok_or([])
          result = bytes.try_each!(|byte| (
            host.print!("${byte}")
            if byte == 2 then Error(Stopped(byte)) else Ok({})
          ))
          host.println!(" ${result}")
          host.exit!(0)
        )
        "#,
    );
    let program = package.compile();
    for (input, expected) in [
        (&[][..], " Ok({})\n"),
        (&[1, 3], "13 Ok({})\n"),
        (&[2, 3], "2 Error(Stopped(2))\n"),
        (&[1, 2, 3], "12 Error(Stopped(2))\n"),
    ] {
        let Exited { status, written } = program.run(input);
        assert_eq!(status, 0);
        assert_eq!(written, expected);
    }
}

/// Dropping more elements than a list has leaves an empty list. The start of
/// that list must still be inside its buffer, because a push writes the new
/// element just before the start.
#[test]
fn push_after_dropping_past_end() {
    let package = support::Package::new(
        "drop-past-end",
        "main!(host) -> (
           args = host.args!()
           n = args.size()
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

/// The compiler turns a division by a known number into a multiplication. It
/// turns an equality that is defined through an order into a plain equality
/// test.
#[test]
fn constant_division_and_equality() {
    let package = support::Package::new(
        "constant-division",
        "whole : Nat -> Bool
         whole(n) -> n / 3 * 3 + n % 3 == n & n % 3 < 3 &
           n / 7 * 7 + n % 7 == n & n % 7 < 7 &
           n / 10 * 10 + n % 10 == n & n % 10 < 10 &
           n / 27 * 27 + n % 27 == n & n % 27 < 27

         bytes : List(U8)
         bytes = ['a', 'b', 'c', 'b']

         main!(host) -> (
           count = host.args!().size() * 300
           small = List.range(count).all(|n| whole(n % 300))
           large = List.range(count).all(|n| whole(n * 1000003))
           same = List.range(count).count(|n| bytes.get(n % 5) == Ok('b'))
           different = List.range(count).count(|n| bytes.get(n % 5) != Ok('b'))
           args = host.args!()
           host.println!(\"${small} ${large} ${same / args.size()} ${different / args.size()}\")
           host.exit!(0)
         )",
    );
    // The program is too large for the 6502.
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
        "import faun.host {OutputMode.*}

         main!(host) -> (
           opened = host.files.open_output!(\"words.txt\", Overwrite)
           opened is (
             Ok(file) then (
               [\"one\", \"two\"].each!(|word| (
                 _ = file.write!(word.to_utf8())
                 [1, 2].each!(|n| host.println!(\"${word} ${n}\"))
               ))
               _ = file.close!()
               host.exit!(0)
             )
             Error(_) then host.exit!(1)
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

const FILES_AT_PLACES: &str = "import faun {close_after!}
         import faun.host {Files, IoError, EditMode.*, OutputMode.*}

         main!(host) -> (
           edited = edited!(host.files)
           read = read!(host.files)
           host.println!(\"${edited} ${read}\")
           host.exit!(0)
         )

         edited! : Files => Result(List(Str), IoError)
         edited!(files) -> (
           output = files.open_output!(\"edited.tmp\", Overwrite)?
           close_after!(output, |file| file.write!(\"0123456789\".to_utf8()))?
           file = files.open_edit!(\"edited.tmp\", Existing)?
           within = file.write_at!(3, \"abc\".to_utf8())
           beyond = file.write_at!(12, \"z\".to_utf8())
           middle = file.read_at!(2, 5)
           end = file.read_at!(13, 5)
           size = file.size!()
           file.close!()?
           Ok([\"${within}\", \"${beyond}\", \"${middle}\", \"${end}\", \"${size}\"])
         )

         read! : Files => Result(List(Str), IoError)
         read!(files) -> (
           file = files.open!(\"edited.tmp\")?
           first = file.read_some!(2)
           placed = file.read_at!(10, 100)
           second = file.read_some!(2)
           far = file.read_at!(2.pow(80), 1)
           file.close!()?
           Ok([\"${first}\", \"${placed}\", \"${second}\", \"${far.is_error()}\"])
         )";

/// `read_at!` doesn't change where the next `read_some!` starts. `write_at!`
/// past the end of the file fills the gap with zeros.
#[test]
fn files_are_read_and_written_at_places() {
    let package = support::Package::new("files-at-places", FILES_AT_PLACES);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let ran = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["run", "--target", target, "main.fn"])
            .current_dir(package.entry().parent().unwrap())
            .output()
            .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout),
            "Ok([\"Ok({})\", \"Ok({})\", \"Ok(Data([50, 97, 98, 99, 54]))\", \"Ok(End)\", \"Ok(13)\"]) \
             Ok([\"Ok(Data([48, 49]))\", \"Ok(Data([0, 0, 122]))\", \"Ok(Data([50, 97]))\", \"True\"])\n",
            "{target}: {}",
            String::from_utf8_lossy(&ran.stderr)
        );
    }
}

/// A piece that is short enough to be stored inside the list of pieces is
/// written from there. If there are more pieces than one call takes, several
/// calls write them.
#[test]
fn short_pieces_are_written() {
    let package = support::Package::new(
        "short-pieces",
        "main!(host) -> (
           short = List.range(100).map(|at| [U8.wrap(at % 10 + 48)])
           mixed = List.range(100).map(|at| \"${at};\".to_utf8())
           long = List.range(3).map(|at| List.repeat(U8.wrap(at + 97), 40))
           wrote = host.stdout.write_pieces!(short)
           also = host.stdout.write_pieces!(mixed.concat(long).append([10]))
           host.exit!(if wrote.is_ok() & also.is_ok() then 0 else 1)
         )",
    );
    let numbers = (0..100)
        .map(|at| at.to_string())
        .collect::<Vec<_>>()
        .join(";");
    let expected = format!(
        "{}{numbers};{}{}{}\n",
        "0123456789".repeat(10),
        "a".repeat(40),
        "b".repeat(40),
        "c".repeat(40)
    );
    for target in support::MACHINES {
        let ran = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (ran.status, ran.stdout.as_str()),
            (Some(0), expected.as_str()),
            "{target}"
        );
    }
}

/// A read returns a byte count, or `-errno` if it fails. If the error's high
/// bits were cut off, it would look like a count of zero, which means the end
/// of the file.
#[test]
fn failed_read_returns_error() {
    let package = support::Package::new(
        "read-a-directory",
        "import faun.host {Files, InputFile, OpenError, ReadError, Chunk}

         main!(host) -> (
           opened = host.files.open!(\".\")
           status = tried!(opened)
           host.exit!(status)
         )

         tried! : Result(InputFile, OpenError) => U8
         tried!(Error(_)) -> 1
         tried!(Ok(file)) -> (
           got = file.read_some!(100)
           closed = file.close!()
           said(got)
         )

         said : Result(Chunk, ReadError) -> U8
         said(Error(_)) -> 0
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
        "import faun {Succ}

         built : (Nat, List(Nat)) -> List(Nat)
         built(0, values) -> values
         built(Succ(n), values) -> built(n, values.append(n % 7))

         main!(host) -> (
           values = built(20000, [])
           host.exit!(U8.wrap(values.size() % 256 + values.get(19999).ok_or(9)))
         )",
    );
    assert_eq!(package.run(), 20000 % 256);
}

/// Building all 2^60 leaves would never finish. The language allows the
/// compiler to leave out the ones that nothing reads but doesn't promise it, so
/// this tests the compiler.
#[test]
fn first_answer_stops_search() {
    let package = support::Package::new(
        "first-of-all",
        "import faun {Succ}

         leaves : (Nat, Nat) -> List(Nat)
         leaves(0, k) -> [k]
         leaves(Succ(n), k) -> leaves(n, 2 * k).concat(leaves(n, 2 * k + 1))

         main!(host) -> host.exit!(U8.wrap(leaves(60, 7).first().ok_or(0) % 256))",
    );
    assert_eq!(package.run(), 0);
}

/// The expected leaves of the `small` trees, which have sixteen leaves each,
/// were worked out by hand.
///
/// The language doesn't promise that a walk stops early, so this tests the
/// compiler.
#[test]
fn first_answer_stops_walk() {
    let package = support::Package::new(
        "walked-first",
        "import faun {Succ}

         leaves : (Nat, Nat) -> List(Nat)
         leaves(0, k) -> [k]
         leaves(Succ(n), k) -> leaves(n, 2 * k).concat(leaves(n, 2 * k + 1))

         main!(host) -> (
           deep = [
             leaves(60, 1).keep_if(|n| n % 2 == 1).first() == Ok(1152921504606846977),
             leaves(60, 2).map(|n| n % 1000).first() == Ok(952),
             !leaves(60, 3).is_empty(),
             leaves(60, 4).find(|n| n % 3 == 0) == Ok(4611686018427387906),
             leaves(60, 5).any(|n| n % 5 == 0),
           ]
           small = [
             leaves(4, 1).keep_if(|n| n % 2 == 1).first() == Ok(17),
             leaves(4, 2).map(|n| n % 1000).first() == Ok(32),
             leaves(4, 4).find(|n| n % 3 == 0) == Ok(66),
             leaves(4, 6).keep_if(|n| n > 200).first() == Error(Empty),
             leaves(4, 7).find(|n| n > 200) == Error(Missing),
             !leaves(4, 8).any(|n| n > 200),
           ]
           host.exit!(U8.wrap(deep.count(|held| held) * 10 + small.count(|held| held)))
         )",
    );
    assert_eq!(package.run(), 56);
}

/// If each join copied the long list, two hundred thousand joins would take too
/// long to finish.
#[test]
fn joins_before_list_are_linear() {
    let package = support::Package::new(
        "joins-before",
        "import faun {Succ}

         built : (Nat, List(Nat)) -> List(Nat)
         built(0, values) -> values
         built(Succ(n), values) -> built(n, [n % 7, 1].concat(values))

         main!(host) -> (
           values = built(200000, [])
           host.exit!(U8.wrap(values.size() % 256 + values.get(0).ok_or(9)))
         )",
    );
    assert_eq!(package.run(), 400_000 % 256);
}

/// The compiler replaces a function that only reverses a list with a routine of
/// its own. This one also writes a line for each element.
#[test]
fn reversal_with_an_effect_keeps_it() {
    let package = support::Package::new(
        "reversal-with-an-effect",
        r#"reverse!(hosts, onto) -> hosts is (
             [] then onto
             [host, *rest] then (
               host.print!("seen\n")
               reverse!(rest, [host, *onto])
             )
           )

           main!(host) -> (
             reversed = reverse!([host, host], [])
             host.print!("${reversed.size()}\n")
             host.exit!(0)
           )"#,
    );
    for target in support::MACHINES {
        let ran = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(ran.stdout, "seen\nseen\n2\n", "{target}");
    }
}
