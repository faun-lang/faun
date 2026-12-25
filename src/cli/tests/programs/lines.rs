//! Tests of folding over the lines of standard input, and of writing a line for
//! each one.

use crate::support::{Exited, Package, run_counting_calls, run_file};

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

const MAPPED: &str = r#"main!(host) -> (
      done = host.stdin.map_lines!(host.stdout, |line| "${line}!")
      host.exit!(if done == Ok({}) then 0 else 1)
    )"#;

/// Returns enough lines to fill several reads. The longest have 96 bytes.
fn long_text() -> String {
    let text: String = (0..6000)
        .flat_map(|n| ["é".repeat(n % 49), "\n".to_owned()])
        .collect();
    assert!(text.len() > 3 * 65536);
    text
}

#[test]
fn maps_lines_wherever_reads_cut_them() {
    let program = Package::new("map-lines", MAPPED).compile();
    let long = long_text();
    let expected = long.replace('\n', "!\n");
    for (text, written) in [
        ("", ""),
        ("a", "a!\n"),
        ("a\r\n\nb\r", "a!\n!\nb\r!\n"),
        (long.as_str(), expected.as_str()),
    ] {
        let ran = program.run(text.as_bytes());
        assert_eq!(ran.status, 0);
        assert!(ran.written == written, "{} bytes", text.len());
    }
}

/// If each line were written by itself, there would be 6000 writes.
#[test]
fn mapped_lines_are_written_together() {
    let package = Package::new("map-lines-together", MAPPED);
    let called = run_counting_calls(&package.entry(), long_text().as_bytes());
    assert_eq!(called.status, 0);
    let writes = called.calls_to("write!");
    assert!(writes <= 10, "{writes} writes");
}

/// The test sends each line only after the previous one was answered. So the
/// program can't wait for the end of the input before it writes.
#[test]
fn mapped_lines_are_written_before_a_read_waits() {
    let package = Package::new("map-lines-waiting", MAPPED);
    let mut child = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(package.entry())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    for word in ["one", "two"] {
        writeln!(input, "{word}").unwrap();
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        assert_eq!(line, format!("{word}!\n"));
    }
    drop(input);
    assert!(child.wait().unwrap().success());
}

#[test]
fn flat_maps_lines_to_none_one_or_several() {
    let package = Package::new(
        "flat-map-lines",
        r#"main!(host) -> (
          done = host.stdin.flat_map_lines!(host.stdout, |line| if line == "" then [] else line.split(","))
          host.exit!(if done == Ok({}) then 0 else 1)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"a,b\n\nc\n");
    assert_eq!((status, written.as_str()), (0, "a\nb\nc\n"));
}

#[test]
fn folds_lines_and_runs_an_effect_on_each() {
    let package = Package::new(
        "fold-lines",
        r#"main!(host) -> (
          longest = host.stdin.fold_lines!("", |longest, line| if line.size() > longest.size() then line else longest)
          host.println!("${longest}")
          again = host.stdin.each_line!(|line| host.println!(line))
          host.println!("${again}")
          host.exit!(0)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"a\nabc\nab");
    assert_eq!((status, written.as_str()), (0, "Ok(\"abc\")\nOk({})\n"));

    let package = Package::new(
        "each-line",
        r#"main!(host) -> (
          done = host.stdin.each_line!(|line| host.println!("<${line}>"))
          host.println!("${done}")
          host.exit!(0)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"a\n\nb");
    assert_eq!((status, written.as_str()), (0, "<a>\n<>\n<b>\nOk({})\n"));
}

#[test]
fn a_line_that_is_not_text_stops_after_those_before_it() {
    let package = Package::new(
        "map-lines-invalid",
        r#"main!(host) -> (
          done = host.stdin.map_lines!(host.stdout, |line| "${line}!")
          host.exit!(if done == Error(NotUtf8) then 0 else 1)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"a\nb\n\xff\nc\n");
    assert_eq!((status, written.as_str()), (0, "a!\nb!\n"));
}

#[test]
fn map_lines_says_that_writing_failed() {
    let package = Package::new(
        "map-lines-full",
        r"Disk : [Disk].(
          write! : (Disk, List(U8)) => Result({}, [Full])
          write!(_, _) -> Error(Full)
        )

        main!(host) -> (
          done = host.stdin.map_lines!(Disk, |line| line)
          host.exit!(if done == Error(Writing(Full)) then 0 else 1)
        )",
    );
    let Exited { status, written } = run_file(&package.entry(), b"a\n");
    assert_eq!((status, written.as_str()), (0, ""));
}

/// A line can be split into the words that a pattern matches without building a
/// list.
///
/// That works only if the step is compiled once. A second copy of the step, for
/// a last line without a line ending, would allocate for each line.
#[test]
fn a_folded_step_is_compiled_once() {
    let package = Package::new(
        "fold-lines-split",
        r#"main!(host) -> (
          pairs = host.stdin.fold_lines!(0, |count, line| line.split(" ") is (
            ["pair", _] then count + 1
            _ then count
          ))
          host.exit!(if pairs == Ok(200) then 0 else 1)
        )"#,
    );
    let called = run_counting_calls(&package.entry(), "pair x\n".repeat(200).as_bytes());
    assert_eq!(called.status, 0);
    let allocated: u64 = ["nat.allocate", "seq.small", "nat.cell", "cell.take"]
        .iter()
        .map(|name| called.calls_to(name))
        .sum();
    assert!(allocated < 100, "{allocated} allocations");
}
