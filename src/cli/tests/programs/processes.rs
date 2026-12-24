//! Programs that start other programs, and the environment they pass.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support::Package;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/processes")
        .join(name)
}

/// A program built to run in a directory of its own.
struct Built(Package);

impl Built {
    fn new(name: &str) -> Self {
        Self::for_target(name, "x86_64-linux")
    }

    fn for_target(name: &str, target: &str) -> Self {
        let directory = Package::empty(name);
        let status = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["build", "--target", target])
            .arg(format!(
                "--output={}",
                directory.root().join("program").display()
            ))
            .arg(program(name))
            .status()
            .unwrap();
        assert!(status.success(), "{name} builds");
        Self(directory)
    }

    /// Runs a script in the program's directory, with the program's path in
    /// place of each `{}`, and returns what it wrote.
    fn run_with(&self, script: &str) -> String {
        let output = Command::new("/bin/sh")
            .arg("-c")
            .arg(script.replace("{}", "./program"))
            .current_dir(self.0.root())
            .env("HOME", "/home/person")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let written = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{written}");
        written
    }
}

#[test]
fn programs_start_or_say_why_not() {
    assert_eq!(
        Built::new("scenes.fn").run_with("exec {}"),
        r#"output: Exited(3) "out\n" "err\n"
arguments: Exited(0) "|a b|$HOME|\"'\\|*|" ""
environment: Exited(0) "onetwo\n" ""
nothing inherited: Exited(0) "[]\n" ""
directory: Exited(0) "/\n" ""
missing: NotFound
missing path: NotFound
no path: NotFound
relative path: NotFound
no directory: NoDirectory
a directory: Denied
zero byte: Malformed
bad name: Malformed
signal: Killed(9) "" ""
"#
    );
}

/// A file that may not be run is `Denied`, unless another of its name may be,
/// and a script without `#!` is `NotExecutable`.
#[test]
fn search_passes_over_what_may_not_run() {
    let built = Built::new("searching.fn");
    let written = built.run_with(
        "mkdir plain script good
         echo 'echo ran' > plain/tool
         cp plain/tool script/tool; chmod +x script/tool
         printf '#!/bin/sh\\necho \"$0\"\\n' > good/tool; chmod +x good/tool
         d=$PWD
         {} $d/plain; {} $d/none:$d/plain; {} $d/script; {} $d/plain:$d/good; {} $d/good:$d/script | sed \"s|$d|D|\"",
    );
    assert_eq!(written, "Denied\nDenied\nNotExecutable\nran\nran\n");
}

#[test]
fn programs_pass_streams_between_them() {
    assert_eq!(
        Built::new("streams.fn").run_with("exec {}"),
        r#"pipeline: Ok(Ok("x\ny\n")) Ok(Exited(0)) True Ok({}) Ok(Exited(0)) True Ok({})
both to one: Ok(Ok("out\nerr\nout\n")) Ok(Exited(0)) True Ok({})
files: Ok(Exited(0)) True Ok({}) Ok(Ok("first\nsecond\n")) Ok(Exited(0)) True Ok({})
killed: Ok({}) Ok(Killed(9)) Ok({})
stopped: Ok({}) Ok(Killed(15))
closed: Ok({}) True
watched: Error(WouldWait) [{is_ended: False, is_readable: True, is_urgent: False, is_writable: False, key: 7}] Ok(Exited(4))
unread: Ok(Killed(13)) True Ok({})
unstarted: Ok([]) NotFound
"#
    );
}

#[test]
fn running_neither_deadlocks_nor_outlives_its_limits() {
    let written = Built::new("limits.fn").run_with("exec {}");
    assert_eq!(
        written,
        r#"much on both: Exited(0) 5000000 5000000
much at once: Exited(0) 5000000 5000000
much through: Exited(0) 5000000 ""
little: Exited(0) "hi" ""
nothing: Exited(0) "" ""
unread: Exited(0) "" ""
closed: Exited(0) "done\n" ""
left running: Exited(0) "hi\n" ""
left writing: Exited(0) "hi\n" ""
too slow: TimedOut
too slow to read: TimedOut
no time: TimedOut
in time: Exited(0) "" ""
too much: TooMuchOutput
just enough: Exited(0) "12345" ""
one too many: TooMuchOutput
"#
    );
}

/// Only its three streams are open in a program, no signal is blocked, and a
/// broken pipe ends it, however this one was started itself.
#[test]
fn program_inherits_only_what_is_named() {
    let built = Built::new("inherited.fn");
    let expected = "descriptors: \"0\\n1\\n2\\n3\\n\"\n\
                    signals: \"SigBlk:\\t0000000000000000\\nSigIgn:\\t0000000000000000\\n\"\n\
                    to output\nto errors\n";
    for script in [
        "exec env --default-signal {} 2>&1",
        "exec 7</dev/null; exec env --default-signal --block-signal=TERM,INT {} 2>&1",
        // An ignored end of a program would lose how it ended.
        "exec env --default-signal --ignore-signal=CHLD {} 2>&1",
    ] {
        let written = built.run_with(script);
        assert_eq!(
            written,
            format!("{expected}ended: Ok(Exited(0))\n"),
            "{script}"
        );
    }
}

/// The descriptors of a program started with its own streams closed take the
/// numbers of streams, and are still passed as the right ones.
#[test]
fn program_with_closed_streams_starts_others() {
    let built = Built::new("closed.fn");
    let written = built.run_with("{} <&- >&- 2>&-; {} <&- >&-; {} <&-; cat result");
    let expected = "Ok([\"in \", \"err\\n\"]) Ok([\"0\\n1\\n2\\n3\\n\", \"\"])\n";
    assert_eq!(written, expected.repeat(3));
}

/// Where a program was started without a stream, the system gives the stream's
/// number to what is opened next, and what the program prints would go there.
#[test]
fn nothing_opened_takes_the_number_of_a_stream() {
    let built = Built::new("numbers.fn");
    let written = built.run_with("{} <&- >&- 2>&- && cat result");
    let numbers: Vec<u32> = written
        .split_whitespace()
        .map(|number| number.parse().unwrap())
        .collect();
    assert!(numbers.len() > 9, "{written}");
    assert!(numbers.iter().all(|&number| number > 2), "{written}");
}

/// Nothing stays open, unwaited for or in memory.
#[test]
fn many_programs_leave_nothing() {
    let written = Built::new("many.fn").run_with("exec {}");
    let states: Vec<Vec<u64>> = written
        .lines()
        .map(|line| line.split(' ').map(|word| word.parse().unwrap()).collect())
        .collect();
    let [before, after] = &states[..] else {
        panic!("two states: {written}");
    };
    assert_eq!(before, after);
    assert_eq!(after[1], 1, "only the program that asks: {written}");
}

#[test]
fn environment_is_what_was_passed() {
    let expected = " [Ok([111, 110, 101]), Ok([]), Error(Missing), Error(Missing), Ok([49])]\n\
                    0 [Error(Missing), Error(Missing), Error(Missing), Error(Missing), Error(Missing)]\n";
    let native = Built::new("environment.fn");
    let written = native.run_with("env -i A=one EMPTY= TWICE=1 {}; env -i {}");
    assert_eq!(written, format!("3{expected}"));
    let portable = Built::for_target("environment.fn", "wasm32-wasi");
    let written = portable.run_with(
        "wasmtime run --env A=one --env EMPTY= --env TWICE=1 {}.wasm; wasmtime run {}.wasm",
    );
    assert_eq!(written, format!("3{expected}"));
}
