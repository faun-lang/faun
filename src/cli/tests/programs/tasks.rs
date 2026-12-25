//! Tasks that take turns, as programs run on this machine.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use crate::support;
use crate::support::Package;

use std::path::{Path, PathBuf};

fn at_root(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(name)
}

#[test]
fn tasks_take_turns() {
    let scenes = at_root("src/cli/tests/tasks/scenes.fn");
    let ran = support::faun(&["run"], &scenes, &[], b"");
    assert_eq!(
        ran.stdout,
        "both: Ok((1, \"two\"))\n\
         an error stops the other: True [True]\n\
         all: Ok([30, 10, 20]) True\n\
         first: Ok(\"quick\")\n\
         limits: True True True\n\
         a stop waits to finish: [True, True]\n\
         at most: True {left: 0, most: 3, open: 0, ran: 20}\n\
         abandoned: True\n",
        "{}",
        ran.stderr
    );
}

/// Two of the programs are wrong in some order, which the search finds.
#[test]
fn every_order_finds_what_is_wrong_in_one() {
    let ran = support::faun(&["run"], &at_root("examples/tasks/orders.fn"), &[], b"");
    let lines: Vec<_> = ran.stdout.lines().collect();
    let [failure, _, passes, _, late, _, once, _] = lines[..] else {
        panic!("{}{}", ran.stdout, ran.stderr);
    };
    assert!(
        failure.starts_with("A watch that takes a stop"),
        "{failure}"
    );
    assert!(passes.starts_with("The same, which passes"), "{passes}");
    assert!(late.starts_with("Two that read a count"), "{late}");
    assert!(once.starts_with("Two that change a count"), "{once}");
    let is_right = |at: usize| lines[at] == "  right in every order";
    assert_eq!(
        [1, 3, 5, 7].map(is_right),
        [false, true, false, true],
        "{}",
        ran.stdout
    );
}

/// Without a word it would look like a program that hangs.
#[test]
fn task_that_ignores_its_stop_ends_the_program() {
    let source = "import faun.host {Host, both!}

        main!(host) -> (
          _ = both!(|_| Error(Over), |_| ignore!(host))
          host.exit!(0)
        )

        ignore! : Host => Result({}, _)
        ignore!(host) -> (
          _ = host.monotonic_clock.sleep!(Duration.of_milliseconds(1))
          ignore!(host)
        )";
    let package = Package::new("task-ignores-stop", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(253), "{}", ran.stderr);
    let reason = "a task goes on though it was told to stop\n";
    assert!(ran.stderr.ends_with(reason), "{}", ran.stderr);
}
