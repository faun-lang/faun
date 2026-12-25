//! Tests of loops that never end, or that the compiler can't show to end.
//!
//! If a loop builds a list that is longer than its target can hold, no path
//! leaves the loop. The program stops there, so nothing after the loop is
//! lowered.

use std::process::{Command, Stdio};
use std::time::Duration;

use crate::support::{MACHINES, Package, Ran, faun};

/// Each entry builds a list of length `n` under a condition that makes `n` too
/// long for a 16-bit word. The second string is what the program prints if `n`
/// is five.
const GUARDED: [(&str, &str); 5] = [
    ("if n == 65535 then List.range(n).size() else 0", "0"),
    ("if n >= 65536 then List.range(n).size() else 0", "0"),
    ("if n == 98304 then List.range(n).sum() else n", "5"),
    (
        "if n == 70000 then (if args.size() == 1 then List.range(n * 3).map(|x| 7) else \
         List.range(n + 1).map(|x| 9)).get(n).ok_or(3) else 0",
        "0",
    ),
    (
        "if (n is (
            98304 then List.range(n).map(|x| True).get(1).ok_or(False)
            _ then False
        )) then 0 else 1",
        "1",
    ),
];

#[test]
fn builds_past_loop_that_never_leaves() {
    for (guarded, expected) in GUARDED {
        let package = Package::new(
            "unending-loop",
            &format!(
                "import faun.host {{Host}}\n\n\
                 main!(host) -> (\n  \
                 args = host.args!()\n  n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)\n  \
                 v = {guarded}\n  \
                 host.println!(\"${{v}}\")\n  \
                 host.exit!(0)\n\
                 )\n"
            ),
        );
        for target in MACHINES {
            let lowered = faun(
                &["emit", "--target", target, "machine"],
                &package.entry(),
                &[],
                b"",
            );
            assert_eq!(
                lowered.status,
                Some(0),
                "{target}, {guarded}: {}",
                lowered.stderr
            );
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), &["5"], b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected),
                "{target}, {guarded}: {stderr}"
            );
        }
    }
}

/// Programs with an effect that depends on a loop. The loop never ends if the
/// program is run without arguments, even where the compiler knows what the
/// loop would return.
const HELD_BACK: [(&str, &str); 10] = [
    (
        "tested",
        "approve : Nat -> Bool
approve(0) -> True
approve(n) -> approve(n + 2)

main!(host) -> if approve(host.args!().size()) then host.exit!(7) else host.exit!(8)
",
    ),
    (
        "passed",
        "approve : Nat -> Nat
approve(0) -> 7
approve(n) -> approve(n + 2)

main!(host) -> host.exit!(U8.wrap(approve(host.args!().size())))
",
    ),
    (
        "result-ok",
        "checked : Nat -> Result(Nat, [Refused])
checked(0) -> Ok(7)
checked(n) -> checked(n + 2)

main!(host) -> checked(host.args!().size()) is (
  Ok(code) then host.exit!(U8.wrap(code))
  Error(_) then host.exit!(8)
)
",
    ),
    (
        "range",
        "settled : (Nat, Nat) -> Nat
settled(0, n) -> n
settled(at, n) -> settled(at + 2, n)

main!(host) -> (
  size = host.args!().size()
  if settled(size, size % 5) < 100 then host.exit!(7) else host.exit!(8)
)
",
    ),
    (
        "mutual",
        "even : Nat -> Bool
even(0) -> True
even(n) -> odd(n + 1)

odd : Nat -> Bool
odd(n) -> even(n + 1)

main!(host) -> if even(host.args!().size()) then host.exit!(7) else host.exit!(8)
",
    ),
    (
        "halt-line",
        "spin! : Nat => {}
spin!(0) -> {}
spin!(n) -> spin!(n + 2)

main!(host) -> (
  spin!(host.args!().size())
  host.exit!(7)
)
",
    ),
    (
        "halt",
        "halt! : {} => []
halt!(_) -> halt!({})

main!(host) -> if host.args!().size() == 1 then halt!({}) else host.exit!(7)
",
    ),
    (
        "never",
        "stuck : Nat -> []
stuck(n) -> stuck(n + 1)

main!(host) -> (
  if host.args!().size() == 1 return stuck(0)
  host.exit!(7)
)
",
    ),
    (
        "searched",
        "spin : Nat -> Nat
spin(0) -> 1
spin(n) -> spin(n + 2)

main!(host) -> (
  size = host.args!().size()
  xs = [0, size, size]
  if xs.map(spin).any(|x| x == 2) then host.exit!(7) else host.exit!(1)
)
",
    ),
    (
        "used-later",
        "count : (Nat, Nat) -> Nat
count(0, seen) -> seen
count(n, seen) -> count(n + 2, seen + 1)

main!(host) -> (
  seen = count(host.args!().size(), 0)
  host.println!(\"${seen}\")
  host.exit!(7)
)
",
    ),
];

#[test]
fn runs_no_effect_that_depends_on_an_endless_loop() {
    let running: Vec<_> = HELD_BACK
        .iter()
        .map(|(name, source)| {
            let package = Package::new(&format!("held-back-{name}"), source);
            let program = package.root().join("program");
            let built = faun(
                &["build", "-o", program.to_str().unwrap()],
                &package.entry(),
                &[],
                b"",
            );
            assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
            let child = Command::new(program)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .spawn()
                .unwrap();
            (name, package, child)
        })
        .collect();
    std::thread::sleep(Duration::from_secs(1));
    for (name, _package, mut child) in running {
        let ended = child.try_wait().unwrap();
        child.kill().ok();
        child.wait().unwrap();
        assert!(ended.is_none(), "{name}: {ended:?}");
    }
}

#[test]
fn keeps_an_endless_loop_on_every_target() {
    for (name, source) in HELD_BACK {
        let package = Package::new(&format!("kept-{name}"), source);
        for target in MACHINES {
            let machine = machine(&package, target);
            assert!(
                machine.contains("  # may hang\n"),
                "{target}, {name}: {machine}"
            );
        }
    }
}

fn machine(package: &Package, target: &str) -> String {
    let emitted = faun(
        &["emit", "--target", target, "machine"],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(emitted.status, Some(0), "{target}: {}", emitted.stderr);
    emitted.stdout
}

/// Returns how many loops and calls a program keeps to evaluate `walk`. A range
/// shows that the result of `walk` decides nothing.
fn kept(name: &str, walk: &str) -> usize {
    loops_and_calls(name, walk) - loops_and_calls("no-loop", "walk : Nat -> Nat\nwalk(n) -> n")
}

fn loops_and_calls(name: &str, walk: &str) -> usize {
    let package = Package::new(
        name,
        &format!(
            "{walk}\n\nmain!(host) -> if walk(host.args!().size()) % 3 < 3 \
             then host.exit!(0) else host.exit!(1)\n"
        ),
    );
    let machine = machine(&package, MACHINES[0]);
    let start = machine
        .split("\n\n# ")
        .find(|function| function.contains("start main!\n"));
    let words = start.expect("the start").split_whitespace();
    words
        .filter(|&word| word == "loop" || word == "call")
        .count()
}

#[test]
fn leaves_out_an_unread_loop_that_is_seen_to_end() {
    let walk = "walk : Nat -> Nat\nwalk(n) -> down(n, 0)\n\ndown : (Nat, Nat) -> Nat\n\
                down(0, sum) -> sum\ndown(n, sum) -> down(n - 1, sum * n + 1)";
    assert_eq!(kept("counted-down", walk), 0);
}

#[test]
fn keeps_an_unread_loop_that_may_never_end() {
    keeps_each(&[
        (
            "unbounded",
            "walk : Nat -> Nat\nwalk(0) -> 1\nwalk(n) -> walk(n + 2)",
        ),
        (
            "bound-moves",
            "walk : Nat -> Nat\nwalk(n) -> up(0, n)\n\nup : (Nat, Nat) -> Nat\n\
             up(at, end) -> if at < end then up(at + 1, end + 1) else at",
        ),
        (
            "one-path-stays",
            "walk : Nat -> Nat\nwalk(n) -> down(n, n)\n\ndown : (Nat, Nat) -> Nat\n\
             down(0, m) -> m\ndown(n, m) -> if m % 3 == 1 then down(n, m) else down(n - 1, m + 1)",
        ),
        (
            "undone",
            "walk : Nat -> Nat\nwalk(n) -> trade(n, n)\n\ntrade : (Nat, Nat) -> Nat\n\
             trade(0, m) -> m\ntrade(n, 0) -> trade(n - 1, n)\n\
             trade(n, m) -> trade(n + 1, m - 1)",
        ),
    ]);
}

/// These loops do end, but the compiler looks only for a loop that counts down.
#[test]
fn keeps_an_unread_loop_that_is_not_seen_to_end() {
    keeps_each(&[
        (
            "counted-up",
            "walk : Nat -> Nat\nwalk(n) -> up(0, n, 0)\n\nup : (Nat, Nat, Nat) -> Nat\n\
             up(at, end, sum) -> if at < end then up(at + 1, end, sum * at + 1) else sum",
        ),
        (
            "halved",
            "walk : Nat -> Nat\nwalk(n) -> halved(n, 1)\n\nhalved : (Nat, Nat) -> Nat\n\
             halved(0, sum) -> sum\nhalved(n, sum) -> halved(n / 2, sum * n + 1)",
        ),
        (
            "rows-of-columns",
            "walk : Nat -> Nat\nwalk(n) -> grid(n, n, 0)\n\ngrid : (Nat, Nat, Nat) -> Nat\n\
             grid(0, _, sum) -> sum\ngrid(row, 0, sum) -> grid(row - 1, row, sum)\n\
             grid(row, column, sum) -> grid(row, column - 1, sum * column + row)",
        ),
        (
            "through-a-list",
            "walk : Nat -> Nat\nwalk(n) -> through(List.repeat(3, n), 0)\n\n\
             through : (List(Nat), Nat) -> Nat\nthrough(xs, at) -> xs.get(at) is (\n  \
             Ok(x) then through(xs.set(at, x * x + at), at + 1)\n  \
             Error(_) then xs.sum()\n)",
        ),
    ]);
}

fn keeps_each(walks: &[(&str, &str)]) {
    for (name, walk) in walks {
        assert_ne!(kept(name, walk), 0, "{name}");
    }
}
