//! A loop no path leaves, because the list it builds is longer than its
//! target holds, is where the program stops: nothing after it is lowered.

use crate::support::{MACHINES, Package, Ran, faun};

/// A list as long as `n` under a condition that makes `n` too long for a
/// 16-bit word, and what each prints for an `n` of five.
const GUARDED: [(&str, &str); 5] = [
    ("if n == 65535 then List.range(n).len() else 0", "0"),
    ("if n >= 65536 then List.range(n).len() else 0", "0"),
    ("if n == 98304 then List.range(n).sum() else n", "5"),
    (
        "if n == 70000 then (if args.len() == 1 then List.range(n * 3).map(|x| 7) else \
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
                "import std.host {{Host}}\n\n\
                 main! : Host => []\n\
                 main!(host) -> (\n  \
                 args = host.args!()\n  n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(7)\n  \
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
