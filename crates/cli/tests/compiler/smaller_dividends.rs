//! Tests that a division whose dividend the bounds show below its divisor
//! is not computed: the remainder is the dividend and the quotient zero,
//! for a divisor read at run time as for a constant one.

use crate::support::{MACHINES, Package, Ran, faun};

/// The remainders and quotients `source` leaves after lowering, and its
/// status with `args` on each machine, which must all agree.
fn divisions(source: &str, runs: &[(&[&str], i32)]) -> usize {
    let package = Package::new("smaller-dividends", source);
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["emit", "barb", "--facts"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    assert!(stdout.contains("# divisor above dividend"), "{stdout}");
    for &(args, expected) in runs {
        for target in MACHINES {
            let run = faun(&["run", "--target", target], &package.entry(), args, b"");
            assert_eq!(
                run.status,
                Some(expected),
                "{target} {args:?}: {}",
                run.stderr
            );
        }
    }
    let Ran { status, stdout, .. } = faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0));
    stdout
        .lines()
        .filter(|line| {
            [" = Mod ", " = Div ", " = Down "]
                .iter()
                .any(|op| line.contains(op))
        })
        .count()
}

#[test]
fn keeps_an_index_below_a_length_read_at_run_time() {
    let source = "
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(5)
          j = Str.from_ascii(args.get(2).ok_or([])).and_then(Nat.from_str).ok_or(3)
          status = if j < n then j % n + j / n * 100 else 9
          host.exit!(U8.wrap(status))
        )
        ";
    let runs: &[(&[&str], i32)] = &[(&["7", "4"], 4), (&["4", "7"], 9), (&["1", "0"], 0)];
    assert_eq!(divisions(source, runs), 0);
}

#[test]
fn keeps_a_remainder_below_a_larger_constant() {
    let source = "
        main!(host) -> (
          args = host.args!()
          j = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(3)
          k = j % 8
          host.exit!(U8.wrap(k % 8 + k % 16 + k / 8 + k % 10))
        )
        ";
    let runs: &[(&[&str], i32)] = &[(&["3"], 9), (&["13"], 15), (&["23"], 21)];
    // Only `j % 8` is left, as a mask.
    assert_eq!(divisions(source, runs), 0);
}
