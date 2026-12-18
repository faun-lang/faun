//! Tests that a count checked to be a list's length is read as that length
//! afterwards: it is checked once, and what follows holds a number known to
//! fit, not the unbounded one.

use crate::support::{Package, Ran, faun};

#[test]
fn checks_fused_range_length_once() {
    let package = Package::new(
        "checked-lengths",
        r#"
        ways : (Nat, Nat) -> Nat
        ways(_, 0) -> 1
        ways(size, rows) -> List.range(size).map(|column| ways(size, rows - 1) + column).sum()

        main!(host) -> (
          args = host.args!()
          printed = host.println!("${ways(args.len() + 2, 3)}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    // Three rows of three columns: 27 leaves, and 3 added at each of 13 nodes.
    assert_eq!((status, stdout.trim()), (Some(0), "66"));

    let Ran { stdout: barb, .. } = faun(&["emit", "barb"], &package.entry(), &[], b"");
    let checks = barb.matches("faun.as_length(").count();
    assert!(checks > 0, "the range is fused, so its length is checked");
    for definition in barb.split("\n\n") {
        let checked: Vec<&str> = definition
            .lines()
            .filter_map(|line| line.split_once(" = faun.as_length("))
            .map(|(result, _)| result.trim())
            .collect();
        for result in &checked {
            assert!(
                !definition.contains(&format!("faun.as_length({result})")),
                "{result} is checked again:\n{definition}"
            );
        }
    }
}

#[test]
fn checked_index_reaches_the_replacement_inside_update() {
    let package = Package::new(
        "checked-update",
        "
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(3)
          j = Str.from_ascii(args.get(2).ok_or([])).and_then(Nat.from_str).ok_or(1)
          xs = List.repeat(2, n)
          ys = if j < xs.len() then xs.update(j, |x| x + 7) else xs
          host.exit!(U8.wrap(ys.sum()))
        )
        ",
    );
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["emit", "barb", "--facts"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    assert!(stdout.contains("# index in bounds"), "{stdout}");
    for (n, j, expected) in [("3", "2", 13), ("3", "3", 6), ("0", "0", 0)] {
        let run = faun(&["run"], &package.entry(), &[n, j], b"");
        assert_eq!(run.status, Some(expected), "{}", run.stderr);
    }
}
