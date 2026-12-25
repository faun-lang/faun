//! Tests that a count is checked only once against the largest possible length
//! of a list. After the check, the code uses a number known to fit a word.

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
          host.println!("${ways(args.size() + 2, 3)}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    // Three rows of three columns give 27 leaves, and each of the 13 nodes adds
    // 3.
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
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
          j = Nat.from_utf8(args.get(2).ok_or([])).ok_or(1)
          xs = List.repeat(2, n)
          ys = if j < xs.size() then xs.update(j, |x| x + 7) else xs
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

/// A loop that reads a list backwards from its length never leaves the list, so
/// it needs no bounds check. If it starts one position further on, it does.
#[test]
fn a_walk_from_the_end_stays_within_the_list() {
    let tests = [(0, [0, 13]), (1, [1, 1])].map(|(past, expected)| {
        let package = Package::new(
            &format!("from-the-end-{past}"),
            &format!(
                "
                folded : (List(U8), U8, Nat) -> U8
                folded(_, out, 0) -> out
                folded(xs, out, at) -> if xs.get(at - 1) is Ok(x) then folded(xs, out * 3 + x, at - 1) else out + 1

                main!(host) -> (
                  bytes = host.args!().get(1).ok_or(\"abc\".to_utf8())
                  host.exit!(folded(bytes, 0, bytes.size() + {past}))
                )
                "
            ),
        );
        for (bytes, expected) in ["", "\u{1}\u{4}"].into_iter().zip(expected) {
            let run = faun(&["run"], &package.entry(), &[bytes], b"");
            assert_eq!(run.status, Some(expected), "{}", run.stderr);
        }
        let Ran { stdout, .. } = faun(&["emit", "machine"], &package.entry(), &[], b"");
        stdout.matches(" = Monus ").count()
    });
    assert_eq!(tests[0] + 1, tests[1]);
}

/// Joins two lists when only the length of the result is read, so the joined
/// list isn't built.
///
/// The lengths are one that fits every target, one just too large for a 16-bit
/// target, and one just too large for a 32-bit target.
#[test]
fn stops_where_an_unbuilt_join_is_too_long() {
    let joined = |half: &str| {
        Package::new(
            "unbuilt-join",
            &format!(
                r#"
                main!(host) -> (
                  n = host.args!().size()
                  half = List.repeat(n, n * 2.pow({half}))
                  host.println!("${{half.concat(half).size()}}")
                  host.exit!(0)
                )
                "#
            ),
        )
    };
    let targets = ["mos6502-sim65", "wasm32-wasi", "x86_64-linux"];
    for (half, longest) in [("8", "512"), ("15", "65536"), ("31", "4294967296")] {
        let package = joined(half);
        for (target, word) in targets.into_iter().zip([16, 32, 64]) {
            let ran = faun(&["run", "--target", target], &package.entry(), &[], b"");
            let fits = half.parse::<u32>().unwrap() + 1 < word;
            let expected = if fits {
                (Some(0), format!("{longest}\n"))
            } else {
                (Some(2), String::new())
            };
            assert_eq!((ran.status, ran.stdout), expected, "2^{half} on {target}");
        }
    }
}
