//! Tests that the bounds of a program settle where a number is capped to
//! nothing: a number matched above the longest list, then used as a length.

use crate::support::{Exited, MACHINES, Package, Ran, faun, run_file};

/// The program the fuzzer found, cut down: in the arm, `n` as a length is
/// no number at all, built into `Kept` by the definition that reads it.
#[test]
fn builds_record_around_length_capped_to_nothing() {
    let package = Package::new(
        "capped-to-nothing",
        r#"
        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(7)
          _half = List.range((n / 2))
          kept = (n is (
            281474976710655 then List.range(n).map(|_| 1).fold([1].fold(Kept(0, n, 0), |state, _| (state is (
              Kept(before, _, after) then Kept(before, n, after)
              other then other
            ))), |state, _| state)
            _ then None
          ))
          host.println!("${kept}")
          host.exit!(0)
        )
        "#,
    );
    let expected = run_file(&package.entry(), b"");
    assert_eq!(
        expected,
        Exited {
            status: 0,
            written: "None\n".to_owned()
        }
    );
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {stderr}");
        assert_eq!(stdout, expected.written, "{target}");
    }
}
