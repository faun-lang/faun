//! Tests that the bounds of a program settle if a number is capped to an empty
//! range. Here a number is matched with a value above the longest list and then
//! used as a length.

use crate::support::{Exited, MACHINES, Package, Ran, faun, run_file};

/// A program that the fuzzer found, cut down. In the arm, `n` is larger than
/// any length, so as a length its range is empty. The definition that reads it
/// builds it into `Kept`.
#[test]
fn builds_record_around_length_capped_to_nothing() {
    let package = Package::new(
        "capped-to-nothing",
        r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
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
