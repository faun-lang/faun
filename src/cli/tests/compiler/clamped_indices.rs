//! Tests loops that read a list at an index kept within it by `min` or `max`.
//!
//! A loop over floats works on several at a time while its indices advance
//! together, which they stop doing where `min` or `max` takes effect.

use crate::support::{Package, Ran, faun};

const SOURCE: &str = "
at : (List(F64), Nat) -> F64
at(xs, i) -> xs.get(i).ok_or(9.0)

below : (List(F64), Nat) -> List(F64)
below(ys, n) -> List.range(n).map(|k| at(ys, (k + 2).min(n - 1)) - at(ys, k))

above : (List(F64), Nat) -> List(F64)
above(ys, n) -> List.range(n).map(|k| at(ys, (k - 2).max(3)) - at(ys, k))

main!(host) -> host.run!(|_| List.range(21).map(|n| (
  ys = List.range(n + 2).map(|k| F64.round_of_nat(k * k))
  [below(ys, n), above(ys, n)].map(|l| l.inspect()).join(\" \")
)).join(\"\\n\"))
";

#[test]
fn a_clamped_index_stays_within_its_limit() {
    let expected: Vec<_> = (0..21u32)
        .map(|n| {
            let at = |i: u32| if i < n + 2 { f64::from(i * i) } else { 9.0 };
            let below: Vec<_> = (0..n).map(|k| at((k + 2).min(n - 1)) - at(k)).collect();
            let above: Vec<_> = (0..n)
                .map(|k| at(k.saturating_sub(2).max(3)) - at(k))
                .collect();
            format!("{below:?} {above:?}")
        })
        .collect();
    let package = Package::new("clamped", SOURCE);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {stderr}");
        assert_eq!(stdout.lines().collect::<Vec<_>>(), expected, "{target}");
    }
}
