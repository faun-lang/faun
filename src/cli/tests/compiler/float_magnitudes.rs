//! Tests that Barb bounds the magnitudes of floats, as seen in what each
//! operation returns.
//!
//! The bounds come from constants, the elements of a constant list, a natural
//! converted to a float, and a test of a float's exponent field.

use crate::support::{Package, Ran, faun};

const HELPERS: &str = "\
field : F64 -> U64
field(x) -> (x.to_bits() >> 52) & 0x7ff

table : List(U64)
table = [0x3ff0000000000000, 0x4000000000000000, 0xc010000000000000]
";

/// Returns what `emit barb --facts` prints for a program made of `HELPERS` and
/// `rest`.
fn facts(name: &str, rest: &str) -> String {
    let package = Package::verbatim(name, &format!("{HELPERS}\n{rest}"));
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["emit", "barb", "--facts"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    stdout
}

/// Returns the magnitudes that `emit barb --facts` gives to the float
/// operations of a program. Its `main!` prints `computed(x, y)` for floats that
/// it reads.
fn magnitudes(name: &str, computed: &str) -> Vec<String> {
    let rest = format!(
        "\
computed : (Nat, F64, F64) -> F64
computed(n, x, y) -> {computed}

main!(host) -> (
  args = host.args!()
  n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(1000)
  x = F64.round_of_nat(n) * 0.37
  host.println!(computed(n, x, x * x).inspect())
  host.exit!(0)
)
"
    );
    let mut found: Vec<String> = facts(name, &rest)
        .lines()
        .filter_map(|line| Some(line.split_once("# binary64 ")?.1.to_owned()))
        .collect();
    found.sort();
    found.dedup();
    found
}

#[test]
fn narrows_a_float_by_a_test_of_its_exponent_field() {
    let found = magnitudes(
        "tested-field",
        "if field(x) < 1030 then x * 3.0 + 1.0 else 0.0",
    );
    assert!(
        found.contains(&"zero or subnormal or [2^-1022, 2^10)".to_owned()),
        "{found:?}"
    );
}

#[test]
fn leaves_a_float_that_another_test_reads() {
    let found = magnitudes(
        "other-field",
        "if field(y) < 1030 then x * 3.0 + 1.0 else 0.0",
    );
    assert!(
        !found.iter().any(|magnitude| magnitude.contains("2^10)")),
        "{found:?}"
    );
}

#[test]
fn counts_the_nan_a_root_returns() {
    let found = magnitudes("tested-root", "if field(x) < 1030 then x.sqrt() else 0.0");
    assert!(
        found.contains(&"zero or [2^-537, 2^5) or infinite or NaN".to_owned()),
        "{found:?}"
    );
}

#[test]
fn bounds_an_element_of_a_constant_list() {
    let found = magnitudes("listed-element", "F64.of_bits(table.get(n).ok_or(0)) * 0.5");
    assert!(
        found.contains(&"zero or [2^-1, 2^4)".to_owned()),
        "{found:?}"
    );
}

#[test]
fn bounds_a_natural_converted_to_a_float() {
    let found = magnitudes("converted-natural", "x");
    assert!(
        found.contains(&"zero or [2^0, 2^55)".to_owned()),
        "{found:?}"
    );
}

/// The bound of a parameter is the join of what all the calls pass. Here that
/// is what the test of the exponent field leaves. The recursion passes `x` on
/// unchanged, so the bound is kept.
#[test]
fn passes_a_definition_what_its_calls_pass() {
    let stdout = facts(
        "passed-magnitude",
        "\
repeated : (F64, Nat, F64) -> F64
repeated(x, n, s) -> if n == 0 then s else repeated(x, n - 1, s + x * 2.0)

main!(host) -> (
  args = host.args!()
  n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(1000)
  x = F64.round_of_nat(n) * 0.37
  y = if field(x) < 1030 then repeated(x, n, 0.0) else 0.0
  host.println!(y.inspect())
  host.exit!(0)
)
",
    );
    assert!(
        stdout.contains("# parameter v0: binary64 zero or subnormal or [2^-1022, 2^7)"),
        "{stdout}"
    );
}

/// Returns the lines of `emit barb --facts` that compute the error of a
/// product. The program's `main!` prints `computed(x)` for a float that it
/// reads.
fn product_errors(name: &str, computed: &str) -> Vec<String> {
    let rest = format!(
        "\
computed : F64 -> F64
computed(x) -> {computed}

main!(host) -> (
  args = host.args!()
  n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(1000)
  host.println!(computed(F64.round_of_nat(n) * 0.37).inspect())
  host.exit!(0)
)
"
    );
    facts(name, &rest)
        .lines()
        .filter(|line| line.contains("F64.product_error(v") && !line.contains(": F64"))
        .map(str::to_owned)
        .collect()
}

/// Both factors are normal, and the sum of their exponents is within Dekker's
/// range. So lowering doesn't have to add a test.
#[test]
fn proves_a_split_exact_where_both_factors_are_in_range() {
    let found = product_errors(
        "split-in-range",
        "if field(x) < 1100 then (if field(x) < 900 then 0.0 else x.product_error(3.0)) else 0.0",
    );
    assert!(
        !found.is_empty() && found.iter().all(|line| line.ends_with("# exact split")),
        "{found:?}"
    );
}

/// Veltkamp's split can overflow for a factor of up to `2^1024`, so lowering
/// has to add a test.
#[test]
fn leaves_a_split_whose_factor_can_be_too_large() {
    let found = product_errors(
        "split-past-range",
        "if field(x) < 900 then 0.0 else x.product_error(3.0)",
    );
    assert!(
        !found.is_empty() && !found.iter().any(|line| line.contains("exact split")),
        "{found:?}"
    );
}
