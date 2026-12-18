//! Tests that Barb bounds the magnitudes of floats: from constants, a
//! constant list's elements, a natural converted to a float, and a test of
//! a float's exponent field, through what each operation returns.

use crate::support::{Package, Ran, faun};

const HELPERS: &str = "\
import std.host {Host}

field : F64 -> U64
field(x) -> (x.to_bits() >> 52) & 0x7ff

table : List(U64)
table = [0x3ff0000000000000, 0x4000000000000000, 0xc010000000000000]
";

/// What `emit barb --facts` prints of a program of `HELPERS` and `rest`.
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

/// The magnitudes `emit barb --facts` gives the float operations of a
/// program whose `main!` prints `computed(x, y)` for floats it reads.
fn magnitudes(name: &str, computed: &str) -> Vec<String> {
    let rest = format!(
        "\
computed : (Nat, F64, F64) -> F64
computed(n, x, y) -> {computed}

main! : Host => []
main!(host) -> (
  args = host.args!()
  n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(1000)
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

/// A definition is passed the join of what its calls pass, here what a
/// test of the field leaves, and keeps it through the recursion that
/// passes it on unchanged.
#[test]
fn passes_a_definition_what_its_calls_pass() {
    let stdout = facts(
        "passed-magnitude",
        "\
repeated : (F64, Nat, F64) -> F64
repeated(x, n, s) -> if n == 0 then s else repeated(x, n - 1, s + x * 2.0)

main! : Host => []
main!(host) -> (
  args = host.args!()
  n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(1000)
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

/// The lines of `emit barb --facts` computing a product's error, of a
/// program whose `main!` prints `computed(x)` for a float it reads.
fn product_errors(name: &str, computed: &str) -> Vec<String> {
    let rest = format!(
        "\
computed : F64 -> F64
computed(x) -> {computed}

main! : Host => []
main!(host) -> (
  args = host.args!()
  n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(1000)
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

/// Both factors are normal and their exponents sum to within Dekker's
/// range, so lowering needs no test.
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

/// A factor up to `2^1024` can overflow Veltkamp's split, so the split is
/// left to lowering's test.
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
