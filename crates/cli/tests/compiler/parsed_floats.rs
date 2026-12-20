//! A float read from decimal text: the digits of a short number are summed
//! in a machine word, and those of a longer one as the natural they are.

use crate::support::{Package, Ran, faun};

/// A program printing the pattern each line of its input reads as, as an
/// `F64` and as an `F32`.
fn program() -> Package {
    Package::new(
        "parsed-floats",
        r#"
        show64 : Str -> Str
        show64(line) -> F64.from_str(line) is (
          Ok(x) then x.to_bits().to_nat().inspect()
          Err(Malformed) then "Malformed"
        )

        show32 : Str -> Str
        show32(line) -> F32.from_str(line) is (
          Ok(x) then x.to_bits().to_nat().inspect()
          Err(Malformed) then "Malformed"
        )

        main!(host) -> (
          host.stdin.lines!() is Ok(lines) else return host.exit!(1)
          host.print_lines!(lines.map(|line| "${show64(line)} ${show32(line)}"))
          host.exit!(0)
        )
        "#,
    )
}

/// The classes machine IR gives the parameters of the definition `name`.
fn parameter_classes(package: &Package, name: &str) -> String {
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(
        &["emit", "machine", "--only", name],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(status, Some(0), "{stderr}");
    let signature = stdout
        .lines()
        .find(|line| line.starts_with("fn ") && line.contains(&format!(" {name}(")))
        .unwrap_or_else(|| panic!("no {name} in {stdout}"));
    let (parameters, _) = signature.split_once(") -> ").unwrap();
    parameters.to_owned()
}

#[test]
fn digits_of_a_short_number_are_a_word() {
    // The loop passes its sum on only where `n < word_digits` held, so every
    // sum is below ten times that. Past it `parse_long_digits` takes over,
    // whose sum nothing bounds.
    let package = program();
    let short = parameter_classes(&package, "parse_digits");
    assert!(!short.contains("natural"), "{short}");
    let long = parameter_classes(&package, "parse_long_digits");
    assert!(long.contains("natural"), "{long}");
}
