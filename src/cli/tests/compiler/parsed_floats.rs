//! A float read from decimal text: the digits of a short number are summed
//! in a machine word and rounded by one float multiplication or division,
//! and a longer number is rounded on naturals. Both are the nearest float.

use std::fmt::Write as _;

use crate::support::{self, Called, Package, Ran, faun, run_counting_calls};

/// A program printing the pattern each line of its input reads as, as an
/// `F64` and as an `F32`.
fn program() -> Package {
    Package::new(
        "parsed-floats",
        r#"
        show64 : Str -> Str
        show64(line) -> F64.from_str(line) is (
          Ok(x) then x.to_bits().to_nat().inspect()
          Error(Malformed) then "Malformed"
        )

        show32 : Str -> Str
        show32(line) -> F32.from_str(line) is (
          Ok(x) then x.to_bits().to_nat().inspect()
          Error(Malformed) then "Malformed"
        )

        main!(host) -> (
          host.stdin.read_lines!() is Ok(lines) else return host.exit!(1)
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

/// The line the program prints for `text`, by the host's own parsing, which
/// rounds a decimal once to the nearest float of either width.
fn expected(text: &str) -> String {
    let pattern64 = match text {
        "NaN" => Some(f64::NAN.to_bits()),
        _ => text.parse::<f64>().ok().map(f64::to_bits),
    };
    let pattern32 = match text {
        "NaN" => Some(f32::NAN.to_bits()),
        _ => text.parse::<f32>().ok().map(f32::to_bits),
    };
    match (pattern64, pattern32) {
        (Some(wide), Some(narrow)) => format!("{wide} {narrow}"),
        _ => "Malformed Malformed".to_owned(),
    }
}

/// Zeros of both signs, zeros before and after the digits, each spelling of
/// a sign, a point and an exponent, values past each end of the range, and
/// texts that are no number.
const SPELLINGS: [&str; 36] = [
    "NaN",
    "Infinity",
    "-Infinity",
    "0",
    "-0",
    "+0",
    "0.0",
    "-0.000",
    "0e5",
    "-0e-5",
    "0e400",
    "-0e-400",
    "23.75",
    "-23.75",
    "+23.75",
    ".5",
    "5.",
    "1.e5",
    "1E5",
    "1e+5",
    "1E-5",
    "0.1",
    "0.3",
    "0000000000000000000000001.5",
    "1.50000000000000000000000",
    "0.000000000000000000000015",
    "150000000000000000000000e-23",
    "1e400",
    "1e-400",
    "",
    ".",
    "+",
    "1e",
    "e5",
    "1.2.3",
    " 1",
];

/// Texts at the edges of the fast path of each width: digits at `2^53` and
/// `2^24` and beside them, over powers of ten up to the last exact one and
/// past it, both ways, and with a point among them.
fn edges() -> Vec<String> {
    let mut found = Vec::new();
    for limit in [1_u64 << 53, 1 << 24] {
        for digits in [limit - 1, limit, limit + 1] {
            for power in [0, 1, 9, 10, 11, 12, 21, 22, 23, 24] {
                found.push(format!("{digits}e{power}"));
                found.push(format!("-{digits}e-{power}"));
            }
            let written = digits.to_string();
            let (whole, fraction) = written.split_at(written.len() / 2);
            found.push(format!("{whole}.{fraction}"));
            found.push(format!("0.{written}"));
        }
    }
    found
}

/// A walk of decimals of one to twenty digits, most with a point and some
/// with an exponent of either sign.
fn walked() -> Vec<String> {
    let mut state: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = |below: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % below
    };
    let mut found = Vec::new();
    for _ in 0..300 {
        let count = 1 + next(20);
        let mut text: String = (0..count)
            .map(|_| char::from(b'0' + u8::try_from(next(10)).unwrap()))
            .collect();
        if next(3) > 0 {
            text.insert(usize::try_from(next(count + 1)).unwrap(), '.');
        }
        if next(3) == 0 {
            let sign = if next(2) == 0 { "" } else { "-" };
            write!(text, "e{sign}{}", next(30)).unwrap();
        }
        found.push(text);
    }
    found
}

fn texts() -> Vec<String> {
    let mut found = SPELLINGS.map(str::to_owned).to_vec();
    found.extend(edges());
    found.extend(walked());
    found
}

#[test]
fn every_text_reads_as_the_nearest_float() {
    let package = program();
    let mut input = String::new();
    let mut printed = String::new();
    for text in texts() {
        writeln!(input, "{text}").unwrap();
        writeln!(printed, "{}", expected(&text)).unwrap();
    }
    for run in support::runs_with_baseline(&["x86_64-linux", "wasm32-wasi"]) {
        let ran = faun(&run, &package.entry(), &[], input.as_bytes());
        assert_eq!(ran.status, Some(0), "{run:?}: {}", ran.stderr);
        for ((text, read), nearest) in texts().iter().zip(ran.stdout.lines()).zip(printed.lines()) {
            assert_eq!(read, nearest, "{run:?} reading {text:?}");
        }
        assert_eq!(ran.stdout.lines().count(), texts().len(), "{run:?}");
    }
    let evaluated = package.compile().run(input.as_bytes());
    assert!(
        evaluated.written == printed,
        "machine IR's evaluation differs"
    );
}

/// Calls of the routines that multiply, divide and shift a natural no word
/// contains.
fn wide_arithmetic(called: &Called) -> u64 {
    ["nat.mul", "nat.div", "nat.mod", "nat.shift_up"]
        .iter()
        .map(|routine| called.calls_to(routine))
        .sum()
}

#[test]
fn a_short_decimal_is_rounded_in_words() {
    // Digits below `2^24` over a power of ten up to `10^10` take the fast
    // path at both widths, where every number is a word or a float.
    let package = program();
    let short = run_counting_calls(&package.entry(), b"23.75\n-0.001\n16777215e10\n1e-10\n");
    assert_eq!(short.status, 0);
    assert_eq!(wide_arithmetic(&short), 0, "{short:?}");
}

#[test]
fn a_long_decimal_is_rounded_in_words() {
    // `10^23` is no `F64`, and the digits of the rest are past `2^53`. The
    // top 128 bits of the product decide each.
    let package = program();
    for text in ["1e-23", "0.30000000000000004", "9007199254740992e-22"] {
        let long = run_counting_calls(&package.entry(), format!("{text}\n").as_bytes());
        assert_eq!(long.written, format!("{}\n", expected(text)));
        assert_eq!(wide_arithmetic(&long), 0, "{text}: {long:?}");
    }
}

#[test]
fn a_decimal_128_bits_leave_open_is_rounded_on_naturals() {
    // The first is too small to be normal, and the second has more digits
    // than a word.
    let package = program();
    for text in ["5e-324", "123456789012345678901234567890e-22"] {
        let long = run_counting_calls(&package.entry(), format!("{text}\n").as_bytes());
        assert_eq!(long.written, format!("{}\n", expected(text)));
        assert!(wide_arithmetic(&long) > 0, "{text}: {long:?}");
    }
}
