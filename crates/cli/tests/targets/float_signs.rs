//! The sign operations of the standard floats act on the sign bit alone on
//! every target that computes floats, wherever their result goes: into its
//! pattern, and into arithmetic that holds it in a float register.

use crate::support::{Package, Ran, faun};

/// The 6502 image of any float arithmetic does not fit its 64 KiB.
const FLOAT_MACHINES: [&str; 2] = ["x86_64-linux", "wasm32-wasi"];

/// What each sign operation makes of each argument's pattern, doubled.
/// Each result is read only by the multiplication, so a target that holds
/// floats apart from words holds it as a float.
const SOURCE: &str = r#"
    import std.host {Host}

    main! : Host => []
    main!(host) -> (
      args = host.args!()
      args.drop(1).each!(|arg| (
        n = Str.from_ascii(arg).and_then(Nat.from_str).ok_or(0)
        x = FLOAT.of_bits(WORD.wrap(n))
        y = x * 1.5
        host.println!("${(y.abs() * 2.0).to_bits()} ${(y.neg() * 2.0).to_bits()} ${(FLOAT.copy_sign(y, 1.0) * 2.0).to_bits()} ${(FLOAT.copy_sign(y, -1.0) * 2.0).to_bits()}")
      ))
      host.exit!(0)
    )
    "#;

/// A Rust float standing for a Faun one.
trait Float: Copy + std::ops::Mul<Output = Self> + std::ops::Neg<Output = Self> {
    const ONE: Self;
    const ONE_AND_A_HALF: Self;
    const TWO: Self;
    fn of_pattern(pattern: u64) -> Self;
    fn abs(self) -> Self;
    fn copysign(self, sign: Self) -> Self;
    /// The pattern, with every NaN read as the canonical one.
    fn observed(self) -> u64;
}

impl Float for f64 {
    const ONE: Self = 1.0;
    const ONE_AND_A_HALF: Self = 1.5;
    const TWO: Self = 2.0;
    fn of_pattern(pattern: u64) -> Self {
        Self::from_bits(pattern)
    }
    fn abs(self) -> Self {
        self.abs()
    }
    fn copysign(self, sign: Self) -> Self {
        self.copysign(sign)
    }
    fn observed(self) -> u64 {
        if self.is_nan() {
            0x7ff8_0000_0000_0000
        } else {
            self.to_bits()
        }
    }
}

impl Float for f32 {
    const ONE: Self = 1.0;
    const ONE_AND_A_HALF: Self = 1.5;
    const TWO: Self = 2.0;
    fn of_pattern(pattern: u64) -> Self {
        Self::from_bits(u32::try_from(pattern).unwrap())
    }
    fn abs(self) -> Self {
        self.abs()
    }
    fn copysign(self, sign: Self) -> Self {
        self.copysign(sign)
    }
    fn observed(self) -> u64 {
        if self.is_nan() {
            0x7fc0_0000
        } else {
            u64::from(self.to_bits())
        }
    }
}

/// The line the program prints for `pattern`, as Rust's floats compute it.
fn expected<F: Float>(pattern: u64) -> String {
    let y = F::of_pattern(pattern) * F::ONE_AND_A_HALF;
    let results = [y.abs(), -y, y.copysign(F::ONE), y.copysign(-F::ONE)];
    let printed: Vec<_> = results
        .iter()
        .map(|&r| (r * F::TWO).observed().to_string())
        .collect();
    printed.join(" ")
}

fn check(float: &str, word: &str, patterns: &[u64], line: fn(u64) -> String) {
    let source = SOURCE.replace("FLOAT", float).replace("WORD", word);
    let package = Package::new("float-signs", &source);
    let passed: Vec<_> = patterns.iter().map(u64::to_string).collect();
    let passed: Vec<_> = passed.iter().map(String::as_str).collect();
    let expected: Vec<_> = patterns.iter().map(|&pattern| line(pattern)).collect();
    for target in FLOAT_MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &passed, b"");
        let printed: Vec<_> = stdout.lines().map(str::to_owned).collect();
        assert_eq!(
            (status, printed),
            (Some(0), expected.clone()),
            "{target}, {float}: {stderr}"
        );
    }
}

#[test]
fn f64_sign_operations_feed_arithmetic_on_every_float_target() {
    check(
        "F64",
        "U64",
        &[
            0xbff8_0000_0000_0000, // -1.5
            0x3ff8_0000_0000_0000, // 1.5
            0x8000_0000_0000_0000, // -0
            0,
            0xfff0_0000_0000_0000, // -inf
            0xffef_ffff_ffff_ffff, // the most negative finite
            0x8000_0000_0000_0001, // the least negative subnormal
            0xfff8_0000_0000_0001, // a negative NaN
        ],
        expected::<f64>,
    );
}

#[test]
fn f32_sign_operations_feed_arithmetic_on_every_float_target() {
    check(
        "F32",
        "U32",
        &[
            0xbfc0_0000, // -1.5
            0x3fc0_0000, // 1.5
            0x8000_0000, // -0
            0,
            0xff80_0000, // -inf
            0xff7f_ffff, // the most negative finite
            0x8000_0001, // the least negative subnormal
            0xffc0_0001, // a negative NaN
        ],
        expected::<f32>,
    );
}
