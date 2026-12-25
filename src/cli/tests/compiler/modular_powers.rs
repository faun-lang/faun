//! Tests that `x.pow(n) % m`, written as ordinary arithmetic, doesn't build the
//! full power.

use crate::support::{Counted, MACHINES, Package, Ran, faun, run_counting_fuel};

#[test]
fn reduces_large_powers_early() {
    let package = Package::new(
        "large-modular-power",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          byte = input.stdin.get(0).ok_or(0).to_nat()
          exp = 1000000000000000000000000000000 + byte
          modulus = 18446744073709551628 + byte
          wide = 18446744073709551631.pow(exp) % modulus
          small = 18446744073709551633.pow(exp) % 17
          a = U8.wrap(255).pow(exp)
          b = U16.wrap(65535).pow(exp)
          c = U32.wrap(4294967295).pow(exp)
          d = U64.wrap(18446744073709551615).pow(exp)
          "${wide} ${small} ${a.to_nat()} ${b.to_nat()} ${c.to_nat()} ${d.to_nat()}"
        )
        main!(host) -> host.run_stdin!(app)
        "#,
    );
    let Counted {
        status,
        written: output,
        ..
    } = run_counting_fuel(&package.entry(), &[1]);
    assert_eq!(status, 0);
    assert_eq!(
        output.trim(),
        "16538225414082135659 1 255 65535 4294967295 18446744073709551615"
    );
}

#[test]
fn keeps_other_arithmetic() {
    let package = Package::new(
        "modular-power-edges",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          base = input.stdin.get(0).ok_or(0).to_nat()
          exp = input.stdin.get(1).ok_or(0).to_nat()
          modulus = input.stdin.get(2).ok_or(0).to_nat()
          power = base.pow(exp)
          remainder = power % modulus
          other = if modulus == 0 then 1 else power
          direct = (base + 1).pow(exp) % modulus
          "${remainder} ${other} ${direct}"
        )
        main!(host) -> host.run_stdin!(app)
        "#,
    );
    let program = package.compile();
    for (input, expected) in [
        ([3, 4, 0], "81 1 256"),
        ([5, 0, 1], "0 1 0"),
        ([0, 0, 7], "1 1 1"),
        ([3, 4, 7], "4 81 4"),
    ] {
        let Counted {
            status,
            written: output,
            ..
        } = program.count_fuel(&input);
        assert_eq!(status, 0);
        assert_eq!(output.trim(), expected, "{input:?}");
    }
}

/// Moving a bit within a word is a shift, so the distance doesn't change the
/// cost.
#[test]
fn moves_bit_without_multiplying() {
    let package = Package::new(
        "moved-bit",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          places = input.stdin.get(0).ok_or(0).to_nat()
          wide = U64.wrap(1).shift_left(places)
          narrow = U32.wrap(1).shift_left(places)
          "${wide == 2} ${wide == 9223372036854775808} ${narrow == 2} ${narrow == 0}"
        )
        main!(host) -> host.run_stdin!(app)
        "#,
    );
    let program = package.compile();
    let run = |places: u8| program.count_fuel(&[places]);
    let [near, far, past] = [1, 63, 64].map(run);
    assert_eq!(near.written.trim(), "True False True False");
    assert_eq!(far.written.trim(), "False True False True");
    assert_eq!(past.written.trim(), "False False False True");
    assert!(far.fuel < near.fuel + 100, "{} {}", near.fuel, far.fuel);
}

/// Returns `base` to the power of `exponent`, modulo 2 to the power of `bits`.
fn power_modulo(base: u128, exponent: u128, bits: u32) -> u128 {
    let mask = (1 << bits) - 1;
    (0..exponent).fold(1 & mask, |power, _| (power * (base & mask)) & mask)
}

/// A program that prints powers of each argument `n`, and powers of three,
/// reduced modulo `m`.
fn powers_modulo(m: u128) -> Package {
    Package::new(
        "wide-modular-powers",
        &format!(
            "import faun.host {{Host}}\n\n\
             main!(host) -> (\n  \
             args = host.args!()\n  \
             args.drop(1).each!(|arg| (\n    \
             n = Nat.from_utf8(arg).ok_or(0)\n    \
             e = n % 97\n    \
             host.println!(\"${{n.pow(e % 4) % {m}}} ${{n.pow(3) % {m}}} \
             ${{3.pow(e) % {m}}} ${{(n.pow(e) % {m}).pow(2) % {m}}}\")\n  \
             ))\n  \
             host.exit!(0)\n\
             )\n"
        ),
    )
}

/// The line that [`powers_modulo`] prints for `n` when the modulus is 2 to the
/// power of `bits`.
fn expected_powers(n: u128, bits: u32) -> String {
    let e = n % 97;
    let power = power_modulo(n, e, bits);
    format!(
        "{} {} {} {}",
        power_modulo(n, e % 4, bits),
        power_modulo(n, 3, bits),
        power_modulo(3, e, bits),
        power_modulo(power, 2, bits)
    )
}

/// The modulus is a power of two that is wider than a 16-bit or 32-bit word and
/// isn't a whole number of words. Every target must give the same result.
#[test]
fn reduces_powers_modulo_wide_powers_of_two_on_every_target() {
    let arguments: [u128; 4] = [3, 0xffff_ffff, 13_648_691_821_763, u64::MAX.into()];
    let passed: Vec<_> = arguments.iter().map(u128::to_string).collect();
    let passed: Vec<_> = passed.iter().map(String::as_str).collect();
    std::thread::scope(|scope| {
        for bits in [17, 24, 33, 40, 47, 49, 63] {
            let passed = &passed;
            scope.spawn(move || {
                let package = powers_modulo(1 << bits);
                let expected: Vec<_> = arguments
                    .iter()
                    .map(|&n| expected_powers(n, bits))
                    .collect();
                for target in MACHINES {
                    let Ran {
                        status,
                        stdout,
                        stderr,
                    } = faun(&["run", "--target", target], &package.entry(), passed, b"");
                    let printed: Vec<_> = stdout.lines().map(str::to_owned).collect();
                    assert_eq!(
                        (status, printed),
                        (Some(0), expected.clone()),
                        "{target}, modulo 2^{bits}: {stderr}"
                    );
                }
            });
        }
    });
}
