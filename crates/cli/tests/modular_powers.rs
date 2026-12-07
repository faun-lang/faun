//! Modular powers use the ordinary arithmetic spelling without building
//! the unreduced power.
mod support;

use support::{Counted, Package, run_counting_fuel};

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
          a = U8.of_nat(255).pow(exp)
          b = U16.of_nat(65535).pow(exp)
          c = U32.of_nat(4294967295).pow(exp)
          d = U64.of_nat(18446744073709551615).pow(exp)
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
        } = run_counting_fuel(&package.entry(), &input);
        assert_eq!(status, 0);
        assert_eq!(output.trim(), expected, "{input:?}");
    }
}

/// A bit moved up within a word is a shift, so however far it goes takes as
/// long.
#[test]
fn moves_bit_without_multiplying() {
    let package = Package::new(
        "moved-bit",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          places = input.stdin.get(0).ok_or(0).to_nat()
          wide = U64.of_nat(1).shift_left(places)
          narrow = U32.of_nat(1).shift_left(places)
          "${wide == 2} ${wide == 9223372036854775808} ${narrow == 2} ${narrow == 0}"
        )
        main!(host) -> host.run_stdin!(app)
        "#,
    );
    let run = |places: u8| run_counting_fuel(&package.entry(), &[places]);
    let [near, far, past] = [1, 63, 64].map(run);
    assert_eq!(near.written.trim(), "True False True False");
    assert_eq!(far.written.trim(), "False True False True");
    assert_eq!(past.written.trim(), "False False False True");
    assert!(far.fuel < near.fuel + 100, "{} {}", near.fuel, far.fuel);
}
