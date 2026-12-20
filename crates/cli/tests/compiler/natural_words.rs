//! A natural a loop carries is a machine word wherever its range is proven
//! to fit one, and exact everywhere else.
//!
//! A position stepped under a guard comparing it with a list's length, and a
//! count below a constant joined to another test by `&`, cost what the same
//! loop over `U64` costs. A natural whose guard is no length crosses every
//! word width and stays the number it is, on every target.

use crate::support::{Counted, MACHINES, Package, Ran, faun, run_counting_fuel};
use std::process::Command;

struct Measured {
    printed: String,
    fuel: u64,
}

fn measure_fuel(package: &Package, steps: usize) -> Measured {
    let input: Vec<u8> = (0..steps)
        .map(|at| u8::try_from(at * 7 % 13).unwrap())
        .collect();
    let Counted {
        status,
        written,
        fuel,
    } = run_counting_fuel(&package.entry(), &input);
    assert_eq!(status, 0);
    Measured {
        printed: written.trim().to_owned(),
        fuel,
    }
}

fn measure_byte_cost(package: &Package) -> Measured {
    let Measured { fuel: first, .. } = measure_fuel(package, 200);
    let Measured {
        printed,
        fuel: second,
    } = measure_fuel(package, 300);
    Measured {
        printed,
        fuel: (second - first) / 100,
    }
}

fn build_walking_program(name: &str, source: &str) -> Package {
    Package::new(
        name,
        &format!(
            r#"
            {source}

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> "${{walk(input.stdin)}}"

            main!(host) -> host.run_stdin!(app)
            "#
        ),
    )
}

fn assert_as_cheap(name: &str, slack: u64, natural: &str, workaround: &str) {
    let Measured {
        printed: natural_printed,
        fuel: natural_byte,
    } = measure_byte_cost(&build_walking_program(name, natural));
    let Measured {
        printed: workaround_printed,
        fuel: workaround_byte,
    } = measure_byte_cost(&build_walking_program(&format!("{name}-u64"), workaround));
    assert_eq!(natural_printed, workaround_printed);
    assert!(
        natural_byte * 100 <= workaround_byte * (100 + slack),
        "a byte cost {natural_byte} fuel written naturally and {workaround_byte} over U64"
    );
}

#[test]
fn index_below_length() {
    // `at + 2 < input.len()` bounds `at` itself, and the walk passes `at + 1`
    // on only there, so every position is below the length.
    assert_as_cheap(
        "guarded-position",
        3,
        r"
        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at + 2 >= input.len() return total
          step(input, at + 1, total + input.get(at).ok_or(0).to_nat() + input.get(at + 2).ok_or(0).to_nat())
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        step : (List(U8), U64, Nat) -> Nat
        step(input, at, total) -> (
          if (at + 2).to_nat() >= input.len() return total
          step(input, at + 1, total + input.get(at.to_nat()).ok_or(0).to_nat() + input.get((at + 2).to_nat()).ok_or(0).to_nat())
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, U64.wrap(0), 0)
        ",
    );
}

#[test]
fn drop_below_length() {
    // `at < input.len()` holds where the walk drops `at`, so Barb bounds
    // the count and the drop reads it as that number.
    assert_as_cheap(
        "guarded-drop",
        3,
        r"
        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          rest = input.drop(at)
          step(input, at + 1, total + rest.get(0).ok_or(0).to_nat() + rest.len())
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        step : (List(U8), U64, Nat) -> Nat
        step(input, at, total) -> (
          if at.to_nat() >= input.len() return total
          rest = input.drop(at.to_nat())
          step(input, at + 1, total + rest.get(0).ok_or(0).to_nat() + rest.len())
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, U64.wrap(0), 0)
        ",
    );
}

#[test]
fn count_to_stop() {
    // `spread(48, sum)` stops the count at 48, so a count past that clause is
    // 47 or less and one more is 48 or less again. Only a bound that stops at
    // 48 on its way up shows this.
    assert_as_cheap(
        "counted-up-to",
        3,
        r"
        spread : (Nat, Nat) -> Nat
        spread(48, sum) -> sum
        spread(at, sum) -> spread(at + 1, (sum + at * 7) % 251)

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + spread(0, input.get(at).ok_or(0).to_nat()))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        spread : (U64, Nat) -> Nat
        spread(48, sum) -> sum
        spread(at, sum) -> spread(at + 1, (sum + at.to_nat() * 7) % 251)

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + spread(U64.wrap(0), input.get(at).ok_or(0).to_nat()))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
    );
}

#[test]
fn table_symbol() {
    // `bases.get(symbol + 1).ok_or(value + 1) <= value` holds only where the
    // get found an element, because the default is more than `value`. So the
    // symbol passed on is below the table's length.
    assert_as_cheap(
        "table-symbol",
        3,
        r"
        bases : List(Nat)
        bases = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]

        symbol_of : (Nat, Nat) -> Nat
        symbol_of(value, symbol) if bases.get(symbol + 1).ok_or(value + 1) <= value then symbol_of(value, symbol + 1)
        symbol_of(_, symbol) -> symbol

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + symbol_of(input.get(at).ok_or(0).to_nat() * 20, 0))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        bases : List(Nat)
        bases = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]

        symbol_of : (Nat, U64) -> Nat
        symbol_of(value, symbol) if bases.get((symbol + 1).to_nat()).ok_or(value + 1) <= value then symbol_of(value, symbol + 1)
        symbol_of(_, symbol) -> symbol.to_nat()

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + symbol_of(input.get(at).ok_or(0).to_nat() * 20, U64.wrap(0)))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
    );
}

#[test]
fn compare_lookups_unbuilt() {
    // `input.get(a) == input.get(b)` compares two `Result`s. Evaluated where
    // each is destructured, it builds nothing and costs what comparing the
    // two bytes found costs.
    assert_as_cheap(
        "lookups-compared",
        3,
        r"
        agree : (List(U8), Nat, Nat, Nat) -> Nat
        agree(input, a, count, most) if count < most & input.get(a + count) == input.get(count) then
          agree(input, a, count + 1, most)
        agree(_, _, count, _) -> count

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + agree(input, at, 0, (input.len() - at).min(8)))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        agree : (List(U8), Nat, Nat, Nat) -> Nat
        agree(input, a, count, most) if count < most & input.get(a + count).ok_or(0) == input.get(count).ok_or(0) then
          agree(input, a, count + 1, most)
        agree(_, _, count, _) -> count

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + agree(input, at, 0, (input.len() - at).min(8)))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
    );
}

#[test]
fn record_keeps_guard_bound() {
    // `flush(writer) -> writer` is reached only where `count >= 8` failed,
    // so the writer it returns has a count below 8, as one rebuilt from its
    // fields does, and what is shifted by it is a word.
    assert_as_cheap(
        "record-past-a-guard",
        3,
        r"
        Writer = {bits: Nat, count: Nat, total: Nat}

        flush : Writer -> Writer
        flush({bits, count, total}) if count >= 8 then flush({bits: bits / 256, count: count - 8, total: total + bits % 256})
        flush(writer) -> writer

        put : (Writer, Nat) -> Writer
        put({bits, count, total}, value) -> flush({bits: bits % 256 + value.shift_left(count), count: count + 3, total})

        step : (List(U8), Nat, Writer) -> Nat
        step(input, at, writer) -> (
          if at >= input.len() return writer.total
          step(input, at + 1, put(writer, input.get(at).ok_or(0).to_nat() % 8))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, {bits: 0, count: 0, total: 0})
        ",
        r"
        Writer = {bits: Nat, count: Nat, total: Nat}

        flush : Writer -> Writer
        flush({bits, count, total}) if count >= 8 then flush({bits: bits / 256, count: count - 8, total: total + bits % 256})
        flush({bits, count, total}) -> {bits, count, total}

        put : (Writer, Nat) -> Writer
        put({bits, count, total}, value) -> flush({bits: bits % 256 + value.shift_left(count), count: count + 3, total})

        step : (List(U8), Nat, Writer) -> Nat
        step(input, at, writer) -> (
          if at >= input.len() return writer.total
          step(input, at + 1, put(writer, input.get(at).ok_or(0).to_nat() % 8))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, {bits: 0, count: 0, total: 0})
        ",
    );
}

#[test]
fn count_below_constant_and() {
    // `count < 16 & ...` is a `Bool` evaluated by a match: its `True` says
    // the first comparison held, so the count passed on is below 17.
    assert_as_cheap(
        "guarded-count",
        3,
        r"
        agree : (List(U8), Nat, Nat) -> Nat
        agree(input, at, count) if count < 16 & input.get(at + count).ok_or(0) == input.get(count).ok_or(0) then
          agree(input, at, count + 1)
        agree(_, _, count) -> count

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + agree(input, at, 0))
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
        r"
        agree : (List(U8), Nat, U64) -> U64
        agree(input, at, count) if count < 16 & input.get(at + count.to_nat()).ok_or(0) == input.get(count.to_nat()).ok_or(0) then
          agree(input, at, count + 1)
        agree(_, _, count) -> count

        step : (List(U8), Nat, Nat) -> Nat
        step(input, at, total) -> (
          if at >= input.len() return total
          step(input, at + 1, total + agree(input, at, U64.wrap(0)).to_nat())
        )

        walk : List(U8) -> Nat
        walk(input) -> step(input, 0, 0)
        ",
    );
}

#[test]
fn negate_in_word() {
    // `0 - w` on a `U64` is `(0 + 2^64) - w` modulo 2^64, whose sum is a
    // number known before the program runs: it is the word's own negation,
    // as `!w + 1` is, never a natural as wide as 2^64.
    assert_as_cheap(
        "word-negated",
        3,
        r"
        step : (List(U8), Nat, U64, U64) -> U64
        step(input, at, word, total) -> (
          if at >= input.len() return total
          next = word * 6364136223846793005 + U64.wrap(input.get(at).ok_or(0).to_nat())
          step(input, at + 1, next, total + (next & (0 - next)))
        )

        walk : List(U8) -> U64
        walk(input) -> step(input, 0, U64.wrap(1), U64.wrap(0))
        ",
        r"
        step : (List(U8), Nat, U64, U64) -> U64
        step(input, at, word, total) -> (
          if at >= input.len() return total
          next = word * 6364136223846793005 + U64.wrap(input.get(at).ok_or(0).to_nat())
          step(input, at + 1, next, total + (next & (!next + 1)))
        )

        walk : List(U8) -> U64
        walk(input) -> step(input, 0, U64.wrap(1), U64.wrap(0))
        ",
    );
}

fn assert_prints_everywhere(package: &Package, expected: &str) {
    for target in MACHINES {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, written.trim()),
            (Some(0), expected),
            "{target}: {said}"
        );
    }
}

fn compute_stepped_sum(start: u128, step: u128, limit: u128) -> String {
    let (mut at, mut sum, mut last) = (start, 0u128, start);
    while at + step <= limit {
        sum += at;
        last = at;
        at += step;
    }
    format!("{sum} {last}")
}

#[test]
fn unbounded_natural_exact() {
    // The limit is no list's length, so nothing bounds the position but the
    // natural it is: each walk starts a few steps below a word's top and
    // goes past it, which a position stored in a word would wrap.
    let package = Package::new(
        "crossing-words",
        r#"
        walk : (Nat, Nat, Nat, Nat) -> Str
        walk(at, limit, sum, last) -> (
          if at + 3 > limit return "${sum} ${last}"
          walk(at + 3, limit, sum + at, at)
        )

        main!(host) -> (
          args = host.args!()
          lift = args.len()
          lines = [16, 32, 64].map(|bits| walk(2.pow(bits) - 7 + lift, 2.pow(bits) + 8, 0, 0))
          host.println!(lines.join(" | "))
          host.exit!(0)
        )
        "#,
    );
    let expected: Vec<String> = [16u32, 32, 64]
        .iter()
        .map(|&bits| compute_stepped_sum((1u128 << bits) - 7 + 1, 3, (1u128 << bits) + 8))
        .collect();
    assert_prints_everywhere(&package, &expected.join(" | "));
}

#[test]
fn branch_narrows_natural() {
    // Below ten the branch proves `n` a digit, so the operation writing it out
    // reads it as one on every backend, not as the widest number a word pair
    // contains, which a 32-bit target splits in two and the 6502 in four.
    let package = Package::new(
        "branch-narrowed",
        r#"
        digits : (Nat, Nat) -> Nat
        digits(n, total) -> (
          if n < 10 return total + n % 10
          digits(n / 10, total + n % 10)
        )

        main!(host) -> (
          args = host.args!()
          host.println!("${digits(12345 + args.len(), 0)}")
          host.exit!(0)
        )
        "#,
    );
    assert_prints_everywhere(&package, "16");
    for target in MACHINES {
        let result = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["emit", "--target", target, "machine"])
            .arg(package.entry())
            .output()
            .unwrap();
        let machine = String::from_utf8_lossy(&result.stdout);
        assert!(machine.contains("to 0..9\n"), "{target}: {machine}");
        assert!(
            !machine.contains(&format!("to 0..{}\n", u64::MAX)),
            "{target}: {machine}"
        );
    }
}

#[test]
fn power_of_two_divide_shifts() {
    // `k` is read while the program runs: below the 16 bits of `x`, at them,
    // past them, and as a natural no word contains, whose power would never
    // finish being built.
    let package = Package::new(
        "power-of-two-divisor",
        r#"
        main!(host) -> (
          args = host.args!()
          lift = args.len()
          x = (1000 + lift) * 97 % 65536
          ks = [0, 1, 7, 15, 16, 17, 63, 64, 1000, 2.pow(64)].map(|k| k + lift - 1)
          lines = ks.map(|k| "${x / 2.pow(k)} ${x % 2.pow(k)}")
          host.println!(lines.join(" | "))
          host.exit!(0)
        )
        "#,
    );
    let x = 1001u128 * 97 % 65536;
    let expected: Vec<String> = [0u32, 1, 7, 15, 16, 17, 63, 64, 1000, u32::MAX]
        .iter()
        .map(|&k| {
            let (quotient, remainder) = if k < 16 {
                (x >> k, x & ((1 << k) - 1))
            } else {
                (0, x)
            };
            format!("{quotient} {remainder}")
        })
        .collect();
    assert_prints_everywhere(&package, &expected.join(" | "));
}

#[test]
fn power_of_two_divisor_unbuilt() {
    // `k` is known only while the program runs, so `2.pow(k)` is no constant,
    // and nothing else in the program multiplies. Built, the power would be
    // squared and multiplied in, a step for each bit of `k`.
    let package = Package::new(
        "power-of-two-unbuilt",
        r#"
        walk : (List(U8), Nat, Nat, Nat) -> Nat
        walk([], _, _, sum) -> sum
        walk([byte, *rest], k, x, sum) ->
          walk(rest, k, (x + byte.to_nat() + 7) % 65536, sum + x / 2.pow(k) + x % 2.pow(k))

        main!(host) -> (
          args = host.args!()
          k = args.len() + 3
          host.println!("${walk([5, 6, 7, 200], k, 1, 0)}")
          host.exit!(0)
        )
        "#,
    );
    assert_prints_everywhere(&package, "35");
    for target in MACHINES {
        let result = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["emit", "--target", target, "machine"])
            .arg(package.entry())
            .output()
            .unwrap();
        let machine = String::from_utf8_lossy(&result.stdout);
        assert!(!machine.contains(" = Mul "), "{target}: {machine}");
    }
}

#[test]
fn natural_shifts_by_digits() {
    // Each distance is read while the program runs. Moved up and back down,
    // a number is itself; moved down, it is its quotient.
    let package = Package::new(
        "natural-shifts",
        r#"
        main!(host) -> (
          args = host.args!()
          lift = args.len() - 1
          xs = [5, 65535, 4294967297, 2.pow(100) + 12345, 3.pow(90)].map(|x| x + lift)
          ks = [0, 1, 3, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 200, 2.pow(70)].map(|k| k + lift)
          lines = xs.map(|x| ks.map(|k| "${x >> k} ${(x << k.min(300)) >> k.min(300) == x}").join(" "))
          host.println!(lines.join(" | "))
          host.exit!(0)
        )
        "#,
    );
    let expected = compute_moved_lines();
    assert_prints_everywhere(&package, &expected.join(" | "));
}

/// The last distance replaces one that no immediate contains.
const DISTANCES: [u32; 16] = [
    0,
    1,
    3,
    15,
    16,
    17,
    31,
    32,
    33,
    63,
    64,
    65,
    127,
    128,
    200,
    u32::MAX,
];

fn compute_moved_lines() -> Vec<String> {
    use num_bigint::BigUint;
    let xs = [
        BigUint::from(5u8),
        BigUint::from(65535u32),
        BigUint::from(4_294_967_297u64),
        (BigUint::from(1u8) << 100u32) + 12345u32,
        BigUint::from(3u8).pow(90),
    ];
    xs.iter()
        .map(|x| {
            let moved = DISTANCES.map(|k| {
                let down = if k == u32::MAX {
                    BigUint::default()
                } else {
                    x >> k
                };
                format!("{down} True")
            });
            moved.join(" ")
        })
        .collect()
}

#[test]
fn bounded_dividend_divides_by_any_natural() {
    // Each position of a list is split by divisors read while the program
    // runs: zero, one, some below the list's length, one past it, and
    // naturals no word contains.
    let package = Package::new(
        "bounded-dividend",
        r#"
        split : (List(U8), Nat, Nat, Nat) -> Nat
        split(cells, by, at, sum) ->
          if at >= cells.len() then sum
          else split(cells, by, at + 1, (sum + at % by * 3 + at / by) % 65521)

        main!(host) -> (
          args = host.args!()
          lift = args.len()
          cells = List.range(40 + lift).map(|n| U8.wrap(n))
          divisors = [0, 1, 2, 7, 40, 41, 42, 1000, 2.pow(40), 2.pow(64), 2.pow(70)].map(|d| d + lift - 1)
          host.println!("${divisors.map(|by| split(cells, by, 0, 0))}")
          host.exit!(0)
        )
        "#,
    );
    let expected: Vec<String> = [0u128, 1, 2, 7, 40, 41, 42, 1000, 1 << 40, 1 << 64, 1 << 70]
        .iter()
        .map(|&by| {
            let sum = (0..41u128).fold(0, |sum, at| {
                let quotient = at.checked_div(by).unwrap_or(0);
                let remainder = at.checked_rem(by).unwrap_or(at);
                (sum + remainder * 3 + quotient) % 65521
            });
            sum.to_string()
        })
        .collect();
    assert_prints_everywhere(&package, &format!("[{}]", expected.join(", ")));
}

#[test]
fn unbounded_position_reads_a_list() {
    // Each position is a natural nothing bounds, so a read, a drop and a
    // replacement test it once against a power of two a word holds and
    // compare it as a word below that, and as a natural past it.
    let package = Package::new(
        "unbounded-positions",
        r#"
        probe : (List(Nat), Nat) -> Str
        probe(xs, at) -> "${xs.get(at).ok_or(99)}:${xs.drop(at).len()}:${xs.set(at, 7).sum()}"

        main!(host) -> (
          args = host.args!()
          lift = args.len()
          xs = List.range(5 + lift)
          positions = [0, 4, 5, 6, 2.pow(14), 2.pow(30), 2.pow(62), 2.pow(64)]
          printed = host.println!(positions.map(|at| probe(xs, at + lift - 1)).join(" "))
          host.exit!(0)
        )
        "#,
    );
    assert_prints_everywhere(
        &package,
        "0:6:22 4:2:18 5:1:17 99:0:15 99:0:15 99:0:15 99:0:15 99:0:15",
    );
}
