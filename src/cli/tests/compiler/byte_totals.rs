//! Compares totals over a list of bytes with the same totals computed in Rust.
//! With AVX2, x86-64 computes them sixteen bytes at a time.

use std::fmt::Write as _;

use crate::support::{self, Package};

/// Each total is in its own function so that each gets its own loop.
const TOTALS: &str = r#"
import faun.host {Host}

sum : List(U8) -> Nat
sum(bytes) -> bytes.fold(0, |total, byte| total + byte.to_nat())

squares : List(U8) -> U32
squares(bytes) -> bytes.fold(U32.wrap(0), |total, byte| total + U32.of_u8(byte) * U32.of_u8(byte))

running : List(U8) -> (U32, U32)
running(bytes) -> bytes.fold((U32.wrap(1), U32.wrap(0)), |(low, high), byte| (
  low = low + U32.of_u8(byte)
  (low, high + low)
))

least : List(U8) -> U8
least(bytes) -> bytes.fold(255, |least, byte| least.min(byte))

most : List(U8) -> U8
most(bytes) -> bytes.fold(0, |most, byte| most.max(byte))

bits : List(U8) -> (U8, U8, U8)
bits(bytes) -> bytes.fold((255, 0, 0), |(all, some, odd), byte| (all & (byte | 3), some | (byte & 0x5a), odd ^ byte))

digits : List(U8) -> Nat
digits(bytes) -> bytes.fold(0, |total, byte| if byte >= 48 & byte <= 57 then total + 1 else total)

low : List(U8) -> Nat
low(bytes) -> bytes.fold(0, |total, byte| if byte < 100 then total + byte.to_nat() else total)

apart : (List(U8), List(U8)) -> Nat
apart(from, to) -> List.map2(from, to, |x, y| if x < y then y - x else x - y).fold(0, |total, byte| total + byte.to_nat())

product : (List(U8), List(U8)) -> Nat
product(from, to) -> List.map2(from, to, |x, y| x.to_nat() * y.to_nat()).sum()

report! : (Host, List(U8)) => {}
report!(host, bytes) -> (
  (low_sum, high_sum) = running(bytes)
  (all, some, odd) = bits(bytes)
  after = bytes.drop(1)
  host.println!("${sum(bytes)} ${squares(bytes)} ${low_sum} ${high_sum} ${least(bytes)} ${most(bytes)} ${all} ${some} ${odd} ${digits(bytes)} ${low(bytes)} ${apart(bytes, after)} ${product(bytes, after)}")
)

main!(host) -> (
  bytes = host.stdin.read_all!().ok_or([])
  if bytes.size() > 1000 then report!(host, bytes) else List.range(bytes.size() + 1).each!(|size| report!(host, bytes.keep(size)))
  host.exit!(0)
)
"#;

/// The line that the program prints for `bytes`.
fn line(bytes: &[u8]) -> String {
    let sum = |term: fn(u64) -> u64| bytes.iter().map(|&b| term(u64::from(b))).sum::<u64>();
    let pairs = || bytes.iter().zip(bytes.iter().skip(1));
    let (mut low, mut high) = (1_u32, 0_u32);
    let (mut all, mut some, mut odd) = (255, 0, 0);
    for &byte in bytes {
        low = low.wrapping_add(u32::from(byte));
        high = high.wrapping_add(low);
        all &= byte | 3;
        some |= byte & 0x5a;
        odd ^= byte;
    }
    let mut line = String::new();
    writeln!(
        line,
        "{} {} {low} {high} {} {} {all} {some} {odd} {} {} {} {}",
        sum(|b| b),
        sum(|b| b * b) % (1 << 32),
        bytes.iter().min().unwrap_or(&255),
        bytes.iter().max().unwrap_or(&0),
        bytes.iter().filter(|b| b.is_ascii_digit()).count(),
        sum(|b| if b < 100 { b } else { 0 }),
        pairs()
            .map(|(&x, &y)| u64::from(x.abs_diff(y)))
            .sum::<u64>(),
        pairs()
            .map(|(&x, &y)| u64::from(x) * u64::from(y))
            .sum::<u64>(),
    )
    .unwrap();
    line
}

#[test]
fn totals_match_the_hosts_at_every_short_length_and_past_the_longest_run() {
    let package = Package::new("byte-totals", TOTALS);
    let mixed: Vec<u8> = (0..70_u32)
        .map(|at| u8::try_from(at * at * 31 / 7 % 256).unwrap())
        .collect();
    let every: String = (0..=mixed.len()).map(|size| line(&mixed[..size])).collect();
    assert_eq!(package.compile().run(&mixed).written, every);
    // Bytes of 255 fill the lanes fastest, and the list is long enough for more
    // than two runs.
    let long = vec![255; (2 << 19) + 77];
    for (input, expected) in [(&mixed, every), (&long, line(&long))] {
        for run in support::runs_with_baseline(&["x86_64-linux"]) {
            let ran = support::faun(&run, &package.entry(), &[], input);
            assert_eq!(
                (ran.status, &ran.stdout),
                (Some(0), &expected),
                "{run:?}: {}",
                ran.stderr
            );
        }
    }
}
