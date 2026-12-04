//! What the 6502 does to a loop, held to what WebAssembly prints.
//!
//! The 6502's code generator works a loop's next values out in their
//! parameters' places, keeps what a loop reads out of the frame in a
//! zero-page pair, reads a count never past 255 as a byte, and reaches a
//! list's elements through a pair and `Y`. Each turns on what a loop
//! counts to and how wide what it reads is, so each program here is run at
//! the sizes where that changes: no elements, one, the last a byte counts,
//! the first it does not, and past it.
mod support;

use std::fmt::Write as _;
use support::{Package, faun};

/// What `source` prints handed `argument`, on WebAssembly and on the 6502,
/// which must be the same thing.
fn printed_alike(package: &Package, argument: &str) -> String {
    let run = |target: &str| {
        let (status, printed, said) = faun(
            &["run", "--target", target],
            &package.entry(),
            &[argument],
            b"",
        );
        assert_eq!(status, Some(0), "{target} given {argument}: {said}");
        printed
    };
    let (expected, printed) = (run("wasm32-wasi"), run("mos6502-sim65"));
    assert_eq!(printed, expected, "given {argument}");
    printed
}

/// Bytes filled in place and added up, by a count that is the index: at
/// 256 elements the count reaches 256 only on the way out, and past that
/// it is no byte at all.
#[test]
fn a_list_filled_and_summed_counts_alike_at_every_length() {
    let package = Package::new(
        "loops-fill",
        r#"fill : (List(U8), Nat, U8) -> List(U8)
        fill(bytes, at, _) if at >= bytes.len() -> bytes
        fill(bytes, at, seed) -> fill(bytes.put(at, U8.wrap(at) * 7 + seed), at + 1, seed)

        total : (List(U8), Nat, U16) -> U16
        total(bytes, at, sum) if at >= bytes.len() -> sum
        total(bytes, at, sum) -> total(bytes, at + 1, sum + U16.wrap(bytes.get(at).ok_or(0)))

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          filled = fill(List.repeat(0, n), 0, U8.wrap(n))
          printed = host.println!("${total(filled, 0, 0)} ${filled.get(n - 1).ok_or(0)}")
          host.exit!(0)
        )"#,
    );
    let mut seen = Vec::new();
    for length in ["0", "1", "2", "100", "255", "256", "257", "300"] {
        seen.push(printed_alike(&package, length));
    }
    // 256 bytes of `at * 7 + 0` add up to 32,640, and the last is 249.
    assert_eq!(seen[5], "32640 249\n");
}

/// A byte counted to a limit and summed, the count and the sum each
/// worked out where its parameter lives.
#[test]
fn a_count_to_a_limit_sums_alike_at_every_limit() {
    let package = Package::new(
        "loops-count",
        r#"below : (U8, U8, U16) -> U16
        below(at, limit, sum) if at >= limit -> sum
        below(at, limit, sum) -> below(at + 1, limit, sum + U16.wrap(at))

        rounds : (Nat, U8, U16) -> U16
        rounds(0, _, sum) -> sum
        rounds(Succ(left), limit, sum) -> rounds(left, limit, below(0, limit, sum))

        main!(host) -> (
          limit = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          printed = host.println!("${rounds(3, U8.wrap(limit), 0)}")
          host.exit!(0)
        )"#,
    );
    for limit in ["0", "1", "2", "200", "255"] {
        printed_alike(&package, limit);
    }
}

/// A byte multiplied by every number a byte can be, each known before the
/// program runs, which the 6502 doubles and adds for.
#[test]
fn a_byte_times_each_known_number_is_the_same_byte() {
    let mut source = String::from("mix : U8 -> U8\n        mix(x) -> (\n          t1 = x\n");
    for by in 2..=255 {
        writeln!(source, "          t{by} = t{}.xor(x * {by})", by - 1).unwrap();
    }
    source.push_str(
        r#"          t255
        )

        main!(host) -> (
          x = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          printed = host.println!("${mix(U8.wrap(x))}")
          host.exit!(0)
        )"#,
    );
    let package = Package::new("loops-times", &source);
    for byte in ["0", "1", "2", "3", "85", "127", "128", "170", "200", "255"] {
        printed_alike(&package, byte);
    }
}

/// Records moved in place, their four fields read and written one after
/// another: at 64 records the fourth field of the last lies 255 bytes
/// from the list's start, and past that no byte reaches it.
#[test]
fn records_moved_in_place_land_alike_at_every_length() {
    let package = Package::new(
        "loops-records",
        r#"step : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        step(thing) -> turned({x: thing.x + thing.dx, y: thing.y + thing.dy, *thing})

        turned : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned(thing) if thing.x >= 240 | thing.x < 8 -> {dx: 0 - thing.dx, *thing}
        turned(thing) -> thing

        frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(step), left)

        made : (Nat, Nat, List({x: U8, y: U8, dx: U8, dy: U8})) -> List({x: U8, y: U8, dx: U8, dy: U8})
        made(at, most, things) if at >= most -> things
        made(at, most, things) -> made(at + 1, most, things.append({x: U8.wrap(at * 13 + 20), y: U8.wrap(at * 11 + 20), dx: U8.wrap(at % 3 + 1), dy: U8.wrap(at % 2 + 1)}))

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          things = frames(made(0, n, []), 5)
          printed = host.println!("${things.fold(0, |sum, thing| sum + thing.x + thing.y + thing.dx)}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "16", "63", "64", "65", "90"] {
        printed_alike(&package, length);
    }
}
