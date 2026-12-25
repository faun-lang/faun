//! Checks that loops print the same on the 6502 as on WebAssembly.
//!
//! The 6502's code generator computes a loop's next values in the places of its
//! parameters, and keeps what the loop reads from the frame in a zero-page
//! pair. It reads a count that never passes 255 as a byte. It reaches a list's
//! elements through a pair and the `Y` register.
//!
//! Each choice depends on the loop's limit and on how wide its reads are. So
//! each program runs at the sizes where a choice changes: no elements, one, the
//! last count that fits a byte, the first that doesn't, and more.

use crate::support::{Package, Ran, faun};
use std::fmt::Write as _;

fn run_alike(package: &Package, argument: &str) -> String {
    let run = |target: &str| {
        let Ran {
            status,
            stdout: printed,
            stderr: said,
        } = faun(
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

/// With 256 elements, the count reaches 256 only when the loop ends. With more,
/// the count doesn't fit a byte.
#[test]
fn fill_and_sum() {
    let package = Package::new(
        "loops-fill",
        r#"fill : (List(U8), Nat, U8) -> List(U8)
        fill(bytes, at, _) if at >= bytes.size() then bytes
        fill(bytes, at, seed) -> fill(bytes.set(at, U8.wrap(at) * 7 + seed), at + 1, seed)

        total : (List(U8), Nat, U16) -> U16
        total(bytes, at, sum) if at >= bytes.size() then sum
        total(bytes, at, sum) -> total(bytes, at + 1, sum + U16.wrap(bytes.get(at).ok_or(0)))

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          filled = fill(List.repeat(0, n), 0, U8.wrap(n))
          host.println!("${total(filled, 0, 0)} ${filled.get(n - 1).ok_or(0)}")
          host.exit!(0)
        )"#,
    );
    let mut seen = Vec::new();
    for length in ["0", "1", "2", "100", "255", "256", "257", "300"] {
        seen.push(run_alike(&package, length));
    }
    // 256 bytes of `at * 7 + 0` add up to 32,640, and the last is 249.
    assert_eq!(seen[5], "32640 249\n");
}

#[test]
fn count_to_limit() {
    let package = Package::new(
        "loops-count",
        r#"import faun {Succ}

        below : (U8, U8, U16) -> U16
        below(at, limit, sum) if at >= limit then sum
        below(at, limit, sum) -> below(at + 1, limit, sum + U16.wrap(at))

        rounds : (Nat, U8, U16) -> U16
        rounds(0, _, sum) -> sum
        rounds(Succ(left), limit, sum) -> rounds(left, limit, below(0, limit, sum))

        main!(host) -> (
          args = host.args!()
          limit = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.println!("${rounds(3, U8.wrap(limit), 0)}")
          host.exit!(0)
        )"#,
    );
    for limit in ["0", "1", "2", "200", "255"] {
        run_alike(&package, limit);
    }
}

/// The 6502 has no multiply instruction, so it multiplies by a known number by
/// doubling and adding.
#[test]
fn multiply_by_constant() {
    let mut source = String::from("mix : U8 -> U8\n        mix(x) -> (\n          t1 = x\n");
    for by in 2..=255 {
        writeln!(source, "          t{by} = t{}.xor(x * {by})", by - 1).unwrap();
    }
    source.push_str(
        r#"          t255
        )

        main!(host) -> (
          args = host.args!()
          x = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.println!("${mix(U8.wrap(x))}")
          host.exit!(0)
        )"#,
    );
    let package = Package::new("loops-times", &source);
    for byte in ["0", "1", "2", "3", "85", "127", "128", "170", "200", "255"] {
        run_alike(&package, byte);
    }
}

/// In a list of 64 records, the fourth field of the last record is 255 bytes
/// from the start of the list. A byte can't hold a larger offset.
#[test]
fn move_records_in_place() {
    let package = Package::new(
        "loops-records",
        r#"import faun {Succ}

        step : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        step(thing) -> turned({x: thing.x + thing.dx, y: thing.y + thing.dy, *thing})

        turned : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned(thing) if thing.x >= 240 | thing.x < 8 then {dx: 0 - thing.dx, *thing}
        turned(thing) -> thing

        frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(step), left)

        made : (Nat, Nat, List({x: U8, y: U8, dx: U8, dy: U8})) -> List({x: U8, y: U8, dx: U8, dy: U8})
        made(at, most, things) if at >= most then things
        made(at, most, things) -> made(at + 1, most, things.append({x: U8.wrap(at * 13 + 20), y: U8.wrap(at * 11 + 20), dx: U8.wrap(at % 3 + 1), dy: U8.wrap(at % 2 + 1)}))

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          things = frames(made(0, n, []), 5)
          host.println!("${things.fold(0, |sum, thing| sum + thing.x + thing.y + thing.dx)}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "16", "63", "64", "65", "90"] {
        run_alike(&package, length);
    }
}

/// If the count takes at most 256 values, their low bytes all differ, so only
/// the low byte is compared. The lengths here are on both sides of what a byte
/// can count.
///
/// Only the low byte of one of the totals is read, so the rest of that total is
/// never computed.
#[test]
fn count_to_known_length() {
    for length in [1, 2, 16, 255, 256, 257, 300] {
        let package = Package::new(
            &format!("loops-known-{length}"),
            &format!(
                r#"fill : (List(U8), Nat, U8) -> List(U8)
        fill(bytes, at, _) if at >= bytes.size() then bytes
        fill(bytes, at, seed) -> fill(bytes.set(at, U8.wrap(at) * 7 + seed), at + 1, seed)

        total : (List(U8), Nat, U16) -> U16
        total(bytes, at, sum) if at >= bytes.size() then sum
        total(bytes, at, sum) -> total(bytes, at + 1, sum + U16.wrap(bytes.get(at).ok_or(0)))

        main!(host) -> (
          args = host.args!()
          seed = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          filled = fill(List.repeat(0, {length}), 0, U8.wrap(seed))
          low = U8.wrap(total(filled, 0, 0))
          host.println!("${{total(filled, 0, 1)}} ${{low}} ${{filled.get({length} - 1).ok_or(0)}}")
          host.exit!(0)
        )"#
            ),
        );
        for seed in ["0", "3", "255"] {
            run_alike(&package, seed);
        }
    }
}

const SEVERAL_VALUES: &str = r#"import faun {Succ}

        pair : Nat -> (U16, U16)
        pair(0) -> (0, 1)
        pair(Succ(n)) -> (
          (a, b) = pair(n)
          (b, a + b)
        )

        four : Nat -> {x: U8, y: U8, dx: U8, dy: U8}
        four(0) -> {x: 1, y: 2, dx: 3, dy: 4}
        four(Succ(n)) -> (
          was = four(n)
          {x: was.y + 1, y: was.dx + was.x, dx: was.dy, dy: was.x}
        )

        five : Nat -> {a: U8, b: U8, c: U8, d: U8, e: U16}
        five(0) -> {a: 1, b: 2, c: 3, d: 4, e: 5}
        five(Succ(n)) -> (
          was = five(n)
          {a: was.b, b: was.c, c: was.d, d: was.a + 1, e: was.e + U16.wrap(was.a)}
        )

        halves : List(U8) -> (List(U8), List(U8))
        halves([]) -> ([], [])
        halves([only]) -> ([only], [])
        halves([first, second, *rest]) -> (
          (left, right) = halves(rest)
          ([first, *left], [second, *right])
        )

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          (a, b) = pair(n)
          f = four(n)
          g = five(n)
          (left, right) = halves(List.range(n).map(U8.wrap))
          host.println!("${a} ${b} ${f.x} ${f.y} ${f.dx} ${f.dy} ${g.a} ${g.b} ${g.c} ${g.d} ${g.e} ${left.inspect()} ${right.inspect()}")
          host.exit!(0)
        )"#;

/// A function returns its results in zero-page pairs. There are enough pairs
/// for two or four values. Five values are too many and are returned another
/// way.
#[test]
fn return_several_values() {
    let package = Package::new("loops-answers", SEVERAL_VALUES);
    for count in ["0", "1", "2", "7", "20"] {
        run_alike(&package, count);
    }
}

/// Each field is returned by a branch inside a branch, and most arms leave it
/// unchanged. The fields are written back from last to first while `Y` counts
/// down.
///
/// The count from sixteen is a subtraction that can't borrow.
#[test]
fn bounce_records_off_walls() {
    let package = Package::new(
        "loops-walls",
        r#"import faun {Succ}

        step : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        step(thing) -> turned({x: thing.x + thing.dx, y: thing.y + thing.dy, *thing})

        turned : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned(thing) if thing.x >= 240 | thing.x < 8 then turned_y({dx: 0 - thing.dx, *thing})
        turned(thing) -> turned_y(thing)

        turned_y : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned_y(thing) if thing.y >= 220 | thing.y < 8 then {dy: 0 - thing.dy, *thing}
        turned_y(thing) -> thing

        frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(step), left)

        made : (Nat, List({x: U8, y: U8, dx: U8, dy: U8})) -> List({x: U8, y: U8, dx: U8, dy: U8})
        made(16, things) -> things
        made(at, things) -> made(at + 1, things.append({x: U8.wrap(at * 13 + 20), y: U8.wrap(at * 11 + 20), dx: U8.wrap(at % 3 + 1), dy: U8.wrap(at % 2 + 1)}))

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          things = frames(made(0, []), n)
          host.println!("${things.fold(0, |sum, thing| sum * 3 + thing.x + thing.y * 5 + thing.dx * 7 + thing.dy * 11)}")
          host.exit!(0)
        )"#,
    );
    for frames in ["0", "1", "40", "101", "250"] {
        run_alike(&package, frames);
    }
}

/// A shift by eight or more places moves a whole byte and then shifts by what
/// is left. A shift by seven shifts one place in the other direction. Any other
/// shift goes one place at a time.
#[test]
fn shift_pair() {
    let mut source = String::from("mix : U16 -> U16\n        mix(x) -> (\n          t0 = x\n");
    for (at, by) in (0..16).enumerate() {
        let power = 1u32 << by;
        writeln!(
            source,
            "          t{} = t{at}.xor(x * {power}).xor((x / {power}) * 3)",
            at + 1
        )
        .unwrap();
    }
    source.push_str(
        r#"          t16
        )

        main!(host) -> (
          args = host.args!()
          x = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.println!("${mix(U16.wrap(x))}")
          host.exit!(0)
        )"#,
    );
    let package = Package::new("loops-moved", &source);
    for word in ["0", "1", "255", "256", "12345", "32768", "43690", "65535"] {
        run_alike(&package, word);
    }
}

/// The loop tests for the end where it repeats. It counts with a byte for up to
/// 256 elements, and with more than a byte beyond that.
#[test]
fn search_stops_at_match() {
    let package = Package::new(
        "loops-search",
        r#"fill : (List(U8), Nat) -> List(U8)
        fill(bytes, at) if at >= bytes.size() then bytes
        fill(bytes, at) -> fill(bytes.set(at, U8.wrap(at) * 7), at + 1)

        find : (List(U8), Nat, U8) -> Nat
        find(bytes, at, _) if at >= bytes.size() then at
        find(bytes, at, wanted) if bytes.get(at).ok_or(0) == wanted then at
        find(bytes, at, wanted) -> find(bytes, at + 1, wanted)

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          bytes = fill(List.repeat(0, n), 0)
          host.println!("${find(bytes, 0, 0)} ${find(bytes, 0, 7)} ${find(bytes, 0, 249)} ${find(bytes, 0, 3)} ${find(bytes, 1, 0)}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "2", "36", "37", "255", "256", "257", "300"] {
        run_alike(&package, length);
    }
}

/// In a list of 64 records, the last byte of the last record is 255 bytes from
/// the start of the list.
#[test]
fn step_records_of_pairs() {
    let package = Package::new(
        "loops-glide",
        r#"import faun {Succ}

        frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(|thing| {at: thing.at + thing.by, *thing}), left)

        made : (Nat, Nat, List({at: U16, by: U16})) -> List({at: U16, by: U16})
        made(at, most, things) if at >= most then things
        made(at, most, things) -> made(at + 1, most, things.append({at: U16.wrap(at * 1000), by: U16.wrap(at * 37 + 100)}))

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          things = frames(made(0, n, []), 7)
          host.println!("${things.fold(0, |sum, thing| sum.xor(thing.at).xor(thing.by * 3))}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "8", "63", "64", "65", "90"] {
        run_alike(&package, length);
    }
}

/// Subtracting one from a byte that may be 0 wraps to 255. The compiler writes
/// this as the byte plus 256 minus one, and the 6502 decrements the byte in
/// place.
#[test]
fn count_byte_down() {
    let package = Package::new(
        "loops-down",
        r#"down : (U8, U16) -> U16
        down(0, sum) -> sum
        down(left, sum) -> down(left - 1, sum + U16.wrap(left))

        back : (U8, U8, U8) -> U8
        back(_, 0, at) -> at
        back(by, turns, at) -> back(by, turns - 1, at - by)

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          start = U8.wrap(n)
          host.println!("${down(start, 0)} ${back(1, 7, start)} ${back(3, 200, start)} ${start - 1}")
          host.exit!(0)
        )"#,
    );
    for start in ["0", "1", "2", "6", "7", "8", "128", "255"] {
        run_alike(&package, start);
    }
}
