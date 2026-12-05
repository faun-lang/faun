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
use support::{Package, Ran, faun};

/// What `source` prints handed `argument`, on WebAssembly and on the 6502,
/// which must be the same thing.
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
        seen.push(run_alike(&package, length));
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
        run_alike(&package, limit);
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
        run_alike(&package, byte);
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
        run_alike(&package, length);
    }
}

/// A count to a length known before the program runs, asked whether it has
/// come to it by its low byte where 256 lengths differ in theirs, and a
/// total of which only the low byte is ever read, so the rest is never
/// worked out: each at the lengths either side of what a byte counts.
#[test]
fn a_count_to_a_known_length_stops_alike_at_every_length() {
    for length in [1, 2, 16, 255, 256, 257, 300] {
        let package = Package::new(
            &format!("loops-known-{length}"),
            &format!(
                r#"fill : (List(U8), Nat, U8) -> List(U8)
        fill(bytes, at, _) if at >= bytes.len() -> bytes
        fill(bytes, at, seed) -> fill(bytes.put(at, U8.wrap(at) * 7 + seed), at + 1, seed)

        total : (List(U8), Nat, U16) -> U16
        total(bytes, at, sum) if at >= bytes.len() -> sum
        total(bytes, at, sum) -> total(bytes, at + 1, sum + U16.wrap(bytes.get(at).ok_or(0)))

        main!(host) -> (
          seed = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          filled = fill(List.repeat(0, {length}), 0, U8.wrap(seed))
          low = U8.wrap(total(filled, 0, 0))
          printed = host.println!("${{total(filled, 0, 1)}} ${{low}} ${{filled.get({length} - 1).ok_or(0)}}")
          host.exit!(0)
        )"#
            ),
        );
        for seed in ["0", "3", "255"] {
            run_alike(&package, seed);
        }
    }
}

/// Functions that call themselves and answer two values, four, and five:
/// the first two in the pairs a function leaves its answers in, and the
/// last, more than there are pairs for, another way.
#[test]
fn several_values_answered_come_back_alike() {
    let package = Package::new(
        "loops-answers",
        r#"pair : Nat -> (U16, U16)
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
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          (a, b) = pair(n)
          f = four(n)
          g = five(n)
          (left, right) = halves(List.range(n).map(U8.wrap))
          printed = host.println!("${a} ${b} ${f.x} ${f.y} ${f.dx} ${f.dy} ${g.a} ${g.b} ${g.c} ${g.d} ${g.e} ${left.to_str()} ${right.to_str()}")
          host.exit!(0)
        )"#,
    );
    for count in ["0", "1", "2", "7", "20"] {
        run_alike(&package, count);
    }
}

/// Records turned back at both walls, so that each field is answered by a
/// branch inside a branch: unchanged down most arms, where the answer is
/// the field itself and nothing moves, and changed down the others. The
/// fields are written back from the last to the first reached, `Y`
/// stepping down, and the one counted from sixteen is a subtraction that
/// cannot borrow.
#[test]
fn records_turned_at_both_walls_land_alike() {
    let package = Package::new(
        "loops-walls",
        r#"step : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        step(thing) -> turned({x: thing.x + thing.dx, y: thing.y + thing.dy, *thing})

        turned : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned(thing) if thing.x >= 240 | thing.x < 8 -> turned_y({dx: 0 - thing.dx, *thing})
        turned(thing) -> turned_y(thing)

        turned_y : {x: U8, y: U8, dx: U8, dy: U8} -> {x: U8, y: U8, dx: U8, dy: U8}
        turned_y(thing) if thing.y >= 220 | thing.y < 8 -> {dy: 0 - thing.dy, *thing}
        turned_y(thing) -> thing

        frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(step), left)

        made : (Nat, List({x: U8, y: U8, dx: U8, dy: U8})) -> List({x: U8, y: U8, dx: U8, dy: U8})
        made(16, things) -> things
        made(at, things) -> made(at + 1, things.append({x: U8.wrap(at * 13 + 20), y: U8.wrap(at * 11 + 20), dx: U8.wrap(at % 3 + 1), dy: U8.wrap(at % 2 + 1)}))

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          things = frames(made(0, []), n)
          printed = host.println!("${things.fold(0, |sum, thing| sum * 3 + thing.x + thing.y * 5 + thing.dx * 7 + thing.dy * 11)}")
          host.exit!(0)
        )"#,
    );
    for frames in ["0", "1", "40", "101", "250"] {
        run_alike(&package, frames);
    }
}

/// Sixteen bits moved every number of places, up and down: a byte's move
/// and the places left over at eight and more, seven by one place the
/// other way, and the rest a place at a time.
#[test]
fn a_pair_moved_any_number_of_places_is_the_same_pair() {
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
          x = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          printed = host.println!("${mix(U16.wrap(x))}")
          host.exit!(0)
        )"#,
    );
    let package = Package::new("loops-moved", &source);
    for word in ["0", "1", "255", "256", "12345", "32768", "43690", "65535"] {
        run_alike(&package, word);
    }
}

/// A search left at what it seeks or at the end, whichever comes first:
/// the loop asks whether it is at the end where it goes round, and counts
/// by a byte up to 256 elements and by more past them.
#[test]
fn a_search_stops_alike_wherever_what_it_seeks_is() {
    let package = Package::new(
        "loops-search",
        r#"fill : (List(U8), Nat) -> List(U8)
        fill(bytes, at) if at >= bytes.len() -> bytes
        fill(bytes, at) -> fill(bytes.put(at, U8.wrap(at) * 7), at + 1)

        find : (List(U8), Nat, U8) -> Nat
        find(bytes, at, _) if at >= bytes.len() -> at
        find(bytes, at, wanted) if bytes.get(at).ok_or(0) == wanted -> at
        find(bytes, at, wanted) -> find(bytes, at + 1, wanted)

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          bytes = fill(List.repeat(0, n), 0)
          printed = host.println!("${find(bytes, 0, 0)} ${find(bytes, 0, 7)} ${find(bytes, 0, 249)} ${find(bytes, 0, 3)} ${find(bytes, 1, 0)}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "2", "36", "37", "255", "256", "257", "300"] {
        run_alike(&package, length);
    }
}

/// Records of two sixteen-bit fields stepped in place, each field's two
/// bytes reached through a pair and `Y`: at 64 records the last byte of
/// the last lies 255 bytes from the list's start.
#[test]
fn records_of_pairs_step_alike_at_every_length() {
    let package = Package::new(
        "loops-glide",
        r#"frames(things, 0) -> things
        frames(things, Succ(left)) -> frames(things.map(|thing| {at: thing.at + thing.by, *thing}), left)

        made : (Nat, Nat, List({at: U16, by: U16})) -> List({at: U16, by: U16})
        made(at, most, things) if at >= most -> things
        made(at, most, things) -> made(at + 1, most, things.append({at: U16.wrap(at * 1000), by: U16.wrap(at * 37 + 100)}))

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          things = frames(made(0, n, []), 7)
          printed = host.println!("${things.fold(0, |sum, thing| sum.xor(thing.at).xor(thing.by * 3))}")
          host.exit!(0)
        )"#,
    );
    for length in ["0", "1", "8", "63", "64", "65", "90"] {
        run_alike(&package, length);
    }
}

/// A byte counted down to nought, and a byte less one where it may be
/// nought and comes round to 255: written as the byte and 256 less one,
/// which is the byte stepped down where it lives.
#[test]
fn a_byte_counted_down_steps_alike_from_every_start() {
    let package = Package::new(
        "loops-down",
        r#"down : (U8, U16) -> U16
        down(0, sum) -> sum
        down(left, sum) -> down(left - 1, sum + U16.wrap(left))

        back : (U8, U8, U8) -> U8
        back(_, 0, at) -> at
        back(by, turns, at) -> back(by, turns - 1, at - by)

        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("0")).ok_or(0)
          start = U8.wrap(n)
          printed = host.println!("${down(start, 0)} ${back(1, 7, start)} ${back(3, 200, start)} ${start - 1}")
          host.exit!(0)
        )"#,
    );
    for start in ["0", "1", "2", "6", "7", "8", "128", "255"] {
        run_alike(&package, start);
    }
}
