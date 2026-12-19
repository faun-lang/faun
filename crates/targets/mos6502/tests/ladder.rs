//! A ladder of small programs, each one idea past the last, measured on
//! sim65 against the shortest hand-written 6502 for the same work.
//!
//! Every rung reads its input as the bytes on standard input, in one read,
//! and leaves with its result as the exit status; a 16-bit result leaves as
//! its low byte exclusive-or its high byte. A rung's cost is its cycles and
//! image bytes past the baseline's: a program that asks for as many bytes
//! as the rung does, in the same read, and leaves with whether the read
//! failed, the one test every rung makes of it. That subtracts start-up,
//! the read, the heap the read allocates from and the buffer's release, so
//! a rung measures its own code, its test of the count included. The
//! baseline does nothing with what came, so a rung is not credited with
//! work the baseline does and the rung need not, such as clamping the
//! count it leaves with. Each comment gives the hand-written figures,
//! measured the same way past a hand-written baseline, under the same rule:
//! the same status on every input, short input included, by the same
//! algorithm.
//!
//! Each count is held exactly. A count past its figure is a regression. A
//! count below it is an improvement, and the test says to lower the figure,
//! so that the ladder keeps what a change won. The baseline is held too,
//! whole, so a change that makes it cheaper is seen lowering its figures,
//! where the rungs past it rise by as much without changing.

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use faun_machine::targets::Target;
use faun_mos6502::Mos6502Sim65;

#[path = "../../../machine/tests/support/faun.rs"]
mod faun;

/// What every rung but the first is measured past, for a rung that asks
/// for `asked` bytes: the read, released, and its one test, for an error.
fn baseline_for(asked: u32) -> String {
    format!(
        "import std.host {{Host}}

main! : Host => []
main!(host) -> host.exit!(if host.stdin.read!({asked}) is Ok(_) then 1 else 0)
"
    )
}

/// The baseline for `source`, which asks for as many bytes as it reads.
fn baseline_of(source: &str) -> String {
    let (_, after) = source
        .split_once("read!(")
        .expect("a rung that reads its input");
    let digits: String = after.chars().take_while(char::is_ascii_digit).collect();
    baseline_for(
        digits
            .parse()
            .expect("a rung that asks for a number of bytes"),
    )
}

/// What the first rung is measured past.
const EMPTY: &str = "import std.host {Host}

main! : Host => []
main!(host) -> host.exit!(0)
";

/// The baseline itself, for a read of 255 bytes, held whole: start-up, the
/// read and the heap it allocates from, the release, and the exit. What makes it cheaper lowers these, and
/// raises every rung's figures past it by as much, though no rung changed.
#[test]
fn baseline() {
    let input = [3, 30, 12];
    let (cycles, bytes) = measure(&baseline_for(255), &input, Some((1, &[])));
    compare("baseline", (cycles, bytes), (1_286, 1_324));
}

/// Rung 1: leave with a constant.
///
/// By hand and in Faun alike: no cycles or bytes past the empty program's.
#[test]
fn exit_with_a_constant() {
    rung_past_nothing(
        "exit_with_a_constant",
        "import std.host {Host}

main! : Host => []
main!(host) -> host.exit!(42)
",
        &[],
        42,
        0,
        0,
    );
}

/// Rung 2: add two bytes.
///
/// By hand: 7 cycles and 8 bytes. Faun: 28 and 45, 4 times the cycles and 6
/// times the bytes. The main cost: the read's count is decided on where the
/// read returns, without building the `Result` or `Chunk`, and tested for
/// two as a word where the hand version compares a byte; the buffer is
/// released on each of the three ways out, a call written for each; and
/// each element is read through the buffer's pointer, `adc (pointer),y`,
/// where the hand version adds two zero-page bytes.
#[test]
fn add_two_bytes() {
    rung(
        "add_two_bytes",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(2) is Ok(Data([a, b])) then a + b else 0
  host.exit!(status)
)
",
        &[200, 100],
        44,
        28,
        45,
    );
}

/// Rung 3: a 16-bit add.
///
/// By hand: 19 cycles and 16 bytes. Faun: 48 and 57, 3 times the cycles and
/// 4 times the bytes. The main cost: as rung 2, for four elements; one word
/// is read into a pair and the other added to it where it lies, `adc
/// (pointer),y`, before the buffer is released, so only the sum is kept
/// across the call.
#[test]
fn add_two_words() {
    rung(
        "add_two_words",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(4) is Ok(Data([a0, a1, b0, b1])) then (
    (low, high) = (U16.of_le_bytes(a0, a1) + U16.of_le_bytes(b0, b1)).to_le_bytes()
    low ^ high
  ) else 0
  host.exit!(status)
)
",
        &[0x34, 0x12, 0xF0, 0xED],
        36,
        48,
        57,
    );
}

/// Rung 4: compare and branch, the larger of two bytes.
///
/// By hand: 10 cycles and 11 bytes. Faun: 37 and 55, 4 times the cycles and
/// 5 times the bytes. The main cost: as rung 2; the comparison itself is a
/// few cycles.
#[test]
fn larger_of_two() {
    rung(
        "larger_of_two",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(2) is Ok(Data([a, b])) then (if a < b then b else a) else 0
  host.exit!(status)
)
",
        &[7, 9],
        9,
        37,
        55,
    );
}

/// Rung 5: a counted loop over ten bytes, `List.range(10).fold` with `get`.
///
/// By hand: 114 cycles and 14 bytes. Faun: 399 and 129, 4 times the cycles
/// and 9 times the bytes. The main cost: each element is checked against
/// the length read with `cpy`, the index kept in `Y`, and loaded through a
/// pointer, `(pointer),y`; the loaded byte is also stored where nothing
/// reads it, and the sum lives in memory, where the hand version adds
/// `buffer,x` into `A`.
#[test]
fn counted_loop() {
    rung(
        "counted_loop",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(10) is Ok(Data(bytes)) then List.range(10).fold(U8.zero, |sum, i| sum + bytes.get(i).ok_or(0)) else 0
  host.exit!(status)
)
",
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        55,
        399,
        129,
    );
}

/// Rung 6: sum a list of 100 bytes.
///
/// By hand: 1104 cycles and 15 bytes. Faun: 2762 and 97, 3 times the cycles
/// and 6 times the bytes. The main cost: 29 cycles a byte against 11: the
/// count is a byte in `X`, since it counts down from the read's length, but
/// a 16-bit pointer is stepped per element and loaded through past the
/// list's header.
#[test]
fn sum_a_list() {
    rung(
        "sum_a_list",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data(bytes)) then bytes.sum() else 0
  host.exit!(status)
)
",
        &sequence(100),
        186,
        2_762,
        97,
    );
}

/// Rung 7: reverse 100 bytes and write them out.
///
/// By hand: 1618 cycles and 26 bytes. Faun: 3791 and 1243, 2 times the
/// cycles and 48 times the bytes. The main cost: the list is read into a
/// buffer, turned round where it lies at 57 cycles a pair against the hand
/// version's 32, and written through the stream routines. The pair's
/// exchange sets Y to zero once, for its four indirect accesses. The two
/// pointers share a page, since the heap starts lower, so each comparison
/// of them goes on to the low bytes.
#[test]
fn reverse_a_list() {
    writing_rung(
        "reverse_a_list",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data(bytes)) then (
    _ = host.stdout.write!(bytes.reverse())
    0
  ) else 0
  host.exit!(status)
)
",
        &sequence(100),
        &reversed(sequence(100)),
        3_791,
        1_243,
    );
}

/// Rung 8: the length of a string ended by a zero byte, 100 bytes long.
///
/// By hand: 920 cycles and 18 bytes. Faun: 3009 and 130, 3 times the cycles
/// and 7 times the bytes. The main cost: 31 cycles a byte against 9, as
/// rung 6; the hand version stores a zero after the input and scans
/// `buffer,x`.
#[test]
fn string_length() {
    rung(
        "string_length",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data(bytes)) then U8.wrap(bytes.find_index(|byte| byte == 0).ok_or(bytes.len())) else 0
  host.exit!(status)
)
",
        &terminated(100),
        100,
        3_009,
        130,
    );
}

/// Rung 9: multiply two bytes to a 16-bit product.
///
/// By hand: 109 cycles and 73 bytes. Faun: 201 and 79, 2 times the cycles
/// and 1 times the bytes. The main cost: the read of rung 2, and the
/// multiply's loop, where the hand version unrolls the same eight steps
/// with the high byte in `A`.
#[test]
fn multiply_bytes() {
    rung(
        "multiply_bytes",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(2) is Ok(Data([a, b])) then (
    (low, high) = (U16.wrap(a) * U16.wrap(b)).to_le_bytes()
    low ^ high
  ) else 0
  host.exit!(status)
)
",
        &[0xB7, 0x5D],
        57,
        201,
        79,
    );
}

/// Rung 10: divide a 16-bit word by another.
///
/// By hand: 657 cycles and 51 bytes. Faun: 761 and 155, 1 times the cycles
/// and 3 times the bytes. The main cost: the division loop is close to the
/// hand version's; the rest is the read of rung 2.
#[test]
fn divide_words() {
    rung(
        "divide_words",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(4) is Ok(Data([a0, a1, b0, b1])) then (
    (low, high) = (U16.of_le_bytes(a0, a1) / U16.of_le_bytes(b0, b1)).to_le_bytes()
    low ^ high
  ) else 0
  host.exit!(status)
)
",
        &[0xFF, 0xFF, 0x34, 0x12],
        14,
        761,
        155,
    );
}

/// Rung 11: decode a byte to a tag and match on it.
///
/// By hand: 18 cycles and 34 bytes. Faun: 59 and 90, 3 times the cycles and
/// 3 times the bytes. The main cost: as rung 2; the match itself is a few
/// compares.
#[test]
fn match_a_tag() {
    rung(
        "match_a_tag",
        "import std.host {Host}

Op : [Add, Sub, And, Or]

decode : U8 -> Op
decode(0) -> Add
decode(1) -> Sub
decode(2) -> And
decode(_) -> Or

apply : (Op, U8, U8) -> U8
apply(Add, a, b) -> a + b
apply(Sub, a, b) -> a - b
apply(And, a, b) -> a & b
apply(Or, a, b) -> a | b

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(3) is Ok(Data([code, a, b])) then apply(decode(code), a, b) else 0
  host.exit!(status)
)
",
        &[3, 30, 12],
        30,
        59,
        90,
    );
}

/// Rung 12: update a field of a small record.
///
/// By hand: 13 cycles and 12 bytes. Faun: 48 and 56, 4 times the cycles and
/// 5 times the bytes. The main cost: as rung 2, for four elements; the
/// difference and one field of the sum are taken where they lie, `sbc
/// (pointer),y` and `eor (pointer),y`, before the record is released.
#[test]
fn update_a_record() {
    rung(
        "update_a_record",
        "import std.host {Host}

Player : {x: U8, y: U8, health: U8}

hit : (Player, U8) -> Player
hit(Player(fields), damage) -> Player({health: fields.health - damage, *fields})

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(4) is Ok(Data([x, y, health, damage])) then (
    player = hit(Player({x: x, y: y, health: health}), damage)
    player.x ^ player.y ^ player.health
  ) else 0
  host.exit!(status)
)
",
        &[10, 20, 100, 30],
        88,
        48,
        56,
    );
}

/// Rung 13: functions of two and four arguments, each called twice.
///
/// By hand: 73 cycles and 62 bytes. Faun: 158 and 171, 2 times the cycles
/// and 3 times the bytes. The main cost: every call is inlined, as by hand;
/// the cost is the read of rung 2, for six elements.
#[test]
fn call_with_arguments() {
    rung(
        "call_with_arguments",
        "import std.host {Host}

gap : (U8, U8) -> U8
gap(a, b) -> if a < b then b - a else a - b

distance : (U8, U8, U8, U8) -> U8
distance(x0, y0, x1, y1) -> gap(x0, x1) + gap(y0, y1)

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(6) is Ok(Data([x0, y0, x1, y1, x2, y2])) then distance(x0, y0, x1, y1) + distance(x1, y1, x2, y2) else 0
  host.exit!(status)
)
",
        &[1, 50, 40, 20, 3, 90],
        176,
        158,
        171,
    );
}

/// Rung 14: naive recursive Fibonacci of 12, modulo 256.
///
/// By hand: 13891 cycles and 47 bytes. Faun: 66115 and 289, 5 times the
/// cycles and 6 times the bytes. The main cost: the second call becomes a
/// loop, as by hand, but each call costs some 280 cycles against 60: a
/// stack check, a 16-bit frame pointer moved in memory on entry and exit,
/// and every value in the frame.
#[test]
fn recursion() {
    rung(
        "recursion",
        "import std.host {Host}

fibonacci : U8 -> U8
fibonacci(n) -> if n < 2 then n else fibonacci(n - 1) + fibonacci(n - 2)

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(1) is Ok(Data([n])) then fibonacci(n) else 0
  host.exit!(status)
)
",
        &[12],
        144,
        66_115,
        289,
    );
}

/// Rung 15: count the bytes above the first with a lambda that captures it.
///
/// By hand: 1249 cycles and 24 bytes. Faun: 2423 and 158, 2 times the
/// cycles and 7 times the bytes. The main cost: 24 cycles a byte against
/// 12.5: the lambda is inlined, `byte > limit` is one comparison, and the
/// turns left are kept in `X` and the index in `Y`, but the list is reached
/// through a pointer, where the hand version reads `buffer,x`, and the
/// count of bytes above is stepped in memory, where the hand version steps
/// `Y`.
#[test]
fn closure() {
    rung(
        "closure",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data([limit, *rest])) then U8.wrap(rest.count(|byte| byte > limit)) else 0
  host.exit!(status)
)
",
        &above(99),
        47,
        2_423,
        158,
    );
}

/// Rung 16: Fletcher-16 over 100 bytes.
///
/// By hand: 2440 cycles and 53 bytes. Faun: 9591 and 178, 4 times the
/// cycles and 3 times the bytes. The main cost: 103 cycles a byte against
/// 24: each `% 255` is now one compare and subtract, as by hand, but the
/// sums are 16-bit, and the walk is rung 6's.
#[test]
fn fletcher() {
    rung(
        "fletcher",
        "import std.host {Host}

fletcher16 : List(U8) -> (U16, U16)
fletcher16(bytes) -> bytes.fold((U16.zero, U16.zero), |(low, high), byte| (
  next = (low + U16.wrap(byte)) % 255
  (next, (high + next) % 255)
))

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data(bytes)) then (
    (low, high) = fletcher16(bytes)
    U8.wrap(low) ^ U8.wrap(high)
  ) else 0
  host.exit!(status)
)
",
        &sequence(100),
        51,
        9_591,
        178,
    );
}

/// A lookup in a constant table of 16 bytes.
///
/// By hand: 10 cycles and 27 bytes. Faun: 93 and 121, 9 times the cycles
/// and 4 times the bytes. The main cost: as rung 2; the table itself is
/// read `table,x` by hand.
#[test]
fn lookup_table() {
    rung(
        "lookup_table",
        "import std.host {Host}

wave : List(U8)
wave = [0, 49, 90, 117, 127, 117, 90, 49, 0, 207, 166, 139, 129, 139, 166, 207]

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(1) is Ok(Data([step])) then wave.get((step & 15).to_nat()).ok_or(0) else 0
  host.exit!(status)
)
",
        &[21],
        117,
        93,
        121,
    );
}

/// Counts of 100 bytes' low three bits in an eight-element list, mixed into one byte.
///
/// By hand: 2471 cycles and 48 bytes. Faun: 7077 and 798, 3 times the
/// cycles and 17 times the bytes. The main cost: as rung 6 for the walk,
/// and each update of the counts reaches the list through a pointer and a
/// 16-bit index where the hand version increments `counts,x`.
#[test]
fn histogram() {
    rung(
        "histogram",
        "import std.host {Host}

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(255) is Ok(Data(bytes)) then (
    counts = bytes.fold(List.repeat(U8.zero, 8), |counts, byte| counts.update((byte & 7).to_nat(), |count| count + 1))
    counts.fold(U8.zero, |mixed, count| mixed * 3 + count)
  ) else 0
  host.exit!(status)
)
",
        &sequence(100),
        152,
        7_077,
        798,
    );
}

/// The tile at a position in a constant 8 by 8 map.
///
/// By hand: 27 cycles and 86 bytes. Faun: 101 and 166, 4 times the cycles
/// and 2 times the bytes. The main cost: as rung 2; the hand version shifts
/// the row into the index and reads `map,x`.
#[test]
fn tile_lookup() {
    rung(
        "tile_lookup",
        "import std.host {Host}

map : List(U8)
map = [
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 0, 0, 0, 0, 0, 0, 1,
  1, 0, 2, 0, 0, 3, 0, 1,
  1, 0, 0, 0, 0, 0, 0, 1,
  1, 0, 4, 0, 0, 5, 0, 1,
  1, 0, 0, 6, 7, 0, 0, 1,
  1, 0, 0, 0, 0, 0, 0, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
]

main! : Host => []
main!(host) -> (
  status = if host.stdin.read!(2) is Ok(Data([x, y])) then map.get((y & 7).to_nat() * 8 + (x & 7).to_nat()).ok_or(0) else 0
  host.exit!(status)
)
",
        &[5, 4],
        5,
        101,
        166,
    );
}

/// Build `source`, run it on `input`, check that it leaves with `status`,
/// and hold its cycles and bytes past the baseline's to `cycles` and
/// `bytes`.
fn rung(name: &str, source: &str, input: &[u8], status: i32, cycles: u64, bytes: u64) {
    held(
        name,
        source,
        &baseline_of(source),
        input,
        (status, &[]),
        cycles,
        bytes,
    );
}

/// The same, past a program that does nothing.
fn rung_past_nothing(name: &str, source: &str, input: &[u8], status: i32, cycles: u64, bytes: u64) {
    held(name, source, EMPTY, input, (status, &[]), cycles, bytes);
}

/// The same as [`rung`], for a rung that writes `written` and leaves with
/// zero.
fn writing_rung(name: &str, source: &str, input: &[u8], written: &[u8], cycles: u64, bytes: u64) {
    held(
        name,
        source,
        &baseline_of(source),
        input,
        (0, written),
        cycles,
        bytes,
    );
}

fn held(
    name: &str,
    source: &str,
    baseline: &str,
    input: &[u8],
    expected: (i32, &[u8]),
    cycles: u64,
    bytes: u64,
) {
    let (base_cycles, base_bytes) = measure(baseline, input, None);
    let (taken, size) = measure(source, input, Some(expected));
    compare(
        name,
        (taken - base_cycles, size - base_bytes),
        (cycles, bytes),
    );
}

/// Says which of `now`, cycles and bytes, differs from what is held.
fn compare(name: &str, now: (u64, u64), held: (u64, u64)) {
    let mut wrong = Vec::new();
    for (what, now, figure) in [("cycles", now.0, held.0), ("bytes", now.1, held.1)] {
        if now > figure {
            wrong.push(format!(
                "{name}: {now} {what}, worse than the {figure} held"
            ));
        } else if now < figure {
            wrong.push(format!(
                "{name}: {now} {what}, better than the {figure} held: lower it to {now}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The image's bytes, less sim65's 12-byte header, and its cycles on
/// `input`, checking the status and what it writes where they are expected.
fn measure(source: &str, input: &[u8], expected: Option<(i32, &[u8])>) -> (u64, u64) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let program = faun::lower(source, &Mos6502Sim65).expect("a rung that compiles");
    let image = Mos6502Sim65
        .compile_machine_ir(&program)
        .expect("an image for sim65");
    let at = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("faun-ladder-{}-{at}", std::process::id()));
    fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("image");
    fs::write(&path, &image).expect("the image");
    fs::write(dir.join("input"), input).expect("the input");
    let (code, written, cycles) = run(&path, &dir.join("input"));
    fs::remove_dir_all(&dir).expect("the scratch directory to go");
    if let Some((status, expected)) = expected {
        assert_eq!(code, status, "the rung's result");
        assert_eq!(written, expected, "what the rung writes");
    }
    let bytes = u64::try_from(image.len() - 12).expect("an image of 64 KiB at most");
    (cycles, bytes)
}

/// Run the image with `input` on standard input, a file rather than a
/// pipe so that one read returns every byte: its status, what it wrote on
/// standard output, and its cycles, which sim65 writes after that.
fn run(image: &Path, input: &Path) -> (i32, Vec<u8>, u64) {
    let output = Command::new("sim65")
        .arg("-c")
        .arg(image)
        .stdin(Stdio::from(fs::File::open(input).expect("the input")))
        .output()
        .expect("sim65 on the path");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let status = output
        .status
        .code()
        .unwrap_or_else(|| panic!("the simulator was signalled: {text}"));
    let cycles: u64 = text
        .lines()
        .rev()
        .find_map(|line| {
            let before = line.trim_end().strip_suffix(" cycles")?;
            before
                .rsplit(|c: char| !c.is_ascii_digit())
                .next()?
                .parse()
                .ok()
        })
        .unwrap_or_else(|| panic!("no cycle count in {text:?}"));
    let told = format!("{cycles} cycles\n");
    let written = output
        .stdout
        .strip_suffix(told.as_bytes())
        .unwrap_or_else(|| panic!("the cycle count last in {text:?}"))
        .to_vec();
    (status, written, cycles)
}

/// `count` bytes that vary, the same on every run.
fn sequence(count: usize) -> Vec<u8> {
    (0..count)
        .map(|at| (at * 37 + 11).to_le_bytes()[0])
        .collect()
}

/// `count` letters, a zero byte, and two more letters after it.
fn terminated(count: usize) -> Vec<u8> {
    let mut text = vec![b'x'; count];
    text.extend_from_slice(b"\0yz");
    text
}

/// A limit of 128, then `count` bytes to compare with it.
fn above(count: usize) -> Vec<u8> {
    let mut bytes = vec![128];
    bytes.extend(sequence(count));
    bytes
}

/// `bytes`, last first.
fn reversed(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes.reverse();
    bytes
}
