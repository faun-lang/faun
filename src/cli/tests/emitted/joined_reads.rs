//! Tests that joining consecutive bytes of a list into a little-endian number
//! compiles to one read of a word. This applies to targets that can read a word
//! at any address.

use faun_machine::ir::Width;

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// Hashes the little-endian word at each position in a list of bytes, as a
/// compressor does to fill its table of positions.
const WORDS: &str = r#"
byte : (List(U8), Nat) -> U8
byte(bytes, i) -> bytes.get(i).ok_or(0)

hashed : (List(U8), Nat, Nat) -> Nat
hashed(bytes, at, sum) if at + 4 <= bytes.size() then (
  v = U32.of_le_bytes(byte(bytes, at), byte(bytes, at + 1), byte(bytes, at + 2), byte(bytes, at + 3))
  hashed(bytes, at + 1, (sum + ((v * 2654435761) >> 16).to_nat()) % 1000000007)
)
hashed(_, _, sum) -> sum

main!(host) -> (
  n = host.args!().size()
  bytes = List.range(300 + n).map(|i| U8.wrap(i * 7 + i / 3))
  host.println!("${hashed(bytes, 0, 0)}")
  host.exit!(0)
)
"#;

/// Matches four bytes at a time and also reads the shorter end.
const MATCHED: &str = r#"
hashed : (List(U8), U32) -> U32
hashed([a, b, c, d, *rest], sum) ->
  hashed(rest, sum * 31 + U32.of_le_bytes(a, b, c, d))
hashed(short, sum) -> short.fold(sum, |total, byte| total * 7 + U32.of_u8(byte))

main!(host) -> (
  n = host.args!().size()
  bytes = List.range(301 + n).map(|i| U8.wrap(i * 7 + i / 3))
  host.println!("${hashed(bytes, 0)}")
  host.exit!(0)
)
"#;

/// Matches two words at once and reads all of the first before the second.
const PAIRS: &str = r#"
hashed : (List(U8), U32) -> U32
hashed([a, b, c, d, e, f, g, h, *rest], sum) ->
  hashed(rest, (sum * 31 + U32.of_le_bytes(a, b, c, d)) * 31 + U32.of_le_bytes(e, f, g, h))
hashed(short, sum) -> sum + U32.wrap(short.size())

main!(host) -> (
  n = host.args!().size()
  bytes = List.range(301 + n).map(|i| U8.wrap(i * 7 + i / 3))
  host.println!("${hashed(bytes, 0)}")
  host.exit!(0)
)
"#;

/// [`WORDS`] with steps of one to five. The next position can be past the end
/// of the list, so only the guard bounds `at + 3`.
fn striding() -> String {
    WORDS.replace("(bytes, at + 1, (sum", "(bytes, at + 1 + sum % 5, (sum")
}

/// [`striding`] with a guard that doesn't prove the last byte is in the list.
fn unguarded() -> String {
    striding().replace("at + 4 <=", "at + 3 <=")
}

/// [`WORDS`] with `join` in place of the call that joins the bytes. In `join`,
/// `b0` is the first byte and usually the highest.
fn spelled(join: &str) -> String {
    let (before, called) = WORDS.split_once("U32.of_le_bytes(").expect("a join");
    let (_, after) = called.split_once('\n').expect("a line after it");
    let mut source = format!("{before}{join}\n{after}");
    for k in 0..4 {
        let byte = format!("U32.of_u8(byte(bytes, at + {k}))");
        source = source.replace(&format!("b{k}"), &byte);
    }
    source
}

/// Ways to write the same big-endian word.
const SPELLINGS: [&str; 5] = [
    "(b0 << 24) | (b1 << 16) | (b2 << 8) | b3",
    "b3 | (b1 << 16) | (b0 << 24) | (b2 << 8)",
    "(b0 << 24) + (b1 << 16) + (b2 << 8) + b3",
    "(((((b0 << 8) | b1) << 8) | b2) << 8) | b3",
    "((b0 * 256 + b1) * 256 + b2) * 256 + b3",
];

/// Reverses the byte order of `join`, so that the first byte is the lowest.
fn backward(join: &str) -> String {
    (join
        .replace("b0", "x")
        .replace("b3", "b0")
        .replace('x', "b3"))
    .replace("b1", "x")
    .replace("b2", "b1")
    .replace('x', "b2")
}

/// The words read on a target that reads one at any byte.
fn word_reads(source: &str) -> usize {
    let [x86, arm] = ["x86_64-linux", "aarch64-macos"].map(|target| {
        Emitted::of_target(Stage::Target, target, source).count(Pattern::Load(Width::Bits32))
    });
    assert_eq!(x86, arm);
    x86
}

#[test]
fn reads_adjacent_bytes_joined_little_endian_as_a_word() {
    assert_eq!(word_reads(WORDS), 1);
    assert_eq!(word_reads(&striding()), 1);
}

#[test]
fn reads_bytes_matched_one_after_another_as_a_word() {
    assert_eq!(word_reads(MATCHED), 1);
}

#[test]
fn reads_every_word_of_a_longer_pattern_as_a_word() {
    assert_eq!(word_reads(PAIRS), 2);
}

/// `source` with every word read as big-endian.
fn big_endian(source: &str) -> String {
    source.replace("of_le_bytes", "of_be_bytes")
}

#[test]
fn reads_adjacent_bytes_joined_big_endian_as_a_word() {
    for source in [WORDS, &striding(), MATCHED] {
        assert_eq!(word_reads(&big_endian(source)), 1);
    }
    assert_eq!(word_reads(&big_endian(PAIRS)), 2);
    assert_eq!(word_reads(&big_endian(&unguarded())), 0);
}

#[test]
fn reads_a_word_however_its_bytes_are_joined() {
    for join in SPELLINGS {
        assert_eq!(word_reads(&spelled(join)), 1, "{join}");
        assert_eq!(word_reads(&spelled(&backward(join))), 1, "{join} backward");
    }
}

#[test]
fn reads_bytes_shifted_onto_each_other_one_by_one() {
    let overlapping = "(b0 << 24) | (((b1 << 8) | b2) << 16) | b3";
    assert_eq!(word_reads(&spelled(overlapping)), 0);
}

#[test]
fn reads_bytes_joined_out_of_order_one_by_one() {
    let swapped = WORDS.replace(
        "byte(bytes, at), byte(bytes, at + 1)",
        "byte(bytes, at + 1), byte(bytes, at)",
    );
    assert_eq!(word_reads(&swapped), 0);
}

#[test]
fn reads_bytes_one_by_one_where_the_last_may_be_past_the_end() {
    assert_eq!(word_reads(&unguarded()), 0);
}

#[test]
fn joined_words_print_alike_on_every_target() {
    for (source, expected) in [
        (WORDS, "8113235"),
        (MATCHED, "717357234"),
        (PAIRS, "2400750532"),
        (&striding(), "2704786"),
        (&unguarded(), "2738678"),
        (&big_endian(WORDS), "9335564"),
        (&big_endian(MATCHED), "2611338220"),
        (&big_endian(PAIRS), "392401540"),
        (&spelled(SPELLINGS[3]), "9335564"),
        (&spelled(SPELLINGS[4]), "9335564"),
    ] {
        let package = Package::new("words", source);
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), &["a"], b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected),
                "{target}: {stderr}"
            );
        }
    }
}
