//! Bytes read one after another from a list and joined little-endian are
//! one read of a word, where the target reads a word at any byte.

use faun_machine::ir::Width;

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// A hash of each little-endian word in a list of bytes, as a compressor
/// enters positions in its table.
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

/// A list of bytes matched four at a time, where a shorter end is read too.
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

/// Two words matched at once, the first of them read whole before the second.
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

/// [`WORDS`] at positions up to five apart. The next position can be more
/// than a list is long, so only the guard bounds the sums from it.
fn striding() -> String {
    WORDS.replace("(bytes, at + 1, (sum", "(bytes, at + 1 + sum % 5, (sum")
}

/// [`striding`] where the guard leaves the last byte in doubt.
fn unguarded() -> String {
    striding().replace("at + 4 <=", "at + 3 <=")
}

fn word_reads(source: &str) -> usize {
    Emitted::of_target(Stage::Target, "x86_64-linux", source).count(Pattern::Load(Width::Bits32))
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

/// `source` with each word's last byte its lowest.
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
