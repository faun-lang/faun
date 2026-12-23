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

fn word_reads(source: &str) -> usize {
    Emitted::of_target(Stage::Target, "x86_64-linux", source).count(Pattern::Load(Width::Bits32))
}

#[test]
fn reads_adjacent_bytes_joined_little_endian_as_a_word() {
    assert_eq!(word_reads(WORDS), 1);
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
fn joined_words_print_alike_on_every_target() {
    let package = Package::new("words", WORDS);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &["a"], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), "8113235"),
            "{target}: {stderr}"
        );
    }
}
