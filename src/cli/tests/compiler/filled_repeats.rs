//! Tests that repeating a value onto an empty list, as `List.repeat` does,
//! allocates one buffer and fills it once.
//!
//! This works for any one-byte element, and for a wider element that is zero,
//! including a zero natural.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// A program that repeats flags, bytes and naturals `count` times, overwrites
/// some and reads them back.
///
/// It writes a natural too large for a word both in place and into a copy,
/// while the first list is still in use. `led` repeats onto a list that may
/// already have an element.
const REPEATED: &str = r#"
import faun {Succ}

led : (U8, Nat, List(U8)) -> List(U8)
led(_, 0, rest) -> rest
led(byte, Succ(count), rest) -> led(byte, count, [byte, *rest])

main!(host) -> (
  args = host.args!()
  count = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
  flags = List.repeat(True, count).set(1, False)
  bytes = List.repeat(U8.wrap(7), count + 1)
  words = List.repeat(U64.zero, count + 2).set(0, U64.wrap(count))
  naturals = List.repeat(0, count + 3).set(count, 1 << 70)
  copied = naturals.set(count + 2, 1 << 71)
  mixed = led(U8.wrap(7), count, if count % 2 == 0 then [U8.wrap(1)] else [])
  host.println!("${flags.count(|flag| flag)} ${bytes.fold(0, |sum, byte| sum + byte.to_nat())} ${words.fold(0, |sum, word| sum + word.to_nat())} ${words.size()}")
  host.println!("${total(naturals)} ${total(copied)} ${naturals.size()}")
  host.println!("${mixed.fold(0, |sum, byte| sum * 2 % 251 + byte.to_nat())} ${mixed.size()}")
  host.exit!(0)
)

total(list) -> list.fold(0, |sum, natural| sum + natural)
"#;

#[test]
fn repeats_alike_on_every_target() {
    let package = Package::new("repeated", REPEATED);
    for count in [0u64, 1, 2, 300] {
        let led = (0..count).fold(0, |sum, _| sum * 2 % 251 + 7);
        let mixed = if count % 2 == 0 {
            led * 2 % 251 + 1
        } else {
            led
        };
        let expected = format!(
            "{} {} {count} {}\n{} {} {}\n{mixed} {}",
            count.saturating_sub(u64::from(count > 1)),
            7 * (count + 1),
            count + 2,
            1u128 << 70,
            3u128 << 70,
            count + 3,
            count + (count + 1) % 2
        );
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(
                &["run", "--target", target],
                &package.entry(),
                &[&count.to_string()],
                b"",
            );
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), &*expected),
                "{target} {count}: {stderr}"
            );
        }
    }
}

#[test]
fn fills_a_repeated_byte() {
    let emitted = Emitted::of(Stage::Claims, REPEATED);
    assert!(emitted.count(Pattern::BufferRepeat) > 0);
}

/// Every byte of a zero word is zero, so a byte fill can write it.
#[test]
fn fills_repeated_zero_words() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.size() * 1000
          host.println!("${List.repeat(U64.zero, count).set(3, U64.wrap(count)).fold(0, |sum, n| sum + n.to_nat())}")
          host.exit!(0)
        )
        "#,
    );
    let main = emitted.function("main!");
    assert!(main.count(Pattern::BufferRepeat) > 0);
    // The list is known to be empty, so the fill needs no loop.
    assert_eq!(main.count_in_loops(Pattern::BufferRepeat), 0);
}

/// The bytes of this word differ, so a byte fill can't write it.
#[test]
fn pushes_a_repeated_word_that_is_not_zero() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.size() * 1000
          host.println!("${List.repeat(U64.wrap(257), count).fold(0, |sum, n| sum + n.to_nat())}")
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferRepeat), 0);
}

/// A zero natural is stored as a zero word and holds no claim.
#[test]
fn fills_repeated_zero_naturals() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.size() * 1000
          host.println!("${List.repeat(0, count).set(3, 1 << 70).fold(0, |sum, n| sum + n)}")
          host.exit!(0)
        )
        "#,
    );
    assert!(emitted.count(Pattern::BufferRepeat) > 0);
}

#[test]
fn pushes_a_repeated_natural_that_is_not_zero() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.size() * 1000
          host.println!("${List.repeat(1, count).set(3, 1 << 70).fold(0, |sum, n| sum + n)}")
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferRepeat), 0);
}

/// A natural takes a whole word, so a byte fill can't write this one.
#[test]
fn pushes_a_repeated_natural() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.size()
          host.println!("${List.repeat(count + 1000, count).fold(0, |sum, n| sum + n)}")
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferRepeat), 0);
}
