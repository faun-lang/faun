//! A value repeated onto an empty list, as `List.repeat` does, is one fresh
//! buffer and one fill, for an element of one byte or for a wider one that
//! is zero, a natural among them.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// `count` flags and bytes, some struck out, read back. The naturals are
/// written with one too large for a word, in place and in a copy made
/// while the first list is still read.
const REPEATED: &str = r#"
main!(host) -> (
  args = host.args!()
  count = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
  flags = List.repeat(True, count).set(1, False)
  bytes = List.repeat(U8.wrap(7), count + 1)
  words = List.repeat(U64.zero, count + 2).set(0, U64.wrap(count))
  naturals = List.repeat(0, count + 3).set(count, 1 << 70)
  copied = naturals.set(count + 2, 1 << 71)
  total = |list| list.fold(0, |sum, natural| sum + natural)
  host.println!("${flags.count(|flag| flag)} ${bytes.fold(0, |sum, byte| sum + byte.to_nat())} ${words.fold(0, |sum, word| sum + word.to_nat())} ${words.size()}")
  host.println!("${total(naturals)} ${total(copied)} ${naturals.size()}")
  host.exit!(0)
)
"#;

#[test]
fn repeats_alike_on_every_target() {
    let package = Package::new("repeated", REPEATED);
    for count in [0u64, 1, 2, 300] {
        let expected = format!(
            "{} {} {count} {}\n{} {} {}",
            count.saturating_sub(u64::from(count > 1)),
            7 * (count + 1),
            count + 2,
            1u128 << 70,
            3u128 << 70,
            count + 3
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

/// A zero word is every byte zero, which a fill writes.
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
    assert!(emitted.count(Pattern::BufferRepeat) > 0);
}

/// A word that is not zero has bytes a single fill cannot write.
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

/// A natural that is zero is the zero word and holds no claim.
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

/// A natural that is not zero is not the zero word.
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

/// A natural takes a word, which a byte fill does not write.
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
