//! A value repeated onto an empty list, as `List.repeat` does, is one fresh
//! buffer and one fill, for an element of one byte.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// `count` flags and bytes, some struck out, read back.
const REPEATED: &str = r#"
main!(host) -> (
  args = host.args!()
  count = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(0)
  flags = List.repeat(True, count).set(1, False)
  bytes = List.repeat(U8.wrap(7), count + 1)
  host.println!("${flags.count(|flag| flag)} ${bytes.fold(0, |sum, byte| sum + byte.to_nat())}")
  host.exit!(0)
)
"#;

#[test]
fn repeats_alike_on_every_target() {
    let package = Package::new("repeated", REPEATED);
    for count in [0u64, 1, 2, 300] {
        let expected = format!(
            "{} {}",
            count.saturating_sub(u64::from(count > 1)),
            7 * (count + 1)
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

/// A natural takes a word, which a byte fill does not write.
#[test]
fn pushes_a_repeated_natural() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          count = args.len()
          host.println!("${List.repeat(count + 1000, count).fold(0, |sum, n| sum + n)}")
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferRepeat), 0);
}
