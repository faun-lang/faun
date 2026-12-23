use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{Package, faun};

const BYTES: &str = "
  main!(host) -> (
    args = host.args!()
    left = args.get(1).ok_or([])
    args = host.args!()
    right = args.get(2).ok_or([])
    host.exit!(if left == right then 0 else 1)
  )
";

const STRINGS: &str = r#"
  main!(host) -> (
    args = host.args!()
    left = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
    args = host.args!()
    right = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
    host.exit!(if left == right then 0 else 1)
  )
"#;

#[test]
fn equality_uses_one_block_comparison() {
    for source in [BYTES, STRINGS] {
        let emitted = Emitted::of(Stage::Claims, source);
        let main = emitted.function("main!");
        assert_eq!(
            main.count(Pattern::CallPrefix("seq.equal_bytes.")),
            1,
            "{main:?}"
        );
        assert_eq!(main.count(Pattern::BufferDifference), 0, "{main:?}");
        assert_eq!(emitted.count(Pattern::BlockEqual), 1);
    }
}

#[test]
fn equality_keeps_the_6502_comparator() {
    let emitted = Emitted::of_target(Stage::Claims, "mos6502-sim65", STRINGS);
    assert_eq!(emitted.count(Pattern::CallPrefix("seq.equal_bytes.")), 0);
    assert_eq!(emitted.count(Pattern::BlockEqual), 0);
    assert!(emitted.count(Pattern::BufferDifference) > 0);
}

#[test]
fn equality_checks_full_words_and_the_tail() {
    let cases = [
        (["", ""], 0),
        (["", "a"], 1),
        (["abcd", "abcde"], 1),
        (["abcdefghijklmno", "abcdefghijklmno"], 0),
        (["abcdefghijklmnop", "abcdefghijklmnoq"], 1),
        (["abcdefghijklmnopq", "abcdefghijklmnopr"], 1),
    ];
    for source in [BYTES, STRINGS] {
        let package = Package::new("byte-equality", source);
        for (args, status) in cases {
            let ran = faun(&["run"], &package.entry(), &args, b"");
            assert_eq!(ran.status, Some(status), "{args:?}: {}", ran.stderr);
        }
    }
}

#[test]
fn ordering_still_finds_the_first_difference() {
    let source = r#"
      main!(host) -> (
        args = host.args!()
        left = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
        args = host.args!()
        right = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
        code = left.compare(right) is (
          Lt then 1
          Eq then 0
          Gt then 2
        )
        host.exit!(code)
      )
    "#;
    let emitted = Emitted::of(Stage::Claims, source);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::BufferDifference), 1, "{main:?}");
    assert_eq!(main.count(Pattern::BlockEqual), 0, "{main:?}");
    let package = Package::new("byte-order", source);
    let ran = faun(&["run"], &package.entry(), &["b", "aa"], b"");
    assert_eq!(ran.status, Some(2), "{}", ran.stderr);
}

#[test]
fn ordering_and_inequality_share_the_scan() {
    let source = r#"
      main!(host) -> (
        args = host.args!()
        left = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
        args = host.args!()
        right = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
        args = host.args!()
        other = args.get(3).ok_or([])
        code = left.compare(right) is (
          Lt then 1
          Eq then 0
          Gt then 2
        )
        host.exit!(U8.wrap(code) + (if left.to_utf8() != other then 4 else 0))
      )
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    assert_eq!(emitted.calls("block.difference"), 2);
    let package = Package::new("shared-order", source);
    for (args, exit) in [
        (["abcdefghX", "abcdefghY", "abcdefghX"], 1),
        (["abcdefghX", "abcdefghW", "abcdegghX"], 6),
        (["abcdefghX", "abcdefghX", "abcdefghXX"], 4),
    ] {
        let ran = faun(&["run"], &package.entry(), &args, b"");
        assert_eq!(ran.status, Some(exit), "{args:?}: {}", ran.stderr);
    }
}
