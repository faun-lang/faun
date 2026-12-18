use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{Package, faun};
use faun_machine::ir::Relation;

const TAKE: &str = "
  main!(host) -> (
    args = host.args!()
    bytes = args.get(1).ok_or([])
    args = host.args!()
    count = args.get(2).ok_or([]).first().ok_or(0).to_nat()
    host.stdout.write_all!(bytes.take(count)) is Ok(_) else return host.exit!(2)
    host.exit!(0)
  )
";

const STRIKE: &str = "
  strike : (List(U8), Nat, Nat) -> List(U8)
  strike(bytes, at, step)
    if at >= bytes.len() then bytes
    else strike(bytes.set(at, 1), at + step, step)

  main!(host) -> (
    args = host.args!()
    length = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(19)
    bytes = List.repeat(0, length)
    host.stdout.write_all!(strike(bytes, 0, 3)) is Ok(_) else return host.exit!(2)
    host.exit!(0)
  )
";

#[test]
fn bounded_take_selects_the_shorter_length() {
    let emitted = Emitted::of(Stage::Claims, TAKE);
    assert_eq!(emitted.function("main!").count(Pattern::Select), 1);
    let package = Package::new("take-count", TAKE);
    for (args, expected) in [
        (["abc", "\x02"], "ab"),
        (["abc", "z"], "abc"),
        (["abc", ""], ""),
    ] {
        let ran = faun(&["run"], &package.entry(), &args, b"");
        assert_eq!(ran.status, Some(0), "{}", ran.stderr);
        assert_eq!(ran.stdout, expected, "{args:?}");
    }
}

#[test]
fn a_fixed_block_size_keeps_the_branch() {
    let source = "
      main!(host) -> (
        args = host.args!()
        bytes = args.get(1).ok_or([])
        blocks = bytes.blocks(10)
        host.stdout.write_all_pieces!(blocks.complete) is Ok(_) else return host.exit!(2)
        host.exit!(0)
      )
    ";
    let emitted = Emitted::of(Stage::Claims, source);
    assert_eq!(emitted.function("main!").count(Pattern::Select), 0);
}

#[test]
fn guarded_replacement_does_not_recheck_the_store_index() {
    let emitted = Emitted::of(Stage::Target, STRIKE);
    let function = emitted.function("main!");
    assert_eq!(
        function.count_within(Pattern::Compare(Relation::Less), Pattern::StoreAt(24, 1)),
        1,
        "{function:?}"
    );
}

#[test]
fn a_heap_natural_can_still_truncate_to_the_list_length() {
    let source = TAKE.replace(
        "args.get(2).ok_or([]).first().ok_or(0).to_nat()",
        "Str.from_ascii(args.get(2).ok_or([])).and_then(Nat.from_str).ok_or(0)",
    );
    let package = Package::new("take-big-count", &source);
    let ran = faun(
        &["run"],
        &package.entry(),
        &["abc", "18446744073709551616"],
        b"",
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, "abc");
}
