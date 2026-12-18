use std::process::Command;

use crate::support::emitted::{Emitted, Stage, bounded};
use crate::support::{Package, faun};
use faun_machine::ir::Class;

const TREE: &str = "
Tree : [Empty, Leaf(Str), Fork(Tree, Tree)]

leaves : (Nat, Nat) -> Tree
leaves(at, 0) -> Leaf(if at % 2 == 0 then \"AB0001\" else \"CD2345\")
leaves(at, depth) -> Fork(leaves(at * 2, depth - 1), leaves(at * 2 + 1, depth - 1))

total : Tree -> Nat
total(Empty) -> 0
total(Leaf(code)) -> code.len()
total(Fork(left, right)) -> total(left) + total(right)

edge : Tree -> Nat
edge(Empty) -> 0
edge(Leaf(code)) -> code.to_utf8().first().ok_or(0).to_nat()
edge(Fork(_, right)) -> edge(right)

main!(host) -> (
  args = host.args!()
  tree = leaves(args.len(), 4)
  host.println!(total(tree).inspect())
  host.println!(edge(tree).inspect())
  host.exit!(0)
)
";

const NAMES: &str = "
names : Nat -> List(Str)
names(0) -> []
names(n) -> [if n % 2 == 0 then \"red\" else \"forest\", *names(n - 1)]

total : List(Str) -> Nat
total([]) -> 0
total([name, *rest]) -> name.len() + total(rest)
";

const ESCAPES: &str = "
pick : (List(Str), Nat) -> Str
pick([], _) -> \"\"
pick([name, *_], 0) -> name
pick([_, *rest], n) -> pick(rest, n - 1)

main!(host) -> (
  args = host.args!()
  items = names(args.len() + 6)
  host.println!(items.len().inspect())
  host.println!(pick(items, 0))
  args = host.args!()
  name = pick(items, args.len())
  host.println!(name)
  host.exit!(0)
)
";

const TURNS: &str = "
turn : List(Str) -> List(Str)
turn([]) -> []
turn([word, *rest]) -> rest.append(word)

main!(host) -> (
  args = host.args!()
  items = names(args.len() + 6)
  turned = turn(items)
  host.println!(turned.join(\" \"))
  host.println!(items.join(\" \"))
  host.exit!(0)
)
";

const LENGTHS: &str = "
first : List(Str) -> Nat
first([]) -> 0
first([name, *_]) -> name.len()

main!(host) -> (
  args = host.args!()
  items = names(args.len() + 6)
  host.println!(total(items).inspect())
  host.println!(first(items).inspect())
  host.exit!(0)
)
";

const READER: &str = "
score : List(U8) -> Nat
score([]) -> 0
score([a, *rest]) ->
  if a.to_nat() < 68 then a.to_nat() + score(rest)
  else a.to_nat() * 2 + score(rest)
";

const ENABLED: bool = option_env!("FAUN_BOUNDED_TEXT").is_some();

#[test]
fn reads_a_fixed_cell_field_as_a_view() {
    let report = layout(TREE);
    assert_eq!(
        report.contains("bounded, 6 bytes, length at most 6"),
        ENABLED
    );
    assert!(!Emitted::of(Stage::Target, TREE).has("bounded.own"));
    assert_runs(TREE, "96\n67\n");
}

#[test]
fn stores_two_lengths_in_one_slot() {
    let source = format!("{NAMES}{LENGTHS}");
    let report = layout(&source);
    assert!(report.contains("bounded, 7 bytes, length at most 6"));
    assert!(!Emitted::of(Stage::Target, &source).has("bounded.own"));
    assert_runs(&source, "33\n6\n");
}

#[test]
fn joins_copy_from_a_live_slot_at_either_end() {
    for (join, expected) in [
        ("text.concat(word)", "redforestredforestredforest"),
        ("word.concat(text)", "forestredforestredforestred"),
        (
            r#"text.concat(word.concat("!"))"#,
            "red!forest!red!forest!red!forest!!",
        ),
        (
            "text.concat(word.concat(word))",
            "redredforestforestredredforestforestredredforestforest",
        ),
    ] {
        let source = format!(
            r#"{NAMES}
            main!(host) -> (
              args = host.args!()
              items = names(args.len() + 5)
              out = List.range(items.len() + 1).fold("", |text, i| (
                word = items.get(i).ok_or("")
                {join}
              ))
              host.println!(out)
              host.exit!(0)
            )
        "#
        );
        let target = Emitted::of(Stage::Target, &source);
        assert_eq!(target.calls("bounded.own"), 0, "{join}");
        assert_runs(&source, &format!("{expected}\n"));
    }
}

#[test]
fn keeps_slices_when_a_longer_value_reaches_the_store() {
    let source = format!("{NAMES}{LENGTHS}").replace("forest", "sixteen byte text");
    let report = layout(&source);
    assert!(report.contains("heap element holds 24 bytes"), "{report}");
    if ENABLED {
        assert!(report.contains("store reaches length 17"), "{report}");
    }
    assert_runs(&source, "77\n17\n");
}

#[test]
fn copies_a_field_that_outlives_its_holder() {
    let source = format!("{NAMES}{ESCAPES}");
    assert!(Emitted::of(Stage::Target, &source).has("bounded.own"));
    assert_runs(&source, "7\nforest\nred\n");
}

#[test]
fn lets_an_empty_field_outlive_its_holder() {
    let source = format!("{NAMES}{ESCAPES}").replace("forest", "");
    assert!(Emitted::of(Stage::Target, &source).has("bounded.own"));
    assert_runs(&source, "7\n\nred\n");
}

#[test]
fn passes_a_view_to_a_borrowed_byte_reader() {
    let source = format!(
        "{READER}{}",
        TREE.replace(
            "code.to_utf8().first().ok_or(0).to_nat()",
            "score(code.to_utf8())"
        )
    );
    let report = layout(&source);
    assert_eq!(report.contains("1 borrowed calls, 0 owned copies"), ENABLED);
    assert_eq!(Emitted::of(Stage::Target, &source).calls("bounded.own"), 0);
    assert_runs(&source, "96\n409\n");
}

#[test]
fn compares_bounded_fields_without_owning_them() {
    let source = include_str!("../../../../eval/probes/strsort/main.fn");
    assert!(layout(source).contains("2 borrowed calls, 0 owned copies"));
    assert_eq!(Emitted::of(Stage::Target, source).calls("bounded.own"), 0);
}

#[test]
fn borrows_indexed_text_until_the_reader_finishes() {
    for source in [
        include_str!("../../../../eval/probes/strindex/main.fn"),
        include_str!("../../../../eval/probes/recindex/main.fn"),
        include_str!("../../../../eval/probes/tagindex/main.fn"),
    ] {
        assert_eq!(Emitted::of(Stage::Target, source).calls("bounded.own"), 0);
    }
}

#[test]
fn passes_a_view_to_the_shared_byte_writer() {
    let source = TREE
        .replace("edge : Tree -> Nat", "edge : Tree -> Str")
        .replace("edge(Empty) -> 0", "edge(Empty) -> \"\"")
        .replace(
            "code.to_utf8().first().ok_or(0).to_nat()",
            r#""[${code}:${code}:${code}:${code}:${code}]""#,
        )
        .replace("edge(tree).inspect()", "edge(tree)");
    let target = Emitted::of(Stage::Target, &source);
    if ENABLED {
        assert_eq!(target.calls("seq.concat_bytes"), 1);
    }
    assert_eq!(target.calls("bounded.own"), 0);
    assert_runs(&source, "96\n[CD2345:CD2345:CD2345:CD2345:CD2345]\n");
}

#[test]
fn keeps_the_abi_of_flat_values_without_a_storage_slot() {
    // Inspect the tree as well as folding it. A single reader lets
    // Barb fuse the fold into the parser and removes this ABI entirely.
    let parsed = include_str!("../../../../eval/probes/parsed/main.fn").replace(
        "Ok((expr, [])) then value(expr)",
        "Ok((Number(n), [])) then n\n  Ok((expr, [])) then value(expr)",
    );
    let source = parsed.as_str();
    let target = Emitted::of(Stage::Target, source);
    assert_eq!(
        target.function("factor").returns(),
        &[
            bounded(1),
            Class::Word,
            Class::Word,
            Class::Address,
            Class::Address
        ]
    );
    let report = layout(source);
    assert!(!report.contains("bounded, 10 bytes, length at most 9"));
    if ENABLED {
        assert!(report.contains("carrier uses the flattened value layout, length at most 9"));
    }
}

#[test]
fn stores_text_inside_flattened_sum_elements() {
    let source = r#"
Event : [Say({code: Nat, text: Str}), Add({left: Nat, right: Nat})]

events : Nat -> List(Event)
events(0) -> []
events(n) -> (
  value = n % 64
  event = if n % 2 == 0 then Say({code: value, text: if n % 4 == 0 then "forest" else "red"})
    else Add({left: value, right: value % 7})
  [event, *events(n - 1)]
)

score : Event -> Nat
score(Say({code, text})) -> code + text.len()
score(Add({left, right})) -> left + right

main!(host) -> (
  args = host.args!()
  values = events(args.len() + 2)
  args = host.args!()
  at = values.get(args.len()).ok_or(Add({left: 0, right: 0}))
  host.println!(score(at).inspect())
  host.println!(values.map(score).sum().inspect())
  host.exit!(0)
)
"#;
    assert_eq!(layout(source).contains("bounded text at byte"), ENABLED);
    assert_runs(source, "5\n13\n");
    let longer = source.replace("forest", "sixteen byte text");
    assert!(!layout(&longer).contains("bounded text at byte"));
    assert_runs(&longer, "5\n13\n");
    let static_prefix = source.replace(
        "events(args.len() + 2)",
        "[Add({left: 1, right: 2}), Add({left: 3, right: 4})].concat(events(args.len() + 2))",
    );
    assert!(!layout(&static_prefix).contains("bounded text at byte"));
    assert_runs(&static_prefix, "7\n23\n");
}

#[test]
fn appends_from_the_same_backing_buffer() {
    let source = format!("{NAMES}{TURNS}");
    assert_runs(
        &source,
        "red forest red forest red forest forest\nforest red forest red forest red forest\n",
    );
}

#[test]
fn replaces_a_bounded_element_in_a_unique_list() {
    let source = format!(
        "{NAMES}{}",
        "
main!(host) -> (
  args = host.args!()
  items = names(args.len() + 1)
  updated = items.set(0, \"blue\")
  host.println!(updated.join(\" \"))
  host.exit!(0)
)
"
    );
    let report = layout(&source);
    assert!(report.contains("bounded, 7 bytes, length at most 6"));
    assert_runs(&source, "blue forest\n");
}

#[test]
fn uses_the_lengths_proven_for_built_text() {
    let examples = [
        (
            "Str.from_ascii(List.range(3 + at % 5).map(|_| 'a')).ok_or(\"\")",
            "bounded, 8 bytes, length at most 7",
            "79\n97\n",
        ),
        (
            "Str.from_utf8(List.range(3 + at % 5).map(|_| 'a')).ok_or(\"\")",
            "bounded, 8 bytes, length at most 7",
            "79\n97\n",
        ),
        (
            "(at % 100).inspect()",
            "bounded, 3 bytes, length at most 2",
            "32\n51\n",
        ),
        (
            r#""v${(at % 100).inspect()}!""#,
            "bounded, 5 bytes, length at most 4",
            "64\n118\n",
        ),
        (
            "Str.hex(List.range(9 + at % 5).map(|_| 'a'))",
            "slice, store reaches length 26",
            "350\n54\n",
        ),
    ];
    for (expr, expected, output) in examples {
        let source = TREE.replace(
            "if at % 2 == 0 then \"AB0001\" else \"CD2345\"",
            &format!("({expr})"),
        );
        assert_eq!(layout(&source).contains(expected), ENABLED, "{expr}");
        assert_runs(&source, output);
    }
}

fn layout(source: &str) -> String {
    let package = Package::new("bounded-layout", source);
    let ran = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["report", "--runtime"])
        .arg(package.entry())
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    String::from_utf8(ran.stdout).unwrap()
}

fn assert_runs(source: &str, expected: &str) {
    let package = Package::new("bounded-run", source);
    let ran = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, expected);
}
