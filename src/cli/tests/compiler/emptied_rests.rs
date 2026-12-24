//! A list that is stored lets go of its buffer where it is an empty rest.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support::{Package, faun};

/// The most bytes a program holds at once that makes 100 values, each from a
/// list of 10,000 bytes, and keeps them all.
fn most_live(make: &str, size: &str) -> u64 {
    let package = Package::new(
        "emptied",
        &format!(
            r#"
import faun {{Map}}

Part : [Full(List(U8)), Nothing]
Tree : [Leaf, Node(Tree, List(U8), Tree)]

main!(host) -> (
  count = host.args!().size()
  kept = made([], count * 100, U8.wrap(count))
  host.println!("${{kept.size()}}")
  total = kept.drop(host.args!().size() - 1).map(size).sum()
  host.println!("${{total}}")
  host.exit!(0)
)

made(out, 0, _) -> out
made(out, n, byte) -> made(out.append(make(List.repeat(byte, 10000 + n), n)), n - 1, byte)

make(bytes, n) -> {make}

size(value) -> {size}

rest_of : List(U8) -> List(U8)
rest_of([]) -> []
rest_of([first, *rest]) if rest.size() == 0 | first == 0 then rest
rest_of([_, *rest]) -> rest_of(rest)
"#
        ),
    );
    let ran = faun(&["census"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.starts_with("100\n"), "{}", ran.stdout);
    // Warnings that the template defines more than this program uses come first.
    let report = &ran.stderr[ran.stderr.find("\n{").map_or(0, |at| at + 1)..];
    let report: serde_json::Value = serde_json::from_str(report).unwrap();
    report["peak_live"]["live"].as_u64().unwrap()
}

#[test]
fn stored_empty_rests_release_their_buffers() {
    for (make, size) in [
        ("rest_of(bytes)", "value.size()"),
        ("bytes.drop(20000)", "value.size()"),
        ("bytes.keep(n - n)", "value.size()"),
        ("{n, left: rest_of(bytes)}", "value.n + value.left.size()"),
        (
            "(n, Ok(rest_of(bytes)))",
            "value is ((n, left) then n + left.ok_or([]).size())",
        ),
        (
            "Full(rest_of(bytes))",
            "value is (\n  Full(left) then left.size()\n  Nothing then 0\n)",
        ),
        (
            "Node(Leaf, rest_of(bytes), Leaf)",
            "value is (\n  Node(_, left, _) then left.size()\n  Leaf then 0\n)",
        ),
        (
            "Map.of_list([(n, rest_of(bytes))])",
            "value.get(1).ok_or([]).size()",
        ),
    ] {
        let live = most_live(make, size);
        assert!(live < 100_000, "{make} holds {live} bytes");
    }
}

/// How many empty buffers the program names that stores this for each of its
/// arguments.
fn empty_buffers(stored: &str) -> usize {
    let package = Package::new(
        "stored",
        &format!(
            r#"
main!(host) -> (
  host.println!("${{stored([], host.args!()).size()}}")
  host.exit!(0)
)

stored : (List(List(U8)), List(List(U8))) -> List(List(U8))
stored(out, []) -> out
stored(out, [bytes, *more]) -> {stored}
"#
        ),
    );
    let lowered = faun(
        &["emit", "machine", "--after", "lower"],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(lowered.status, Some(0), "{}", lowered.stderr);
    lowered.stdout.matches("buffer_empty").count()
}

#[test]
fn only_a_list_that_can_be_an_empty_rest_is_tested() {
    let read_from_a_list = empty_buffers("stored(out.append(bytes), more)");
    let nonempty = empty_buffers(
        "bytes.drop(3) is (\n  [] then stored(out, more)\n  left then stored(out.append(left), more)\n)",
    );
    let rest = empty_buffers("stored(out.append(bytes.drop(3)), more)");
    assert_eq!(nonempty, read_from_a_list);
    assert_eq!(rest, read_from_a_list + 1);
}
