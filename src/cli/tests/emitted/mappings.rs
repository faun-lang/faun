//! Tests how large buffers are allocated. A buffer of 128 KiB or more gets its
//! own mapping, which grows with `remap` and needs no copy. A program without
//! buffers doesn't include the code for mappings.

use crate::support::emitted::{Emitted, Stage};
use crate::support::{Package, run_counting_calls};

const LENGTH: &str = "
    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.size().inspect()

    main!(host) -> host.run_stdin!(app)
";

#[test]
fn input_read_whole_is_copied_once_into_a_growing_mapping() {
    let package = Package::new("read-whole", LENGTH);
    let program = package.compile();
    let run = |bytes: usize| program.count_calls(&vec![7; bytes]);
    let (half, whole) = (run(1 << 19), run(1 << 20));
    assert_eq!(whole.written.trim(), "1048576");
    assert!(whole.calls_to("nat.map") >= 1);
    // Each byte of the second half is copied once, from the place where it was
    // read. Growing the list must not copy it again.
    let stored = whole.stored_bytes - half.stored_bytes;
    assert!(stored < (1 << 19) * 5 / 4, "{stored} bytes stored");
}

#[test]
fn short_input_maps_nothing() {
    let package = Package::new("read-short", LENGTH);
    let called = run_counting_calls(&package.entry(), &[7; 1000]);
    assert_eq!(called.written.trim(), "1000");
    assert_eq!(called.calls_to("nat.map"), 0);
}

#[test]
fn program_without_buffers_maps_nothing() {
    let emitted = Emitted::of(
        Stage::Target,
        "
        Tree : [Leaf, Node(Tree, Nat, Tree)]

        built : Nat -> Tree
        built(0) -> Leaf
        built(n) -> Node(built(n - 1), n, built(n - 1))

        total : Tree -> Nat
        total(Leaf) -> 0
        total(Node(left, n, right)) -> total(left) + n + total(right)

        main!(host) -> (
          wrote = host.stdout.write_some!([])
          host.exit!(if total(built(wrote.ok_or(0) + 1)) == 7 then 0 else 1)
        )
        ",
    );
    assert!(!emitted.has("nat.map"));
    assert!(emitted.has("nat.release"));
}
