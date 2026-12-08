//! Tests of where a block lies: a buffer of 128 KiB or more is a mapping of
//! its own, which grows by `remap` rather than by a copy, a program with no
//! buffer has no mapped blocks at all, and the heap of smaller blocks is one
//! run in a reservation, or past the image where none can be made.

mod support;

use std::process::Command;

use support::emitted::{Emitted, Stage};
use support::{Package, run_counting_calls};

const LENGTH: &str = "
    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.len().to_str()

    main!(host) -> host.run_stdin!(app)
";

#[test]
fn input_read_whole_is_copied_once_into_a_growing_mapping() {
    let package = Package::new("read-whole", LENGTH);
    let run = |bytes: usize| run_counting_calls(&package.entry(), &vec![7; bytes]);
    let (half, whole) = (run(1 << 19), run(1 << 20));
    assert_eq!(whole.written.trim(), "1048576");
    assert!(whole.calls_to("nat.map") >= 1);
    // The second half is copied once from where each read put it, and not
    // again as the list grows past it.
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

        main!(host) -> host.exit!(if total(built(host.argument_count)) == 7 then 0 else 1)
        ",
    );
    assert!(!emitted.has("nat.map"));
    assert!(emitted.has("nat.release"));
}

/// Run the program built from `package`, what it writes limited to 2 GiB
/// and its address space to `kib` where that is given, and return what it
/// printed.
fn printed_within(package: &Package, kib: Option<u32>) -> String {
    let image = package.entry().with_extension("bin");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("build")
        .arg(format!("--output={}", image.display()))
        .arg(package.entry())
        .status()
        .unwrap();
    assert!(built.success());
    let limit = kib.map_or(String::new(), |kib| format!("ulimit -v {kib}; "));
    let output = Command::new("sh")
        .args([
            "-c",
            &format!("ulimit -d 2097152; {limit}exec \"$0\""),
            &image.display().to_string(),
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn heap_grows_where_no_addresses_can_be_reserved() {
    let package = Package::new(
        "limited",
        "
        Tree : [Leaf, Node(Tree, Tree)]

        made : Nat -> Tree
        made(0) -> Leaf
        made(depth) -> Node(made(depth - 1), made(depth - 1))

        counted : Tree -> Nat
        counted(Leaf) -> 1
        counted(Node(left, right)) -> 1 + counted(left) + counted(right)

        main!(host) -> (
          host.println!(\"${counted(made(host.argument_count + 19))}\")
          host.exit!(0)
        )
        ",
    );
    assert_eq!(printed_within(&package, None), "2097151\n");
    assert_eq!(printed_within(&package, Some(64 * 1024)), "2097151\n");
}
