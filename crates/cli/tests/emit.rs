//! Tests of the parts of a stage `faun emit` prints: one definition, what
//! it calls, a pass's result, and what a pass changed.

mod support;

use support::{Package, Ran, faun};

const SOURCE: &str = r#"
    import std {Succ}

    squares : Nat -> Nat
    squares(0) -> 0
    squares(Succ(left)) -> left * left + squares(left)

    main!(host) -> (
      n = Nat.from_str(host.args.get(1).ok_or("1000")).ok_or(1000)
      printed = host.println!("${squares(n)}")
      host.exit!(0)
    )
    "#;

fn emitted(arguments: &[&str]) -> Ran {
    let package = Package::new("emit", SOURCE);
    let mut command = vec!["emit"];
    command.extend(arguments);
    command.extend(["--target", "x86_64-linux"]);
    faun(&command, &package.entry(), &[], b"")
}

fn printed(arguments: &[&str]) -> String {
    let Ran {
        status,
        stdout,
        stderr,
    } = emitted(arguments);
    assert_eq!(status, Some(0), "{stderr}");
    stdout
}

/// The names on the lines that begin a function's regions.
fn functions(text: &str) -> Vec<&str> {
    text.lines()
        .filter_map(|line| line.strip_prefix("# f"))
        .filter_map(|line| line.split_once(' '))
        .map(|(_, name)| name)
        .collect()
}

/// How many lines of `text` are instructions or how a region leaves.
fn instructions(text: &str) -> usize {
    text.lines().filter(|line| line.starts_with("  ")).count()
}

#[test]
fn prints_one_definition_of_each_stage() {
    for stage in ["machine", "claims", "target"] {
        let text = printed(&[stage, "--only", "squares"]);
        assert_eq!(functions(&text), ["squares"], "{stage}");
        assert!(!text.contains("data ="), "{stage}");
    }
    let barb = printed(&["barb", "--only", "squares"]);
    assert!(barb.starts_with("squares(v0: Nat) -> Nat =\n"), "{barb}");
    assert_eq!(barb.matches(" =\n").count(), 1, "{barb}");
}

#[test]
fn prints_definition_with_what_it_calls() {
    let alone = printed(&["target", "--only", "squares"]);
    let reached = printed(&["target", "--only", "squares", "--callees"]);
    let names = functions(&reached);
    assert!(names.len() > 1, "{names:?}");
    assert!(names.contains(&"squares"));
    assert!(!names.contains(&"start main!"));
    assert!(reached.len() > alone.len());
    let barb = printed(&["barb", "--only", "squares", "--callees"]);
    assert!(
        barb.contains("\nNat.mul(v0: Nat, v1: Nat) -> Nat = <mul>\n"),
        "{barb}"
    );
}

#[test]
fn names_definitions_where_none_matches() {
    for stage in ["barb", "machine"] {
        let Ran { status, stderr, .. } = emitted(&[stage, "--only", "cubes"]);
        assert_ne!(status, Some(0));
        assert!(stderr.contains("no definition named `cubes`"), "{stderr}");
        assert!(stderr.contains("squares"), "{stderr}");
    }
}

#[test]
fn nests_regions_and_ends_them_where_they_leave() {
    let text = printed(&["machine", "--only", "squares"]);
    assert!(!text.contains("<no terminator>"), "{text}");
    let nested = text
        .lines()
        .filter(|line| line.starts_with("    r") && line.ends_with("):"))
        .count();
    assert!(nested > 0, "{text}");
}

#[test]
fn compact_leaves_out_constants() {
    let full = printed(&["machine", "--only", "squares"]);
    let compact = printed(&["machine", "--only", "squares", "--compact"]);
    assert!(full.contains("= const "));
    assert!(!compact.contains("= const "), "{compact}");
    assert!(instructions(&compact) < instructions(&full));
}

#[test]
fn prints_pass_result_and_what_it_changed() {
    let lowered = printed(&["machine", "--after", "lower"]);
    let pruned = printed(&["machine", "--after", "prune"]);
    assert!(instructions(&pruned) < instructions(&lowered));
    let pruned = printed(&["machine", "--after", "prune", "--only", "squares"]);
    // The function is a loop only once the last machine pass has run.
    assert!(
        !pruned.contains("= loop r") && !pruned.contains("  loop r"),
        "{pruned}"
    );
    let changes = printed(&["machine", "--after", "accumulate", "--changes"]);
    assert!(changes.starts_with("# accumulate changed "), "{changes}");
    assert!(changes.contains(" lines of squares\n"), "{changes}");
    assert!(
        changes
            .lines()
            .any(|line| line.starts_with("+ ") && line.contains("loop r"))
    );
    assert!(
        changes
            .lines()
            .any(|line| line.starts_with("- ") && line.contains("call squares"))
    );
    assert_eq!(functions(&changes.replace("\n  # f", "\n# f")), ["squares"]);
    let nothing = printed(&["machine", "--after", "fronts", "--changes"]);
    assert_eq!(nothing, "# fronts changed nothing\n");
}

#[test]
fn rejects_pass_it_does_not_have() {
    let Ran { status, stderr, .. } = emitted(&["machine", "--after", "polish"]);
    assert_ne!(status, Some(0));
    assert!(
        stderr.contains("no machine IR pass is named `polish`"),
        "{stderr}"
    );
    assert!(stderr.contains("lower, fronts, simplify"), "{stderr}");
    let Ran { status, stderr, .. } = emitted(&["machine", "--changes"]);
    assert_ne!(status, Some(0));
    assert!(stderr.contains("--after PASS"), "{stderr}");
}
