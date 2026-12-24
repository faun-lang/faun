//! Tests of what `faun emit` prints of a stage: machine IR as it is read,
//! and one definition in place of the whole program.

use crate::support::{Package, Ran, faun};

const SOURCE: &str = r#"
    import faun {Succ}

    squares : Nat -> Nat
    squares(0) -> 0
    squares(Succ(left)) -> left * left + squares(left)

    main!(host) -> (
      args = host.args!()
      n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(1000)
      host.println!("${squares(n)}")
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
fn writes_constants_where_they_are_read() {
    let text = printed(&["machine", "--only", "squares"]);
    assert!(!text.contains("= const "), "{text}");
    assert!(text.contains("= Sub v") && text.contains(", 1\n"), "{text}");
}

#[test]
fn every_listed_pass_can_be_printed() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["emit", "--list-passes"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let listing = String::from_utf8(output.stdout).unwrap();
    assert_eq!(listing.lines().count(), 4);
    for line in listing.lines() {
        let (stage, names) = line.split_once(": ").unwrap();
        let mut last = String::new();
        for name in names.split_whitespace() {
            last = printed(&[stage, "--after", name]);
            assert!(!last.is_empty(), "{stage} {name}");
        }
        assert_eq!(last, printed(&[stage]), "{stage}");
    }
}

#[test]
fn pass_selection_respects_stage_and_definition() {
    let text = printed(&["barb", "--after", "inline", "--only", "squares"]);
    assert!(text.starts_with("squares("), "{text}");
    let ran = emitted(&["machine", "--after", "inline"]);
    assert_ne!(ran.status, Some(0));
    assert!(
        ran.stderr.contains("no pass named `inline` in machine"),
        "{}",
        ran.stderr
    );
    assert!(ran.stderr.contains("simplify"));
}

#[test]
fn annotates_types_and_functions_in_optimized_barb() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/tree.fn");
    let query = |args: &[&str]| {
        let result = faun(args, &path, &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        result.stdout
    };
    let all = query(&["emit", "barb", "--facts"]);
    assert!(all.contains("# Node field 1 (Tree): tag 0..1"), "{all}");
    let annotated = query(&["emit", "barb", "--only", "tree", "--facts"]);
    assert!(
        annotated.contains("# pure, not known to return\n  # tree builder"),
        "{annotated}"
    );
    assert!(annotated.contains("# result: tag 1"), "{annotated}");
    assert!(!annotated.contains("tree reader"), "{annotated}");
    assert!(annotated.contains("Leaf  # tag 0"), "{annotated}");
    assert!(annotated.contains("Nat.div(v0, 2)"), "{annotated}");
}

#[test]
fn avoids_applying_facts_to_another_program() {
    for args in [
        &["machine", "--facts"][..],
        &["barb", "--after", "inline", "--facts"],
    ] {
        let result = emitted(args);
        assert_ne!(result.status, Some(0));
        assert!(
            result
                .stderr
                .contains("`--facts` needs the Barb that the last pass returns")
        );
    }
    let result = emitted(&["barb", "--facts", "--only", "cubes"]);
    assert_ne!(result.status, Some(0));
    assert!(
        result.stderr.contains("no definition named `cubes`"),
        "{}",
        result.stderr
    );
}
