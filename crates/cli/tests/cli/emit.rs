//! Tests of what `faun emit` prints of a stage: machine IR as it is read,
//! and one definition in place of the whole program.

use crate::support::{Package, Ran, faun};

const SOURCE: &str = r#"
    import std {Succ}

    squares : Nat -> Nat
    squares(0) -> 0
    squares(Succ(left)) -> left * left + squares(left)

    main!(host) -> (
      n = Nat.from_utf8(host.args.get(1).ok_or([])).ok_or(1000)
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

fn inspect(arguments: &[&str]) -> Ran {
    let package = Package::new("inspect", SOURCE);
    let mut command = arguments.to_vec();
    command.extend(["--target", "x86_64-linux"]);
    faun(&command, &package.entry(), &[], b"")
}

#[test]
fn diff_compares_the_input_and_output_of_one_pass() {
    let ran = inspect(&["diff", "--pass", "lower", "--only", "squares"]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(
        ran.stdout
            .starts_with("--- machine:input\n+++ machine:lower\n@@"),
        "{}",
        ran.stdout
    );
    assert!(ran.stdout.contains("-squares("), "{}", ran.stdout);
    assert!(!ran.stdout.contains("main!"), "{}", ran.stdout);
    let ran = inspect(&["diff", "--pass", "inline", "--only", "absent"]);
    assert_ne!(ran.status, Some(0));
    assert!(ran.stderr.contains("no definition named"), "{}", ran.stderr);
}

#[test]
fn diff_resolves_passes_by_stage() {
    let ran = inspect(&["diff", "--pass", "simplify"]);
    assert_ne!(ran.status, Some(0));
    for name in ["barb:simplify", "machine:simplify"] {
        assert!(ran.stderr.contains(name), "{}", ran.stderr);
        let qualified = inspect(&["diff", "--pass", name]);
        assert_eq!(qualified.status, Some(0), "{}", qualified.stderr);
    }
    let ran = inspect(&["diff", "--pass", "missing"]);
    assert_ne!(ran.status, Some(0));
    assert!(ran.stderr.contains("--list-passes"), "{}", ran.stderr);
}

#[test]
fn time_reports_one_compilation_in_order() {
    let ran = inspect(&["time"]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    let mut lines = ran.stdout.lines();
    for expected in [
        "packages",
        "frontend",
        "  load",
        "  tokenize",
        "  parse",
        "  resolve",
        "  check",
        "  lower",
        "barb:inline",
        "machine:lower",
        "target:legalize",
        "emit",
        "total",
    ] {
        let row = lines
            .find(|line| line.ends_with(expected))
            .unwrap_or_else(|| panic!("missing {expected} in {}", ran.stdout));
        let (number, name) = row.split_once(" ms  ").unwrap();
        assert_eq!(name, expected);
        assert!(number.trim().parse::<f64>().unwrap() >= 0.0);
    }
    assert!(lines.next().is_none());
}

#[test]
fn inspect_tree_facts_with_or_without_the_definition() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/tree.fn");
    let query = |args: &[&str]| {
        let result = faun(args, &path, &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        result.stdout
    };
    let facts = query(&["report", "--facts", "--only", "tree"]);
    assert_eq!(query(&["facts", "--only", "tree"]), facts);
    assert!(facts.contains("fn tree\n  pure\n  tree builder"), "{facts}");
    assert!(!facts.contains("fn size"), "{facts}");
    let ty = query(&["report", "--facts", "--only", "Tree"]);
    assert!(ty.contains("Node field 1 (Tree): tag 0..1"), "{ty}");
    assert!(!ty.contains("fn tree"), "{ty}");
    let annotated = query(&["emit", "barb", "--only", "tree", "--facts"]);
    for fact in facts.lines().skip(2) {
        assert!(
            annotated.contains(&format!("# {}", fact.trim())),
            "{annotated}"
        );
    }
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
                .contains("--facts requires final optimized Barb")
        );
    }
    let result = inspect(&["report", "--facts", "--only", "cubes"]);
    assert_ne!(result.status, Some(0));
    assert!(
        result.stderr.contains("no type or function named `cubes`"),
        "{}",
        result.stderr
    );
}
