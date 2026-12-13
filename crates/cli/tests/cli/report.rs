use std::path::Path;
use std::process::Command;

#[path = "../report/robustness.rs"]
mod robustness;

fn report(target: &str, name: &str) -> String {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/report")
        .join(format!("{name}.fn"));
    report_file(target, &source, &[])
}

fn report_file(target: &str, source: &Path, flags: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["report", "--target", target])
        .args(flags)
        .arg(source)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}: {}",
        source.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn reports_current_value_and_object_forms() {
    let programs = [
        ("record", include_str!("../report/record.txt")),
        ("strings", include_str!("../report/strings.txt")),
        ("tree", include_str!("../report/tree.txt")),
        ("option_cell", include_str!("../report/option_cell.txt")),
        ("sum", include_str!("../report/sum.txt")),
    ];
    for (name, expected) in programs {
        assert_eq!(report("x86_64-linux", name), expected, "{name}");
    }
}

#[test]
fn reports_joined_fields_and_unbounded_stored_lists() {
    for (name, expected) in [
        ("family", include_str!("../report/family.txt")),
        (
            "family-dynamic",
            include_str!("../report/family-dynamic.txt"),
        ),
    ] {
        let output = report("x86_64-linux", name);
        let (_, families) = output.split_once("\nStored list families\n").unwrap();
        let (_, expected) = expected.split_once('\n').unwrap();
        assert_eq!(families, expected, "{name}");
    }
}

#[test]
fn reports_a_tree_that_cannot_use_a_region() {
    assert_eq!(
        report("mos6502-sim65", "tree"),
        include_str!("../report/tree-6502.txt"),
    );
}

#[test]
fn reports_constants_that_distinguish_barb_copies() {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/benchmarks-game/fasta/main.fn");
    let text = report_file("x86_64-linux", &source, &[]);
    let (_, variants) = text.split_once("\nSpecialized functions\n").unwrap();
    assert!(
        variants.contains(r#"parameter 2 = ">ONE Homo sapiens alu\n""#),
        "{variants}"
    );
    assert!(
        variants.contains(r#"parameter 2 = ">TWO IUB ambiguity codes\n""#),
        "{variants}"
    );
}

#[test]
fn keeps_constant_strings_in_their_compiled_instance() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/benchmarks-game/k-nucleotide/main.fn");
    let text = report_file("x86_64-linux", &source, &[]);
    let family = text
        .split("\nFamily ")
        .find(|family| {
            family
                .lines()
                .any(|line| line == "  Places: List<Str> elements")
        })
        .expect("the string elements have a family of their own");
    assert!(
        family.lines().any(|line| line == "  Interned: eligible"),
        "{family}"
    );
}

#[test]
fn reports_buffer_sources_for_each_returned_field() {
    let output = report("x86_64-linux", "returned-pieces");
    let functions = output
        .split_once("\nFunctions\n")
        .unwrap()
        .1
        .split("\nSpecialized functions\n")
        .next()
        .unwrap();
    let mut name = "";
    let mut pieces = String::new();
    for line in functions.lines().filter(|line| !line.is_empty()) {
        if !line.starts_with(' ') {
            name = line;
        } else if line.contains(" is a piece of parameter ") {
            use std::fmt::Write as _;
            writeln!(pieces, "{name}:{line}").unwrap();
        }
    }
    assert_eq!(pieces, include_str!("../report/returned-pieces.txt"));
}

#[test]
fn shows_host_calls_on_request() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/tree.fn");
    let brief = report_file("x86_64-linux", &source, &[]);
    let detailed = report_file("x86_64-linux", &source, &["--runtime"]);
    assert!(!brief.lines().any(|line| line == "argument_count"));
    assert!(detailed.lines().any(|line| line == "argument_count"));
    assert!(detailed.contains("word (copied by the host)"));
}

#[test]
fn distinguishes_proven_in_place_updates_from_runtime_checks() {
    let unique = report("x86_64-linux", "unique");
    let shared = report("x86_64-linux", "shared");
    let proved = "replace in place (unique buffer proved)";
    let checked = "replace in place if unique, copy if shared";
    assert!(
        unique.contains(proved) && !unique.contains(checked),
        "{unique}"
    );
    assert!(
        shared.contains(checked) && !shared.contains(proved),
        "{shared}"
    );
}
