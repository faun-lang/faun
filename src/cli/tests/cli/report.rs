use std::path::Path;
use std::process::Command;

fn report(target: &str, name: &str) -> String {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/report")
        .join(format!("{name}.fn"));
    report_file(target, &source, &[])
}

fn report_file(target: &str, source: &Path, flags: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["emit", "storage", "--facts", "--target", target])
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

/// Returns what is printed without `--facts`, which is the tags of each
/// definition.
fn tags(name: &str, flags: &[&str]) -> String {
    tags_from(
        Command::new(env!("CARGO_BIN_EXE_faun")).env_remove("FORCE_COLOR"),
        name,
        flags,
    )
}

fn painted_tags(name: &str) -> String {
    tags_from(
        Command::new(env!("CARGO_BIN_EXE_faun")).env("FORCE_COLOR", "1"),
        name,
        &[],
    )
}

fn tags_from(command: &mut Command, name: &str, flags: &[&str]) -> String {
    let output = command
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report"))
        .args(["emit", "storage"])
        .args(flags)
        .arg(format!("{name}.fn"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// Each copy of `spread` holds `item` in a different way, and only one copy of
/// `mirrored` has cells to reuse.
#[test]
fn tags_every_copy_of_a_definition_together() {
    assert_eq!(tags("tags", &[]), include_str!("../report/tags.txt"));
}

/// The work of a callback is reported at the callback, and isn't repeated at
/// the call that it is passed to.
///
/// In the same way, the work of one of the package's functions isn't repeated
/// at the calls to it.
#[test]
fn tags_an_operation_where_it_is_written() {
    assert_eq!(tags("calls", &[]), include_str!("../report/calls.txt"));
}

#[test]
fn tags_a_library_function_apart_from_its_callers() {
    let update = tags("tags", &["--only", "List.update"]);
    let lines: Vec<_> = update.lines().collect();
    assert_eq!(lines[0], "library/list.fn");
    assert!(lines[1].ends_with("in place · inlined"), "{update}");
    let own = tags("tags", &[]);
    assert!(!own.contains("List.update"), "{own}");
}

#[test]
fn colours_costs_apart_from_good_news() {
    let painted = painted_tags("reuse");
    assert!(painted.contains("\x1b[33mallocates\x1b[0m"), "{painted}");
    assert!(
        painted.contains("\x1b[32mno allocation\x1b[0m"),
        "{painted}"
    );
    let shown = painted_tags("tags");
    assert!(shown.contains("\x1b[2mno code\x1b[0m"), "{shown}");
    assert!(!tags("reuse", &[]).contains('\x1b'));
}

/// A library has no `main!`, so the report covers the code that its
/// expectations compile.
#[test]
fn tags_a_library() {
    let library = "../../../../examples/libraries/regex/src/regex";
    let shown = tags(library, &["--only", "Regex.is_match"]);
    assert!(shown.contains("Regex.is_match"), "{shown}");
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
fn reports_a_tree_that_cannot_use_a_region() {
    assert_eq!(
        report("mos6502-sim65", "tree"),
        include_str!("../report/tree-6502.txt"),
    );
}

#[test]
fn reports_constants_that_distinguish_barb_copies() {
    let source = crate::support::game_program("fasta");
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

/// Reading a line only searches the unread input and reserves room in it. So
/// the reader keeps its buffer, even though earlier lines share it.
///
/// The program does replace a byte, but in a list of its own.
#[test]
fn reads_lines_without_copying_the_unread_input() {
    let reader = report("x86_64-linux", "reader");
    assert!(reader.contains("replace in place if unique"), "{reader}");
    assert!(!reader.contains("on loop entry"), "{reader}");
}

#[test]
fn distinguishes_proven_in_place_updates_from_runtime_checks() {
    let unique = report("x86_64-linux", "unique");
    let shared = report("x86_64-linux", "shared");
    assert!(
        unique.contains("Mutation: in place on unique buffer"),
        "{unique}"
    );
    assert!(
        unique.contains("Buffer copies: if shared on loop entry"),
        "{unique}"
    );
    assert!(shared.contains("Mutation: in place if unique"), "{shared}");
    assert!(shared.contains("Buffer copies: if shared,"), "{shared}");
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

#[test]
fn distinguishes_local_storage_from_callee_and_host_effects() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/reuse.fn");
    let only = |name| report_file("x86_64-linux", &source, &["--only", name]);
    let main = only("main!");
    assert!(
        main.contains("Faun heap allocation: possible via build"),
        "{main}"
    );
    assert!(
        main.contains("Mutation: reuse cell if unshared via bump"),
        "{main}"
    );
    assert!(main.contains("Host effects: unknown via write!"), "{main}");
    assert!(!main.contains("Storage:"), "{main}");

    let bump = only("bump");
    assert!(bump.contains("Faun heap allocation: possible\n"), "{bump}");
    assert!(
        bump.contains("Mutation: reuse cell if unshared\n"),
        "{bump}"
    );
    let total = only("total");
    assert!(total.contains("Faun heap allocation: none"), "{total}");
    assert!(total.contains("Mutation: none"), "{total}");
    assert!(!total.contains("Host effects:"), "{total}");
}

#[test]
fn selects_one_layout_or_contract() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/tree.fn");
    let query = |flags: &[&str]| report_file("x86_64-linux", &source, flags);
    assert_eq!(
        query(&["--only", "main!"]),
        query(&["--only", "start main!"])
    );
    let layout = query(&["--only", "Tree"]);
    assert!(layout.contains("Tree: cell, 8 bytes"), "{layout}");
    assert!(
        layout.contains("region constructor 1 holds 16 bytes"),
        "{layout}"
    );
    assert!(
        !layout.contains("Functions") && !layout.contains("U8: scalar"),
        "{layout}"
    );
    let function = query(&["--only", "tree"]);
    assert!(function.contains("Functions\ntree\n"), "{function}");
    assert!(
        function.contains("Storage: allocate node in region"),
        "{function}"
    );
    assert!(
        !function.contains("Types") && !function.contains("tree reader"),
        "{function}"
    );
    let host = query(&["--only", "write!"]);
    assert!(
        host.contains("write!\n") && host.contains("word (copied by the host)"),
        "{host}"
    );
}

#[test]
fn rejects_passes_and_missing_definitions() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/report/tree.fn");
    for (flags, expected) in [
        (&["emit", "storage", "--after", "lower"][..], "--after"),
        (&["emit", "storage", "--only", "missing"], "missing"),
        (
            &["emit", "storage", "--facts", "--only", "missing"],
            "missing",
        ),
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(flags)
            .arg(&source)
            .output()
            .unwrap();
        assert!(
            !result.status.success() && result.stdout.is_empty(),
            "{result:?}"
        );
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(expected),
            "{result:?}"
        );
    }
}

#[test]
fn reporting_preserves_machine_contracts_and_operations() {
    use faun_machine::targets::Target;
    use faun_x86_64::X86_64_LINUX;
    let routines = X86_64_LINUX.routines();
    for name in ["returned-pieces", "tree", "family"] {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/report/{name}.fn"));
        let program =
            faun_frontend::lower_to_barb(&source, &faun_driver::platform(&X86_64_LINUX)).unwrap();
        let optimized = faun_driver::optimize(program, &X86_64_LINUX);
        let ordinary = faun_machine::lower_to_machine_ir(&optimized, &routines).unwrap();
        let reported = faun_machine::lower_to_machine_ir_reported(
            &optimized,
            &routines,
            &mut faun_machine::ir::Report::default(),
        )
        .unwrap();
        assert_eq!(ordinary.render(), reported.render(), "{name}");
        assert_eq!(ordinary.functions().len(), reported.functions().len());
        for (left, right) in ordinary.functions().iter().zip(reported.functions()) {
            assert_eq!(left.contract, right.contract, "{name}");
        }
    }
}
