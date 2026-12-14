use std::path::Path;

use super::report_file;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Eligible,
    Partial,
    Gap,
    Rejected,
}

struct Case<'a> {
    file: &'a str,
    place: &'a str,
    form: &'a str,
    outcome: Outcome,
    reason: &'a str,
}

fn cases() -> impl Iterator<Item = Case<'static>> {
    include_str!("robustness/cases.tsv")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            let &[file, place, form, outcome, reason] = fields.as_slice() else {
                panic!("expected five columns in {line}");
            };
            let outcome = match outcome {
                "eligible" => Outcome::Eligible,
                "partial" => Outcome::Partial,
                "gap" => Outcome::Gap,
                "rejected" => Outcome::Rejected,
                _ => panic!("unknown outcome in {line}"),
            };
            Case {
                file,
                place,
                form,
                outcome,
                reason,
            }
        })
}

fn check(case: &Case<'_>) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/report/robustness")
        .join(case.file);
    let report = report_file("x86_64-linux", &source, &[]);
    let label = format!("  {}: ", case.form);
    let observed: Vec<_> = report
        .split("\nFamily ")
        .skip(1)
        .filter(|family| {
            family
                .lines()
                .any(|line| line.starts_with("  Places: ") && line.contains(case.place))
        })
        .filter_map(|family| family.lines().find_map(|line| line.strip_prefix(&label)))
        .collect();
    let expected = if case.outcome == Outcome::Eligible {
        "eligible".to_owned()
    } else {
        format!("skipped — {}", case.reason)
    };
    let reasons: Vec<_> = observed
        .iter()
        .map(|line| line.split_once(" (").map_or(*line, |(reason, _)| reason))
        .collect();
    assert!(
        matches_outcome(&reasons, &expected, case.outcome),
        "{} expected {expected}, observed {reasons:?}\n{report}",
        case.file
    );
}

fn matches_outcome(reasons: &[&str], expected: &str, outcome: Outcome) -> bool {
    match outcome {
        Outcome::Partial => {
            reasons.len() == 2 && reasons.contains(&"eligible") && reasons.contains(&expected)
        }
        _ => !reasons.is_empty() && reasons.iter().all(|reason| *reason == expected),
    }
}

fn check_outcome(outcome: Outcome) {
    for case in cases().filter(|case| case.outcome == outcome) {
        check(&case);
    }
}

#[test]
fn reports_eligible_stored_families() {
    check_outcome(Outcome::Eligible);
}

#[test]
fn proves_bounded_hands_even_with_an_unbounded_deck() {
    check_outcome(Outcome::Partial);
}

#[test]
fn rejects_longer_shared_calls_mixed_sources_and_second_owners() {
    check_outcome(Outcome::Rejected);
}

#[test]
fn gap_proves_more_of_the_natural_stored_families() {
    // Each row names the blocker where a natural program could use the form.
    check_outcome(Outcome::Gap);
}

#[test]
fn csv_search_fuses_the_split_without_storing_columns() {
    let report = super::report("x86_64-linux", "robustness/slices/csv-search");
    assert!(report.contains("split_into.counted_runs+List.find"));
    assert!(
        !report
            .lines()
            .any(|line| { line.starts_with("  Places: ") && line.contains("List<Str> elements") })
    );
}
