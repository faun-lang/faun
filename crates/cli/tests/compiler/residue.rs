//! Tests of what each machine IR pass leaves behind in a program, counted
//! by kind, and the audit that prints those counts for the suite.

use std::path::{Path, PathBuf};

use crate::support::Package;
use faun_machine::ir::Residue;
use faun_machine::targets::Target;
use faun_x86_64_linux::X86_64_LINUX;

const TOTAL: &str = r#"
    total : Nat -> Nat
    total(n) -> List.range(n).fold(0, |sum, i| if i % 3 == 0 | i % 5 == 0 then sum + i else sum)

    main!(host) -> (
      n = Nat.from_utf8(host.args.get(1).ok_or([])).ok_or(1000)
      printed = host.println!("${total(n)}")
      host.exit!(0)
    )
    "#;

/// Each machine IR pass's name and what it left behind, for the x86-64
/// Linux target.
struct Counted(Vec<(&'static str, Residue)>);

impl Counted {
    fn of(source: &str) -> Self {
        Self::of_file(&Package::new("residue", source).entry())
    }

    fn of_file(entry: &Path) -> Self {
        let barb =
            faun_frontend::lower_to_barb(entry, &faun_driver::platform(&X86_64_LINUX)).unwrap();
        let barb = faun_driver::optimize(barb, &X86_64_LINUX);
        let mut rows = Vec::new();
        let mut row = |pass: &'static str, program: &faun_machine::ir::Program| {
            rows.push((pass, Residue::of(program)));
        };
        let machine =
            faun_machine::lower_to_machine_ir_watched(&barb, &X86_64_LINUX.routines(), &mut row)
                .unwrap();
        X86_64_LINUX.prepare_watched(&machine, &mut row).unwrap();
        Self(rows)
    }

    fn after(&self, pass: &str, kind: &str) -> usize {
        let (_, residue) = self
            .0
            .iter()
            .find(|(name, _)| *name == pass)
            .unwrap_or_else(|| panic!("no pass named {pass}"));
        let at = Residue::NAMES
            .iter()
            .position(|name| *name == kind)
            .unwrap_or_else(|| panic!("no kind named {kind}"));
        residue.counts()[at]
    }
}

/// The audit: every count after every pass, added up over the ratchet's
/// programs and over the probes. Run it with
/// `cargo nextest run -p faun --test compiler --run-ignored only --no-capture residue::`.
#[test]
#[ignore = "prints a table to read, and compiles a hundred programs"]
fn prints_counts_for_suite_and_probes() {
    let mut suite = programs_in("eval/workloads");
    suite.extend(BENCHMARKS.map(|name| crate::support::ratchet_program(name).join("main.fn")));
    for (group, programs) in [("suite", suite), ("probes", programs_in("eval/probes"))] {
        let mut passes: Vec<&'static str> = Vec::new();
        let mut totals: Vec<[usize; 16]> = Vec::new();
        for entry in &programs {
            for (at, (pass, residue)) in Counted::of_file(entry).0.iter().enumerate() {
                if totals.len() <= at {
                    passes.push(pass);
                    totals.push([0; 16]);
                }
                for (total, count) in totals[at].iter_mut().zip(residue.counts()) {
                    *total += count;
                }
            }
        }
        println!("{group}: {} programs", programs.len());
        println!("{:<16}{}", "pass", Residue::NAMES.join("\t"));
        for (pass, counts) in passes.iter().zip(&totals) {
            let counts: Vec<String> = counts.iter().map(usize::to_string).collect();
            println!("{pass:<16}{}", counts.join("\t"));
        }
        println!();
    }
}

/// The benchmarks the ratchet reads from faun-lang/examples.
const BENCHMARKS: [&str; 10] = [
    "binary-trees",
    "fannkuch-redux",
    "fasta",
    "k-nucleotide",
    "mandelbrot",
    "md5",
    "n-body",
    "pidigits",
    "sha256",
    "spectral-norm",
];

/// Every `main.fn` `folder` holds a folder for, in order.
fn programs_in(folder: &str) -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(root.join(folder))
        .unwrap()
        .map(|entry| entry.unwrap().path().join("main.fn"))
        .filter(|entry| entry.exists())
        .collect();
    entries.sort();
    entries
}

#[test]
fn counts_after_every_pass() {
    let counted = Counted::of(TOTAL);
    let passes: Vec<&str> = counted.0.iter().map(|(pass, _)| *pass).collect();
    let expected = faun_machine::MACHINE_PASSES
        .into_iter()
        .chain(faun_machine::targets::PREPARATION_PASSES)
        .collect::<Vec<_>>();
    assert_eq!(passes, expected);
    assert!(counted.after("lower", "instructions") > 0);
}

#[test]
fn pruning_leaves_no_unused_value() {
    let counted = Counted::of(TOTAL);
    assert!(counted.after("lower", "unused-values") > 0);
    assert_eq!(counted.after("prune", "unused-values"), 0);
    assert_eq!(counted.after("final-prune", "unused-values"), 0);
}

const SQUARES: &str = r#"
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

const WORDS: &str = r#"
    longest : List(List(U8)) -> Nat
    longest(words) -> words.fold(0, |most, word| if word.len() > most then word.len() else most)

    main!(host) -> (
      printed = host.println!("${longest(host.args)}")
      host.exit!(0)
    )
    "#;

/// What a target is given holds few values nothing reads, each a
/// conversion a later conversion read past once pruning had run. A count
/// above these is a pass that began leaving its work behind.
#[test]
fn target_is_given_pinned_unused_values() {
    for (name, source, unused) in [
        ("total", TOTAL, 0),
        ("squares", SQUARES, 0),
        ("words", WORDS, 0),
    ] {
        let counted = Counted::of(source);
        assert_eq!(counted.after("final-prune", "unused-values"), 0, "{name}");
        assert_eq!(counted.after("rotate", "unused-values"), unused, "{name}");
    }
}

#[test]
fn accumulating_leaves_no_unused_value() {
    // The sum's base answer is nothing to add, so the loop that carries the
    // total does not compute it.
    let counted = Counted::of(SQUARES);
    assert_eq!(counted.after("accumulate", "unused-values"), 0);
}
