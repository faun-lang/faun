//! Observations for `just compare`. Both builds run this same corpus.
use crate::support::{self, Package};
use faun_machine::ir::{Binary, Program};
use faun_machine::programs::{self, image};
use faun_machine::targets::{SymbolTable, Target, compile};
use std::path::Path;

#[path = "../../../machine/tests/support/ladder.rs"]
mod ladder;

/// Programs built at the tier a target reads, for what a backend does with
/// IR it was passed.
fn corpus() -> [(&'static str, Program); 12] {
    [
        ("two and two", programs::two_and_two()),
        ("hello world", programs::hello_world()),
        ("a call", programs::calls_a_function()),
        ("recursion", programs::recurses()),
        ("values across a call", programs::values_survive_a_call()),
        ("a global", programs::counts_in_a_global()),
        ("a computed length", programs::writes_computed_length()),
        ("eight bits", programs::wraps_at_eight_bits()),
        ("a flag", programs::branches_on_a_flag_it_read()),
        ("a carried total", programs::carries_a_total_into_an_arm(3)),
        ("a step first", programs::counts_down_before_it_branches(3)),
        ("a long arm", programs::a_branch_over_a_long_arm(40, true)),
    ]
}

/// A program that leaves with one more than what standard output took of
/// an empty write: what the examples read as a count nothing knows before
/// the program runs, which allocates nothing.
const WROTE_NOTHING: &str = "main!(host) -> (
  wrote = host.stdout.write_some!([])
  count = wrote.ok_or(0) + 1
  host.exit!(U8.wrap(count))
)
";

/// The examples whose sizes are recorded.
const EXAMPLES: [&str; 10] = [
    "exit",
    "two-and-two",
    "double",
    "leave",
    "bool",
    "nat",
    "width",
    "argc",
    "expressions",
    "hello",
];

const COUNTED_NOTHING: &str = "main!(host) -> (
  args = host.args!()
  count = args.size()
  host.exit!(0)
)";

fn lower(path: &Path, target: &dyn Target) -> Program {
    let barb = support::lower_to_barb(path, target)
        .unwrap_or_else(|err| panic!("{}: {}", path.display(), err.message));
    faun_driver::lower_to_machine_ir(&faun_driver::optimize(barb, target), target).unwrap()
}

fn observe(target: &dyn Target, name: &str, bytes: &[u8]) {
    println!(
        "FAUN\t{}\t{name}\tbytes\t{}\t{}",
        target.name(),
        bytes.len(),
        blake3::hash(bytes)
    );
}

fn samples(target: &dyn Target) {
    for (name, text) in ladder::LADDER
        .into_iter()
        .chain([("reading the count", COUNTED_NOTHING)])
    {
        let package = Package::verbatim("ladder", text);
        let program = lower(&package.entry(), target);
        observe(
            target,
            name,
            &compile(target, &program, SymbolTable::Omitted).unwrap(),
        );
    }
    for (name, program) in corpus() {
        observe(target, name, &image(target, &program));
    }
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../machine/tests/support/examples");
    let empty = Package::verbatim("empty", WROTE_NOTHING);
    observe(
        target,
        "an empty write",
        &image(target, &lower(&empty.entry(), target)),
    );
    for name in EXAMPLES {
        let program = lower(&examples.join(format!("{name}.fn")), target);
        observe(target, name, &image(target, &program));
    }
    for (name, op) in [
        ("runtime Mul", Binary::Mul),
        ("runtime Div", Binary::Div),
        ("runtime Mod", Binary::Mod),
    ] {
        let program = programs::arithmetic::cases(16, op, &[(65535, 1)]);
        observe(target, name, &image(target, &program));
    }
}

const HELLO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/hello.fn");

fn hello(target: &dyn Target) -> Vec<u8> {
    compile(
        target,
        &lower(Path::new(HELLO), target),
        SymbolTable::Omitted,
    )
    .unwrap()
}

#[test]
fn hello_world_fits_each_target() {
    faun_driver::load_standard();
    let budgets: [(&dyn Target, usize); 5] = [
        (&faun_x86_64::X86_64_LINUX, 268),
        (&faun_x86_64::X86_64_WINDOWS, 2048),
        (&faun_aarch64::Aarch64Macos, 16_599),
        (&faun_wasm32::Wasm32Wasi, 312),
        (&faun_mos6502::Mos6502Sim65, 202),
    ];
    for (target, limit) in budgets {
        let size = hello(target).len();
        assert!(
            size <= limit,
            "{}: {size} bytes, limit {limit}",
            target.name()
        );
    }
}

#[test]
#[ignore = "measures images for just compare"]
fn compare_linux() {
    images(&faun_x86_64::X86_64_LINUX);
}

#[test]
#[ignore = "measures images for just compare"]
fn compare_wasi() {
    images(&faun_wasm32::Wasm32Wasi);
}

#[test]
#[ignore = "measures images for just compare"]
fn compare_sim65() {
    images(&faun_mos6502::Mos6502Sim65);
}

#[test]
#[ignore = "measures images for just compare"]
fn compare_macos() {
    images(&faun_aarch64::Aarch64Macos);
}

#[test]
#[ignore = "measures images for just compare"]
fn compare_windows() {
    images(&faun_x86_64::X86_64_WINDOWS);
}

fn images(target: &dyn Target) {
    faun_driver::load_standard();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    observe(target, "examples/hello", &hello(target));
    if support::MACHINES.contains(&target.name()) {
        samples(target);
    }
    if std::env::var_os("FAUN_COMPARE_QUICK").is_some() {
        return;
    }
    for suite in ["workloads", "probes"] {
        for file in std::fs::read_dir(root.join("tests").join(suite)).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_none_or(|ext| ext != "fn") {
                continue;
            }
            let name = format!("{suite}/{}", path.file_stem().unwrap().to_str().unwrap());
            let program = lower(&path, target);
            match compile(target, &program, SymbolTable::Omitted) {
                Ok(bytes) => observe(target, &name, &bytes),
                Err(reason) => println!("FAUN\t{}\t{name}\trejected\t{reason:?}", target.name()),
            }
        }
    }
}

pub(super) fn optimization(name: &str, achieved: bool) {
    println!("FAUN\tir\t{name}\toptimized\t{}", u8::from(achieved));
}
