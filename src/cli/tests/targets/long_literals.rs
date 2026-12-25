//! Tests that a list literal of any length compiles for every target on the
//! stack of a test thread, and gives the same result on each target that the
//! tests can run.

use std::time::{Duration, Instant};

use faun_armv6m::Armv6mMkr1010;
use faun_machine::targets::{SymbolTable, Target};
use faun_mos6502::Mos6502Sim65;
use faun_wasm32::Wasm32Wasi;
use faun_x86_64::X86_64_LINUX;
use faun_x86_64::X86_64_WINDOWS;

use crate::support::{Package, Ran, faun};

/// A list on the 6502 has to fit in its 64 KiB of memory.
const ELEMENTS_6502: u32 = 20_000;
const ELEMENTS: u32 = 100_000;

fn long_literal(elements: u32) -> Package {
    let elements: Vec<String> = (0..elements).map(|n| (n % 7).to_string()).collect();
    let source = format!(
        "table : List(Nat)\ntable = [{}]\n\nmain!(host) -> host.exit!(U8.wrap(table.sum() % 100))",
        elements.join(", ")
    );
    Package::new("long-list-literal", &source)
}

/// Returns the exit status. It is kept below 126 because `wasmtime` rejects
/// higher statuses.
fn expected(elements: u32) -> i32 {
    let sum: u32 = (0..elements).map(|n| n % 7).sum();
    i32::try_from(sum % 100).unwrap()
}

#[test]
fn long_list_literal_compiles_on_a_test_thread_for_every_target() {
    let long = long_literal(ELEMENTS);
    let shorter = long_literal(ELEMENTS_6502);
    let targets: [(&dyn Target, &Package); 5] = [
        (&X86_64_LINUX, &long),
        (&Wasm32Wasi, &long),
        (&Armv6mMkr1010, &long),
        (&X86_64_WINDOWS, &long),
        (&Mos6502Sim65, &shorter),
    ];
    for (target, package) in targets {
        faun_driver::load_standard();
        let platform = faun_driver::platform(target);
        let barb = faun_frontend::lower_to_barb(&package.entry(), &platform)
            .unwrap_or_else(|error| panic!("{}: {}", target.name(), error.message));
        faun_driver::compile_barb(barb, target, SymbolTable::Omitted)
            .unwrap_or_else(|error| panic!("{}: {}", target.name(), error.message));
    }
    assert_eq!(long.run(), u32::try_from(expected(ELEMENTS)).unwrap());
}

/// The 6502 can't hold a list this long, so building it could only fail while
/// the program runs. The compiler rejects the literal instead, on every target
/// with the same limit and on no others.
#[test]
fn list_literal_longer_than_any_list_is_refused_at_the_literal() {
    let package = long_literal(70_000);
    faun_driver::load_standard();
    let error =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&Mos6502Sim65))
            .expect_err("a 70,000-element list cannot be built on the 6502");
    assert_eq!(
        error.message,
        "this list has 70000 elements, but one on mos6502-sim65 has at most 65534"
    );
    let location = error.location().expect("the error points at the literal");
    assert!(location.text.starts_with("table = ["), "{}", location.text);
    assert_eq!(location.column, 9);
    faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
        .expect("x86-64 holds a list of 70,000 elements");
}

#[test]
fn long_list_literal_runs_on_every_machine() {
    let runs = [
        ("x86_64-linux", ELEMENTS),
        ("wasm32-wasi", ELEMENTS),
        ("mos6502-sim65", ELEMENTS_6502),
    ];
    for (target, elements) in runs {
        let package = long_literal(elements);
        let Ran { status, stderr, .. } =
            faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(expected(elements)), "{target}: {stderr}");
    }
}

/// Returns a program whose literal has an element in every thousand that is
/// known only when the program runs. So the program builds the list, one
/// element at a time.
fn built_at_run_time(elements: u32) -> Package {
    let elements: Vec<String> = (0..elements)
        .map(|n| {
            if n % 1000 == 0 {
                "n".to_owned()
            } else {
                (n % 7).to_string()
            }
        })
        .collect();
    let source = format!(
        "main!(host) -> (\n  args = host.args!()\n  n = args.size()\n  table = [{}]\n  host.exit!(U8.wrap(table.sum() % 100))\n)",
        elements.join(", ")
    );
    Package::new("built-list-literal", &source)
}

fn compile_time(package: &Package) -> Duration {
    faun_driver::load_standard();
    let start = Instant::now();
    let platform = faun_driver::platform(&X86_64_LINUX);
    let barb = faun_frontend::lower_to_barb(&package.entry(), &platform)
        .unwrap_or_else(|error| panic!("{}", error.message));
    faun_driver::compile_barb(barb, &X86_64_LINUX, SymbolTable::Omitted)
        .unwrap_or_else(|error| panic!("{}", error.message));
    start.elapsed()
}

/// Eight times the elements should take about eight times as long. A quadratic
/// pass would take 64 times as long.
#[test]
fn literal_built_at_run_time_compiles_in_linear_time() {
    let small_package = built_at_run_time(10_000);
    let small = compile_time(&small_package);
    let large = compile_time(&built_at_run_time(80_000));
    assert!(
        large < small * 20,
        "10,000 elements took {small:?} and 80,000 took {large:?}"
    );
    let sum: u32 = (0..10_000)
        .map(|n| if n % 1000 == 0 { 1 } else { n % 7 })
        .sum();
    assert_eq!(small_package.run(), sum % 100);
}
