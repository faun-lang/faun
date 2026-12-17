//! A list literal of any length compiles on a test thread's stack, for every
//! target, and runs to the same result on each target that tests run on.

use std::time::{Duration, Instant};

use faun_armv6m_mkr1010::Armv6mMkr1010;
use faun_machine::targets::{SymbolTable, Target};
use faun_mos6502::Mos6502Sim65;
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64_LINUX;
use faun_x86_64_windows::X86_64_WINDOWS;

use crate::support::{Package, Ran, faun};

/// The 6502 holds no list longer than its 64 KiB of memory.
const ELEMENTS_6502: u32 = 20_000;
const ELEMENTS: u32 = 100_000;

fn long_literal(elements: u32) -> Package {
    let elements: Vec<String> = (0..elements).map(|n| (n % 7).to_string()).collect();
    let source = format!(
        "table : List(Nat)\ntable = [{}]\n\nmain! : Host => []\nmain!(host) -> host.exit!(U8.wrap(table.sum() % 100))",
        elements.join(", ")
    );
    Package::new("long-list-literal", &source)
}

/// Below 126, the greatest status `wasmtime` lets a program exit with.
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
        faun_standard::load();
        let platform = faun_driver::platform(target);
        let barb = faun_frontend::lower_to_barb(&package.entry(), &platform)
            .unwrap_or_else(|error| panic!("{}: {}", target.name(), error.message));
        faun_driver::compile_barb(barb, target, SymbolTable::Omitted)
            .unwrap_or_else(|error| panic!("{}: {}", target.name(), error.message));
    }
    assert_eq!(long.run(), u32::try_from(expected(ELEMENTS)).unwrap());
}

/// No list on the 6502 is this long, so building it could only fail as the
/// program ran. It is refused where it is written, on every target that
/// shares the limit and on no other.
#[test]
fn list_literal_longer_than_any_list_is_refused_at_the_literal() {
    let package = long_literal(70_000);
    faun_standard::load();
    let error =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&Mos6502Sim65))
            .expect_err("a 70,000-element list cannot be built on the 6502");
    assert_eq!(
        error.message,
        "this list has 70000 elements, but a list on mos6502-sim65 holds at most 65534"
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

/// A literal with an element known only when the program runs in every
/// thousand, so the program builds it, a cell at a time.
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
        "main! : Host => []\nmain!(host) -> (\n  args = host.args!()\n  n = args.len()\n  table = [{}]\n  host.exit!(U8.wrap(table.sum() % 100))\n)",
        elements.join(", ")
    );
    Package::new("built-list-literal", &source)
}

fn compile_time(package: &Package) -> Duration {
    faun_standard::load();
    let start = Instant::now();
    let platform = faun_driver::platform(&X86_64_LINUX);
    let barb = faun_frontend::lower_to_barb(&package.entry(), &platform)
        .unwrap_or_else(|error| panic!("{}", error.message));
    faun_driver::compile_barb(barb, &X86_64_LINUX, SymbolTable::Omitted)
        .unwrap_or_else(|error| panic!("{}", error.message));
    start.elapsed()
}

/// Eight times the elements take about eight times as long, and well under
/// the 64 times a quadratic pass would. One that asked every push about the
/// rest of its body once took 48 s for 100,000 elements.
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
