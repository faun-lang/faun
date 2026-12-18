//! Checks that a type of one constructor costs nothing to run: a program
//! that wraps its values builds the same image, byte for byte, as the same
//! program written with the values bare.
//!
//! Each wrapped value is built, kept in a list, picked out by index, held as
//! a record's field and read back through its pattern, on every target.
//!
//! A `Nat` wrapper is left out: its layout is the same, but a bare program's
//! lists of `Nat` share Barb's helpers with the program's other lists of
//! `Nat`, such as a range's, so Barb inlines differently.

use faun_machine::targets::{SymbolTable, Target};
use faun_mos6502::Mos6502Sim65;
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64_LINUX;

use crate::support::Package;

/// `{T}` is the item's type, `{BUILD}` makes one from the index `i`, and
/// `{READ}` is a lambda that takes one apart into a `Nat`.
const TEMPLATE: &str = "
    {DECLARATION}

    Holder : {item: {T}, n: Nat}

    made : Nat -> List({T})
    made(n) -> List.range(n).map(|i| {BUILD})

    picked : (List({T}), Nat, List({T})) -> List({T})
    picked(_, 0, out) -> out
    picked(items, left, out) -> picked(items, left - 1, items.get(left * 7 % items.len()).map_ok(|item| out.append(item)).ok_or(out))

    measure : ({T}) -> Nat
    measure(item) -> [item].map({READ}).sum()

    main! : Host => []
    main!(host) -> (
      args = host.args!()
      n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(100)
      chosen = picked(made(n), n, [])
      held = chosen.map(|item| {item: item, n: 1}).reverse()
      first = held.get(n / 3).map_ok(.item).map_ok(measure).ok_or(0)
      total = chosen.map({READ}).sum() + held.map(|holder| measure(holder.item) + holder.n).sum() + first
      host.println!(\"${total}\")
      host.exit!(0)
    )
";

struct Spelling {
    declaration: &'static str,
    item: &'static str,
    build: &'static str,
    read: &'static str,
}

struct Case {
    name: &'static str,
    wrapped: Spelling,
    bare: Spelling,
}

fn written(spelling: &Spelling) -> String {
    TEMPLATE
        .replace("{DECLARATION}", spelling.declaration)
        .replace("{T}", spelling.item)
        .replace("{BUILD}", spelling.build)
        .replace("{READ}", spelling.read)
}

fn image(package: &Package, target: &dyn Target) -> Vec<u8> {
    let barb = faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(target))
        .unwrap_or_else(|error| panic!("{}", error.message));
    let program = faun_driver::optimize(barb, target);
    faun_machine::lower_to_machine_ir(&program, &target.routines())
        .and_then(|ir| target.compile_machine_ir_with(&ir, SymbolTable::Omitted))
        .unwrap()
}

fn assert_same_images(case: &Case, targets: &[&dyn Target]) {
    let wrapped = Package::new(&format!("{}-wrapped", case.name), &written(&case.wrapped));
    let bare = Package::new(&format!("{}-bare", case.name), &written(&case.bare));
    for &target in targets {
        assert!(
            image(&wrapped, target) == image(&bare, target),
            "{}: the wrapped program's image differs on {}",
            case.name,
            target.name()
        );
    }
}

const EVERY_TARGET: [&dyn Target; 3] = [&X86_64_LINUX, &Wasm32Wasi, &Mos6502Sim65];

#[test]
fn scalar_wrapper_costs_nothing() {
    let case = Case {
        name: "erased-scalar",
        wrapped: Spelling {
            declaration: "Count : [Count(U64)]",
            item: "Count",
            build: "Count(U64.wrap(i * 3))",
            read: "|Count(m)| m.to_nat()",
        },
        bare: Spelling {
            declaration: "",
            item: "U64",
            build: "U64.wrap(i * 3)",
            read: "|m| m.to_nat()",
        },
    };
    assert_same_images(&case, &EVERY_TARGET);
}

#[test]
fn string_wrapper_costs_nothing() {
    let case = Case {
        name: "erased-string",
        wrapped: Spelling {
            declaration: "Email : [Email(Str)]",
            item: "Email",
            build: "Email(\"a${i}\")",
            read: "|Email(m)| m.len()",
        },
        bare: Spelling {
            declaration: "",
            item: "Str",
            build: "\"a${i}\"",
            read: "|m| m.len()",
        },
    };
    assert_same_images(&case, &EVERY_TARGET);
}

#[test]
fn float_wrapper_costs_nothing() {
    let case = Case {
        name: "erased-float",
        wrapped: Spelling {
            declaration: "Celsius : [Celsius(F64)]",
            item: "Celsius",
            build: "Celsius(F64.round_of_nat(i))",
            read: "|Celsius(m)| m.to_bits().to_nat() % 1000",
        },
        bare: Spelling {
            declaration: "",
            item: "F64",
            build: "F64.round_of_nat(i)",
            read: "|m| m.to_bits().to_nat() % 1000",
        },
    };
    // The 6502 has no floats.
    assert_same_images(&case, &[&X86_64_LINUX, &Wasm32Wasi]);
}

#[test]
fn record_wrapper_costs_nothing() {
    let case = Case {
        name: "erased-record",
        wrapped: Spelling {
            declaration: "Point : {x: Nat, y: Nat}",
            item: "Point",
            build: "Point({x: i, y: i * 2})",
            read: "|Point({x, y})| x + y",
        },
        bare: Spelling {
            declaration: "",
            item: "{x: Nat, y: Nat}",
            build: "{x: i, y: i * 2}",
            read: "|{x, y}| x + y",
        },
    };
    assert_same_images(&case, &EVERY_TARGET);
}

#[test]
fn positional_wrapper_costs_nothing() {
    let case = Case {
        name: "erased-positional",
        wrapped: Spelling {
            declaration: "Date : [Date(Int, Nat, Nat)]",
            item: "Date",
            build: "Date(Int.of_nat(i), i % 12, i % 28)",
            read: "|Date(y, m, d)| y.abs() + m + d",
        },
        bare: Spelling {
            declaration: "",
            item: "(Int, Nat, Nat)",
            build: "(Int.of_nat(i), i % 12, i % 28)",
            read: "|(y, m, d)| y.abs() + m + d",
        },
    };
    assert_same_images(&case, &EVERY_TARGET);
}
