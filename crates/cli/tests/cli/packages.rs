//! A package is checked whole: every definition it writes that can be checked
//! on its own is checked, whether or not anything calls it. An entry defining
//! `main!` makes it an application, whose Barb starts there; without one it
//! is a library, which the frontend checks and which never reaches Barb.

use crate::support::Package;

use faun_machine::targets::{SymbolTable, Target};
use faun_x86_64_linux::X86_64_LINUX;

#[test]
fn library_checks_frontend_only() {
    let package = Package::verbatim("library", "double : Nat -> Nat\ndouble(n) -> n + n\n");
    assert!(matches!(
        faun_frontend::check_package(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap(),
        faun_frontend::Package::Library
    ));
    let error =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap_err();
    assert!(error.message.contains("no `main!` to build"));
    assert_eq!(error.help, ["write a clause `main!(host) -> ...`"]);
    let wrong = Package::verbatim(
        "wrong-library",
        "double : Nat -> Nat\ndouble(n) -> n + True\n",
    );
    assert!(
        faun_frontend::check_package(&wrong.entry(), &faun_driver::platform(&X86_64_LINUX))
            .is_err()
    );
}

#[test]
fn builds_only_reachable() {
    let package = Package::verbatim(
        "unused",
        "import std.host {Host}\n\nunused : Nat -> Nat\nunused(n) -> n * 3\n\n\
         main! : Host => []\nmain!(host) -> host.exit!(7)\n",
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    assert!(barb.render().contains("unused(v0: Nat) -> Nat ="));
    let optimized = faun_driver::optimize(barb.clone(), &X86_64_LINUX);
    let machine = faun_machine::lower_to_machine_ir(&optimized, &X86_64_LINUX.routines()).unwrap();
    assert!(!machine.render().contains("unused"));
    faun_driver::compile_barb(barb, &X86_64_LINUX, SymbolTable::Omitted).unwrap();
}

/// The guard is a `Bool` evaluated before the match that builds the value,
/// yet it bounds the field: a number read back out of the wrapper is a word
/// below the guard's bound, not a natural of any size.
#[test]
fn bool_guard_bounds_match() {
    let package = Package::verbatim(
        "guarded",
        "import std.host {Host}\n\n\
         Small : Nat.(\n\
         \x20 from_nat : Nat -> Result(Small, [TooBig])\n\
         \x20 from_nat(n) if fits(n) then Ok(Small(n))\n\
         \x20 from_nat(_) -> Err(TooBig)\n\n\
         \x20 digits : Small -> Nat\n\
         \x20 digits(Small(n)) -> count(n)\n\
         )\n\n\
         fits : Nat -> Bool\n\
         fits(n) -> n >= 1 & n <= 3999\n\n\
         count : Nat -> Nat\n\
         count(0) -> 0\n\
         count(n) -> 1 + count(n / 10)\n\n\
         main! : Host => []\n\
         main!(host) -> (\n\
         \x20 args = host.args!()\n\
         \x20 digits = Small.from_nat(args.len() * 1000).map_ok(|small| small.digits()).ok_or(0)\n\
         \x20 host.exit!(U8.wrap(digits))\n\
         )\n",
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let machine = faun_machine::lower_to_machine_ir(&barb, &X86_64_LINUX.routines()).unwrap();
    let rendered = machine.render();
    assert!(rendered.contains("count(v0: 0..3999)"), "{rendered}");
}

#[test]
fn folds_shared_loop_argument() {
    let package = Package::verbatim(
        "invariant",
        "import std.host {Host}\nimport std {Succ}\n\n\
         seek : (List(U8), Nat) -> Nat\n\
         seek(name, _) if name.contains(0) then 1\n\
         seek(_, 0) -> 0\n\
         seek(name, Succ(fuel)) -> seek(name, fuel)\n\n\
         main! : Host => []\n\
         main!(host) -> (\n\
         \x20 args = host.args!()\n\
         \x20 host.exit!(U8.wrap(seek(\"a.txt\".to_utf8(), args.len())))\n\
         )\n",
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    assert!(barb.render().contains("List.any"));
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let rendered = barb.program().render();
    assert!(!rendered.contains("List.any"), "{rendered}");
}

#[test]
fn specializes_loop_per_string() {
    let seek = "seek : (List(U8), Nat) -> Nat\n\
                seek(name, _) if name.contains(0) then 1\n\
                seek(_, 0) -> 0\n\
                seek(name, Succ(fuel)) -> seek(name, fuel)\n\n\
                count : (List(U8), Nat) -> Nat\n\
                count(_, 0) -> 0\n\
                count(name, Succ(fuel)) -> name.len() + count(name, fuel)\n\n";
    let package = Package::verbatim(
        "specialized",
        &format!(
            "import std.host {{Host}}\nimport std {{Succ}}\n\n{seek}\
             main! : Host => []\n\
             main!(host) -> (\n  \
               args = host.args!()\n  \
               n = args.len()\n  \
               host.exit!(U8.wrap(seek(\"a.txt\".to_utf8(), n) + seek(\"b.txt\".to_utf8(), n) \
               + count(\"a\".to_utf8(), n) + count(\"bb\".to_utf8(), n)))\n\
             )\n"
        ),
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let rendered = barb.program().render();
    assert!(!rendered.contains("List.any"), "{rendered}");
    assert!(!rendered.contains("\nseek("), "{rendered}");
    // Knowing its string decides nothing in `count`, so there is one.
    let counts = rendered
        .lines()
        .filter(|line| line.starts_with("count"))
        .count();
    assert_eq!(counts, 1, "{rendered}");
}

#[test]
fn inlines_higher_order_definition() {
    let package = Package::verbatim(
        "higher-order",
        "twice : (Nat -> Nat, Nat) -> Nat\ntwice(f, n) -> f(f(n))\n\nmain!(host) -> host.exit!(0)\n",
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    assert!(!barb.render().contains("twice"));
}

#[test]
fn accepts_exhaustive_clauses() {
    let covered = Package::verbatim(
        "covered",
        "import std {NegSucc, Pos, Succ}\n\nsign : Int -> Nat\nsign(0) -> 0\nsign(Pos(Succ(_))) -> 1\nsign(NegSucc(_)) -> 2\n",
    );
    faun_frontend::check_package(&covered.entry(), &faun_driver::platform(&X86_64_LINUX)).unwrap();
}

#[test]
fn checks_uncalled_generic() {
    let total = Package::verbatim(
        "length",
        "length : List(a) -> Nat\nlength([]) -> 0\nlength([_, *rest]) -> 1 + length(rest)\n\nmain!(host) -> host.exit!(0)\n",
    );
    let barb = faun_frontend::lower_to_barb(&total.entry(), &faun_driver::platform(&X86_64_LINUX))
        .unwrap();
    assert!(barb.render().contains("length(v0: List<[]>) -> Nat ="));
}

fn create_with_dependency(name: &str, entry: &str) -> Package {
    let package = Package::verbatim(name, entry);
    package.write(
        "vendor/shapes/shapes.fn",
        "package {}\n\nimport area {square}\n\nexport {double_square}\n\ndouble_square : Nat -> Nat\ndouble_square(n) -> square(n) * 2\n\nexpect double_square(3) == 18\n",
    );
    package.write(
        "vendor/shapes/area.fn",
        "export {square}\n\nsquare : Nat -> Nat\nsquare(n) -> n * n\n",
    );
    package
}

/// A dependency's expectations are its package's, not the one depending on
/// it.
#[test]
fn imports_dependency_root() {
    let package = create_with_dependency(
        "dependency",
        "package {\n  uses: {\n    shapes: \"vendor/shapes/shapes\",\n  },\n}\n\nimport shapes {double_square}\n\neight : Nat\neight = double_square(2)\n\nexpect eight == 8\n",
    );
    faun_frontend::check_package(&package.entry(), &faun_driver::platform(&X86_64_LINUX)).unwrap();
    let tests =
        faun_frontend::lower_tests_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    assert_eq!(tests.expectations.len(), 1);
}

#[test]
fn test_dependency_reachable() {
    let package = create_with_dependency(
        "test-dependency",
        "package {\n  faun: \"0.1\",\n  test_uses: {shapes: \"vendor/shapes/shapes\"},\n}\n\n\
         import shapes {double_square}\n\nexport {area}\n\n\
         area : Nat -> Nat\narea(n) -> n * n\n\n\
         doubled : Nat -> Nat\ndoubled(n) -> double_square(n)\n\n\
         expect doubled(3) == area(3) * 2\n",
    );
    faun_frontend::check_package(&package.entry(), &faun_driver::platform(&X86_64_LINUX)).unwrap();
    let tests =
        faun_frontend::lower_tests_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    assert_eq!(tests.expectations.len(), 1);
}

/// `a & b` and `a | b` on `Bool` match on the left, with the right side in
/// the arm where the left has not decided, even where the right has lines of
/// its own; `a.or(b)` and `Bool.and(a, b)` evaluate both sides first.
#[test]
fn bool_operators_short_circuit() {
    let package = Package::verbatim(
        "connectives",
        "spin : Nat -> Bool\nspin(n) -> spin(n)\n\n\
         method : Bool -> Bool\nmethod(a) -> a.or(spin(0))\n\n\
         named : Bool -> Bool\nnamed(a) -> Bool.and(a, spin(0))\n\n\
         operator : Bool -> Bool\noperator(a) -> a | spin(0)\n\n\
         branching : (Bool, Nat) -> Bool\n\
         branching(a, n) -> a & (if n == 0 then spin(n) else spin(n + 1))\n\n\
         main!(host) -> host.exit!(0)\n",
    );
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let rendered = barb.render();
    let body = |name: &str| {
        let header = format!("\n{name}(");
        let start = rendered
            .find(&header)
            .unwrap_or_else(|| panic!("{rendered}"));
        let rest = &rendered[start + 1..];
        let end = rest.find("\n\n").unwrap_or(rest.len());
        rest[..end].lines().skip(1).collect::<Vec<_>>().join("\n")
    };
    assert_eq!(body("method"), "  v2 = spin(0)\n  Bool.or(v0, v2)");
    assert_eq!(body("named"), "  v2 = spin(0)\n  Bool.and(v0, v2)");
    let operator = body("operator");
    assert!(operator.starts_with("  match v0\n"), "{operator}");
    assert!(!operator.contains("Bool.or"), "{operator}");
    let branching = body("branching");
    assert!(branching.starts_with("  match v0\n"), "{branching}");
    assert!(!branching.contains("Bool.and"), "{branching}");
}
