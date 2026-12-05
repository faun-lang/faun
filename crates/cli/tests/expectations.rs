//! `expect`: what a package claims of its definitions, which `faun test`
//! asks, and which checking a package checks whether or not it is asked.

mod support;

use std::fmt::Write as _;
use std::fs;

use faun_x86_64_linux::X86_64Linux;
use support::{Checked, Exited, Package};

/// Every expectation in the package is asked, the entry's and those of the
/// modules it imports, numbered in the order the modules were loaded; the
/// test entry takes the place of the application's own `main!`.
#[test]
fn a_test_build_asks_every_expectation_in_the_package() {
    let package = Package::new(
        "expectations",
        "import halves {half}

         double : Nat -> Nat
         double(n) -> n * 2

         expect double(2) == 4
         expect double(half(6)) == 7
         expect (
           doubled = [1, 2, 3].map(double)
           doubled.len() == 3
             & doubled.last().ok_or(0) == 6
         )

         main!(host) -> host.exit!(9)",
    );
    fs::write(
        package.entry().with_file_name("halves.fn"),
        "export {half}\n\nhalf : Nat -> Nat\nhalf(n) -> n / 2\n\nexpect half(7) == 3\nexpect half(1) == 1\n",
    )
    .unwrap();

    let Checked { failed, count } = support::test_file(&package.entry());
    assert_eq!(count, 5);
    assert_eq!(failed, ["main.fn:9", "halves.fn:7"]);
    // Built as an application, the package is its own `main!`.
    assert_eq!(package.run(), 9);
}

/// A package of thousands of expectations is asked as one of a few. The
/// test entry that prints only those that do not hold joins a record of
/// each into one string, which is not nested a level deeper for every
/// expectation before it, so building it takes no deeper a stack than a
/// test's thread has, and each is still numbered in its place.
#[test]
fn a_package_of_thousands_of_expectations_is_asked() {
    let expectation_count = 3000;
    let failing = 2345;
    let mut source = String::from("main!(host) -> host.exit!(0)\n");
    for at in 1..=expectation_count {
        let right = if at == failing { at + 1 } else { at };
        write!(source, "\nexpect {at} == {right}").unwrap();
    }
    let package = Package::new("thousands", &source);

    let Checked { failed, count } = support::test_file_reporting_failures(&package.entry());
    assert_eq!(count, expectation_count);
    // The entry's source starts with the host's import and a blank line,
    // then `main!` and a blank line.
    assert_eq!(failed, [format!("main.fn:{}", failing + 4)]);
}

/// An `expect` written directly beneath a definition, with no blank line
/// between, is an example of it, as is one directly beneath another of its
/// examples; a comment or the end of a block between keeps them together.
/// A method's examples are written in its type's block, and named after
/// the type. One after a blank line is an expectation of no definition.
/// A failing example says which definition it is an example of.
#[test]
fn an_expect_directly_beneath_a_definition_is_its_example() {
    let package = Package::new(
        "examples",
        "double : Nat -> Nat
         double(n) -> (
           n * 2
         )
         expect double(2) == 4
         # Nought stays nought.
         expect double(0) == 0

         expect double(3) == 7

         Box : [Box(Nat)].(
           get : Box -> Nat
           get(Box(n)) -> n
           expect Box(3).get() == 4
         )
         expect Box(1).get() == 1",
    );
    let platform = faun_driver::platform(&X86_64Linux);
    let tests = faun_frontend::lower_tests_to_barb(&package.entry(), &platform).unwrap();
    let examples: Vec<_> = (tests.expectations.iter())
        .map(|expectation| expectation.example_of.as_deref())
        .collect();
    let double = Some("double");
    assert_eq!(
        examples,
        [double, double, None, Some("Box.get"), Some("Box")]
    );
    let mut faun = std::process::Command::new(env!("CARGO_BIN_EXE_faun"));
    let output = faun.arg("test").arg(package.entry()).output().unwrap();
    let reported = String::from_utf8(output.stderr).unwrap();
    assert!(
        reported.contains("= note: an example of `Box.get`"),
        "{reported}"
    );
    assert_eq!(reported.matches("an example of").count(), 1, "{reported}");
}

/// A record literal handed alone to a function pairing two values of one
/// shape is that function applied a field at a time, each step answering a
/// record, as Ori's record builders are: the signature asks, not the name.
#[test]
fn a_record_literal_builds_through_a_pairing() {
    let package = Package::new(
        "record-builder",
        "both : (Result(a, e), Result(b, e), (a, b) -> c) -> Result(c, e)
         both(Ok(x), Ok(y), f) -> Ok(f(x, y))
         both(Err(e), _, _) -> Err(e)
         both(_, Err(e), _) -> Err(e)

         dims : (Str, Str, Str) -> Result({width: Nat, height: Nat, depth: Nat}, [Malformed])
         dims(w, h, d) -> both({width: Nat.from_str(w), height: Nat.from_str(h), depth: Nat.from_str(d)})

         expect dims(\"3\", \"4\", \"5\") == Ok({width: 3, height: 4, depth: 5})
         expect dims(\"3\", \"x\", \"5\") == Err(Malformed)",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// Generated expressions must not need spare bytes in their source span.
#[test]
fn record_builders_do_not_depend_on_whitespace() {
    for (name, padding) in [("compact", String::new()), ("padded", " ".repeat(300))] {
        let package = Package::new(
            &format!("record-builder-{name}"),
            &format!(
                "both : (Result(a, e), Result(b, e), (a, b) -> c) -> Result(c, e)
                 both(Ok(x), Ok(y), f) -> Ok(f(x, y))
                 both(Err(e), _, _) -> Err(e)
                 both(_, Err(e), _) -> Err(e)

                 built : Result({{a: Nat, b: Bool, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat, h: Nat, i: Nat, j: Nat}}, [Malformed])
                 built = both({{a: Ok(1), b: Ok(True), c: Ok(3), d: Ok(4), e: Ok(5), f: Ok(6), g: Ok(7), h: Ok(8), i: Ok(9), j: Ok(10){padding}}})
                 expect built == Ok({{a: 1, b: True, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9, j: 10}})"
            ),
        );
        assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
    }
}

/// A method a type's block writes without a signature is called with a dot
/// like any other, in its module and from another.
#[test]
fn a_method_without_a_signature_is_called_with_a_dot() {
    let package = Package::new(
        "unsigned-method",
        "import boxes {Box}

         expect Box.of(4).twice() == 8",
    );
    fs::write(
        package.entry().with_file_name("boxes.fn"),
        "export {Box}\n\nBox : Nat.(\n  of : Nat -> Box\n  of(n) -> Box(n)\n\n  twice(Box(n)) -> n * 2\n)\n\nexpect Box.of(3).twice() == 6\n",
    )
    .unwrap();
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// An operator spelled as a method written without a signature is settled
/// before whatever uses it, as a dot call to it is, inside a lambda too; a
/// generic definition's bound on it is met by it.
#[test]
fn an_operator_reaches_a_method_without_a_signature() {
    let package = Package::new(
        "unsigned-operator",
        "Pair : {a: Nat, b: Nat}.(
           of(a, b) -> Pair({a, b})
           add(Pair({a, b}), Pair({a: c, b: d})) -> of(a + c, b + d)
           neg(Pair({a, b})) -> of(b, a)
         )

         doubled = [Pair.of(1, 2)].fold(Pair.of(1, 2), |sum, pair| sum + pair)
         total(pairs) -> pairs.fold(Pair.of(0, 0), |sum, pair| sum + pair)
         swapped(pairs) -> pairs.map(|pair| -pair)

         expect doubled.b == 4
         expect total([Pair.of(1, 2), Pair.of(3, 4)]).a == 4
         expect swapped([Pair.of(1, 2)]).map(|pair| pair.a) == [2]",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// A field read in a definition without a signature, off a value it takes
/// generically, is a `where` bound: met by a record having the field,
/// whatever else it holds, and by a declared type whose record has it, at
/// the declared type's own arguments. The bound passes to a caller that
/// takes the value generically in turn, and is met inside a lambda and off
/// what an operator answers.
#[test]
fn a_generic_field_read_is_met_by_any_type_having_the_field() {
    let package = Package::new(
        "generic-field",
        "Point : {x: Nat, y: Nat}.(
           of(x, y) -> Point({x, y})
           sub(Point({x, y}), Point({x: u, y: v})) -> of(x - u, y - v)
         )
         Box(a) : {item: a}.(
           of(item) -> Box({item})
         )

         x_of(v) -> v.x
         sum(p) -> p.x + p.y
         item_of(b) -> b.item
         next_x(v) -> x_of(v) + 1
         deep(r) -> r.at.x
         xs(ps) -> ps.map(|p| p.x)
         apart(a, b) -> (a.at - b.at).x

         expect x_of(Point.of(1, 2)) == 1
         expect x_of({x: 3, name: \"r\"}) == 3
         expect sum(Point.of(1, 2)) == 3 & sum({x: 10, y: 20, z: True}) == 30
         expect item_of(Box.of(4)) == 4 & item_of(Box.of(\"s\")) == \"s\"
         expect next_x(Point.of(5, 0)) == 6
         expect deep({at: Point.of(6, 0)}) == 6
         expect xs([Point.of(1, 0), Point.of(2, 0)]) == [1, 2]
         expect apart({at: Point.of(9, 1)}, {at: Point.of(2, 1)}) == 7",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(8));
}

/// A generic field read written in one module is met by a declared type
/// from another, and by one its caller declares.
#[test]
fn a_generic_field_read_reaches_across_modules() {
    let package = Package::new(
        "generic-field-modules",
        "import shapes {Point, x_of}

         Mark : {x: Nat}.(
           of(x) -> Mark({x})
         )

         expect x_of(Point.of(3, 4)) == 3
         expect x_of(Mark.of(5)) == 5",
    );
    fs::write(
        package.entry().with_file_name("shapes.fn"),
        "export {Point, x_of}\n\nPoint : {x: Nat, y: Nat}.(\n  of(x, y) -> Point({x, y})\n)\n\nx_of(v) -> v.x\n",
    )
    .unwrap();
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// A name read with no call is the field where a declared type has a field
/// and a method of that name, generically as where the type is known, and
/// the method where it has only the method; called, it is the method.
#[test]
fn a_bare_read_is_the_field_before_the_method() {
    let package = Package::new(
        "bare-read",
        "Both : {a: Nat}.(
           of(a) -> Both({a})
           a(Both({a})) -> a * 100
           twice(Both({a})) -> a * 2
         )

         read(v) -> v.a
         called(v) -> v.a()
         doubled(v) -> v.twice

         expect Both.of(2).a == 2 & read(Both.of(2)) == 2
         expect called(Both.of(2)) == 200
         expect doubled(Both.of(4)) == 8",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// A closed record and a tuple say themselves as Ori writes them: a
/// record's fields in the order of their names, whatever order they were
/// written in, and a tuple's members in order, each by its own `to_str`,
/// so a string among them is quoted.
#[test]
fn records_and_tuples_say_themselves() {
    let package = Package::new(
        "structural-to-str",
        "expect {y: 2, x: 1}.to_str() == \"{x: 1, y: 2}\"
         expect (1, \"a\").to_str() == \"(1, \\\"a\\\")\" & {}.to_str() == \"{}\"
         expect {name: \"n\", inner: {z: [1, 2], a: (True, -3)}}.to_str() == \"{inner: {a: (True, -3), z: [1, 2]}, name: \\\"n\\\"}\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

#[test]
fn a_result_that_cannot_fail_is_shown_and_compared() {
    let package = Package::new(
        "empty-row",
        "never : Result(Nat, [])
         never = Ok(1)

         expect never.to_str() == \"Ok(1)\"
         expect never == Ok(1)",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// A type nothing decides, whose values are only shown or compared, is `[]`.
#[test]
fn an_undecided_type_only_read_defaults_to_the_empty_row() {
    let package = Package::new(
        "undecided-row",
        "stub(_) -> Ok(\"\")

         expect [] == []
         expect \"finished: ${Ok(\"done\")}\" == \"finished: Ok(\\\"done\\\")\"
         expect stub(1).to_str() == \"Ok(\\\"\\\")\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// A constructor its module exports with its type's `.*` may be imported
/// by itself, as Ori imports `Read` from the host. One exported only with
/// its type, without `.*`, may not: see `refused/`.
#[test]
fn a_constructor_is_imported_by_itself() {
    let package = Package::new(
        "constructor-import",
        "import shapes {Circle, area}

         expect area(Circle(3)) == 27",
    );
    fs::write(
        package.entry().with_file_name("shapes.fn"),
        "export {Shape.*, Hidden, area}\n\nShape : [Circle(Nat), Square(Nat)]\nHidden : [Secret]\n\narea : Shape -> Nat\narea(Circle(r)) -> 3 * r * r\narea(Square(s)) -> s * s\n",
    )
    .unwrap();
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
}

#[test]
fn a_package_without_expectations_has_nothing_to_ask() {
    let package = Package::new("no-expectations", "main!(host) -> host.exit!(0)");
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(0));
}

/// `faun test` tells an expectation that does not hold as it tells any
/// diagnostic, at the line it was written, with both sides where it is a
/// comparison, and fails with how many did.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn a_failing_expectation_is_told_as_a_diagnostic() {
    let package = Package::new(
        "failing-expectation",
        "expect 1 + 1 == 2

         expect 1 + 1 == 3",
    );
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("test")
        .arg(package.entry())
        .output()
        .unwrap();
    let reported = String::from_utf8(output.stderr).unwrap();
    assert!(!output.status.success(), "{reported}");
    // The package's source starts after the host import and a blank line.
    let expected = format!(
        "error: this expectation does not hold\n \
         --> {}:5:1\n  \
         |\n\
         5 | expect 1 + 1 == 3\n  \
         | ^^^^^^^^^^^^^^^^^\n  \
         |\n  \
         = note: left:  2\n  \
         = note: right: 3\n\
         \n\
         error: 1 of 2 expectations does not hold\n",
        package.entry().display()
    );
    assert_eq!(reported, expected);
}

/// A failed expectation whose last line is a comparison says what each
/// side was, by its `to_str`, as Rust's `assert_eq!` does; a side whose
/// type has no `to_str`, or holds one that has none, is named by that type
/// rather than the build being refused. Any other expectation says only
/// that it does not hold.
#[test]
fn a_failed_comparison_says_both_sides() {
    let package = Package::new(
        "failed-comparison",
        "Level : Nat.(
           of_nat : Nat -> Level
           of_nat(n) -> Level(n)

           equals : (Level, Level) -> Bool
         )

         double : Nat -> Nat
         double(n) -> n * 2

         expect double(2) == 4
         expect double(3) == 7
         expect [\"a\", \"b\"] != [\"a\", \"b\"]
         expect (
           tripled = double(3) + 3
           tripled < 9
         )
         expect U8.of_nat(250) + 10 >= 255
         expect Level.of_nat(1) == Level.of_nat(2)
         expect [Level.of_nat(1)] == []
         expect double(1) == 2 & double(2) == 5",
    );
    let reported = support::test_file_within(&package.entry(), 100_000_000).unwrap();
    assert_eq!(
        reported,
        Checked {
 failed: vec![
                "main.fn:14: this expectation does not hold\n  left:  6\n  right: 7".to_owned(),
                "main.fn:15: this expectation does not hold\n  left:  [\"a\", \"b\"]\n  right: [\"a\", \"b\"]".to_owned(),
                "main.fn:16: this expectation does not hold\n  left:  9\n  right: 9".to_owned(),
                "main.fn:20: this expectation does not hold\n  left:  4\n  right: 255".to_owned(),
                "main.fn:21: this expectation does not hold\n  neither side is shown: `Level` has no `to_str`".to_owned(),
                "main.fn:22: this expectation does not hold\n  neither side is shown: `Level` has no `to_str`".to_owned(),
                "main.fn:23: this expectation does not hold".to_owned(),
            ],
 count: 8,
 }
    );
}

/// Expectations asked on the reference interpreter share a budget of its
/// steps; the one that runs out of them is named, with what those before
/// it took, the most of them named too.
#[test]
fn the_expectation_that_runs_out_of_steps_is_named() {
    let package = Package::new(
        "out-of-steps",
        "count : (Nat, Nat) -> Nat
         count(0, total) -> total
         count(n, total) -> count(n - 1, (total + 1) % 1000000007)

         expect count(10, 0) == 10
         expect count(1000, 0) == 1000
         expect count(100000000, 0) == 100000000
         expect count(1, 0) == 1",
    );
    let error = support::test_file_within(&package.entry(), 1_000_000).unwrap_err();
    let (named, before) = error.split_once("; ").expect("what those before it took");
    assert_eq!(
        named,
        "main.fn:9: this expectation ran out of fuel, the 1000000 steps of the reference \
         interpreter a file's expectations share"
    );
    let spent = before
        .strip_prefix("the 2 before it took ")
        .expect("how many were asked before it");
    let (total, most) = spent
        .split_once(", the most main.fn:8 with ")
        .expect("the most");
    let (total, most): (u64, u64) = (total.parse().unwrap(), most.parse().unwrap());
    assert!(most < total && total < 1_000_000, "{error}");
}

/// The standard library is a package like any other, and holds what it
/// expects of itself.
#[test]
fn the_standard_library_holds_its_expectations() {
    let Checked { failed, count } = support::test_file(faun_frontend::standard_path());
    assert!(count > 0);
    assert_eq!(failed, Vec::<String>::new());
}

/// The native CLI checks the source stdlib, without using its built-in
/// snapshot. Use the binary Cargo already built for this test suite.
#[cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]
#[test]
fn the_cli_checks_the_standard_library_from_source() {
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../frontend/standard");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .env("FAUN_STD", &source)
        .arg("test")
        .arg(source.join("standard.fn"))
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stdout);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{said}{errors}");
    assert!(
        said.lines().any(|line| {
            line.strip_suffix(" expectations hold")
                .and_then(|count| count.parse::<usize>().ok())
                .is_some_and(|count| count > 0)
        }),
        "{said}"
    );
}

/// Wide words work bit by bit. The standard library holds what every
/// target runs, and neither the 6502 nor wasm32 yet holds a 64-bit word
/// worked out at run time, so these are asked here.
#[test]
fn wide_words_work_bit_by_bit() {
    let package = Package::new(
        "wide-words",
        "expect U64.of_nat(1).shift_left(63).rotate_left(1) == 1
         expect U64.of_nat(1).rotate_right(1) == 0x8000000000000000
         expect (U64.of_nat(0xff00ff00ff00ff00) & 0x0ff00ff00ff00ff0) == 0x0f000f000f000f00
         expect (U32.of_nat(0xf0f0f0f0) ^ 0xffffffff) == 0x0f0f0f0f
         expect U16.of_nat(0x8001).rotate_left(4) == 0x0018",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(5));
}

/// A package asks its own expectations, which may call into a package it
/// depends on, and not that package's, which its own test run asks.
#[test]
fn a_dependency_is_called_and_its_expectations_are_its_own() {
    let package = Package::new(
        "with-dependency",
        "package {uses: {shapes: \"vendor/shapes\"}}

         import shapes {double_square}

         expect double_square(3) == 18
         expect double_square(1) == 3",
    );
    let vendor = package.entry().with_file_name("vendor");
    fs::create_dir_all(&vendor).unwrap();
    fs::write(
        vendor.join("shapes.fn"),
        "package {}\n\nexport {double_square}\n\ndouble_square : Nat -> Nat\ndouble_square(n) -> n * n * 2\n\nexpect double_square(0) == 1\n",
    )
    .unwrap();
    let Checked { failed, count } = support::test_file(&package.entry());
    assert_eq!((failed, count), (vec!["main.fn:8".to_owned()], 2));
}

/// Decimal numerals are floats, `F64` where nothing else decides, and the
/// basic operations round as the standard says, on the reference
/// interpreter.
#[test]
fn floats_read_add_divide_and_say_themselves() {
    let package = Package::new(
        "floats",
        "third : F32
         third = F32.div(1.0, 3.0)

         expect 0.1.add(0.2).to_str() == \"0.30000000000000004\"
         expect F32.add(0.1, 0.2) == 0.3
         expect third.to_str() == \"0.33333334\"
         expect (-2.5).to_str() == \"-2.5\" & 2.5E2 == 250.0 & 1.0e-12.to_str() == \"1.0e-12\"
         expect F64.from_str(\"0.1\") == Ok(0.1) & F32.from_str(\"1e\") == Err(Malformed)
         expect F32.sqrt(2.0).to_bits() == 0x3fb504f3 & F32.nan == F32.nan",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(6));
}

/// Two numbers a program is handed, and what `bitwise-input` says of them.
const BITWISE: [(&str, &str); 4] = [
    ("12 10", "8 14 6 12 1 12288 0 8"),
    ("0 0", "0 0 0 1 1 0 0 0"),
    (
        "340282366920938463463374607431768211457 18446744073709551617",
        "1 340282366920938463481821351505477763073 \
         340282366920938463481821351505477763072 \
         115792089237316195423570985008687907853950549399482440966384333222776666062849 \
         4 2 0 1",
    ),
    (
        "4294967295 65",
        "65 4294967295 4294967230 18446744065119617025 1 4294967295 127 65",
    ),
];

/// Bitwise operations and powers of numbers read from what a program is
/// handed, which nothing works out before it runs: each is recognized and
/// answered as one operation, at a word where its operands' ranges say
/// one holds it and on the natural runtime past that.
#[test]
fn bitwise_and_powers_of_numbers_read_at_run_time() {
    let package = Package::new(
        "bitwise-input",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> (
           text = Str.from_utf8(input.stdin).ok_or(\"\")
           answer(text.trim().split(\" \").map(number))
         )

         number : Str -> Nat
         number(word) -> Nat.from_str(word).ok_or(0)

         answer : List(Nat) -> Str
         answer([a, b, *_]) -> [
           a.and(b), a.or(b), a.xor(b), a.pow(b % 3), (b % 3).pow(a % 5),
           U32.of_nat(a).rotate_left(b).to_nat(), U32.of_nat(a).shift_right(b % 40).to_nat(),
           U8.of_nat(a).and(U8.of_nat(b)).to_nat(),
         ].map(|n| n.to_str()).join(\" \")
         answer(_) -> \"\"",
    );
    for (input, said) in BITWISE {
        let said: String = said.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(
            support::run_file(&package.entry(), input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input}"
        );
    }
}

/// A float read from what a program is handed, which nothing works out
/// before it runs: the comparisons parsing a decimal answers with meet
/// wherever they join.
#[test]
fn a_float_is_read_from_standard_input() {
    let package = Package::new(
        "float-input",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> (
           text = Str.from_utf8(input.stdin).ok_or(\"\")
           read(F64.from_str(text.trim()))
         )

         read : Result(F64, [Malformed]) -> Str
         read(Ok(x)) -> x.mul(2.0).to_str()
         read(Err(Malformed)) -> \"err\"",
    );
    for (input, said) in [("1.25", "2.5\n"), ("x", "err\n")] {
        assert_eq!(
            support::run_file(&package.entry(), input.as_bytes()),
            Exited {
                status: 0,
                written: said.to_owned()
            },
            "{input}"
        );
    }
}

/// `F32` and `F64` keep the IEEE 754 contract Ori's floats state, rule by
/// rule, each expectation the host FPU's answer, built and run on this
/// machine as `faun test` does, and asked again of the standard's own
/// definitions on the reference interpreter. The definitions take several
/// times the rest of the suite, so they are asked with
/// `cargo nextest run -p faun --test expectations --run-ignored only`.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
#[ignore = "longer than the rest of the suite; run with --run-ignored only"]
fn floats_keep_the_ieee_contract() {
    let floats =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../frontend/examples/floats");
    for (entry, count) in [("f32.fn", 105), ("f64.fn", 75)] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("test")
            .arg(floats.join(entry))
            .output()
            .unwrap();
        let said = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{entry}: {said}");
        assert_eq!(said, format!("{count} expectations hold\n"), "{entry}");
        // The machine answers with its instructions; the standard's own
        // definitions must answer the same, where no instruction does.
        assert_eq!(
            support::test_file_by_definitions(&floats.join(entry)),
            Checked {
                failed: Vec::new(),
                count
            },
            "{entry} by its definitions"
        );
    }
}
