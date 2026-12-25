//! Tests of `expect`, which states a fact about a package's own definitions.
//! `faun test` evaluates each `expect`. Checking a package also type checks
//! them.

use std::fmt::Write as _;
use std::fs;

use crate::support;
use crate::support::{Checked, Exited, Package};
use faun_x86_64::X86_64_LINUX;

#[test]
fn runs_every_expectation() {
    let package = Package::new(
        "expectations",
        "import halves {half}

         double : Nat -> Nat
         double(n) -> n * 2

         expect double(2) == 4
         expect double(half(6)) == 7
         expect (
           doubled = [1, 2, 3].map(double)
           doubled.size() == 3 &
             doubled.last().ok_or(0) == 6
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
    // Compiled as an application, the package runs its own `main!`.
    assert_eq!(package.run(), 9);
}

/// The generated test program joins one record per expectation into a string.
/// If the expressions were nested one level per expectation, compiling
/// thousands of them would overflow a test thread's stack.
#[test]
fn runs_thousands_of_expectations() {
    let expectation_count = 3000;
    let failing = 2345;
    let mut source = String::from("main!(host) -> host.exit!(0)\n");
    for at in 1..=expectation_count {
        let right = if at == failing { at + 1 } else { at };
        write!(source, "\nexpect {at} == {right} + 0").unwrap();
    }
    let package = Package::new("thousands", &source);

    let Checked { failed, count } = support::test_file_reporting_failures(&package.entry());
    assert_eq!(count, expectation_count);
    // The package's source starts with the host's import and a blank line, then
    // `main!` and a blank line.
    assert_eq!(failed, [format!("main.fn:{}", failing + 4)]);
}

/// An example inside a type's block uses the type's own constructors, even when
/// another type has a constructor with the same name.
#[test]
fn example_in_a_block_reads_its_own_words() {
    let package = Package::new(
        "block-example",
        "Dim : [Low]
         Light : [Low, High].(
           brightness : Light -> Nat
           brightness(Low) -> 1
           brightness(High) -> 10
           expect Low.brightness() == 1 & High.brightness() == 10
         )",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
}

#[test]
fn expect_below_definition_is_example() {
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

           expect Box(5).get() == 5
         )
         expect Box(1).get() == 1",
    );
    let platform = faun_driver::platform(&X86_64_LINUX);
    let tests = faun_frontend::lower_tests_to_barb(&package.entry(), &platform).unwrap();
    let examples: Vec<_> = (tests.expectations.iter())
        .map(|expectation| expectation.example_of.as_deref())
        .collect();
    let double = Some("double");
    assert_eq!(
        examples,
        [double, double, None, Some("Box.get"), None, Some("Box")]
    );
    let mut faun = std::process::Command::new(env!("CARGO_BIN_EXE_faun"));
    let output = faun.arg("test").arg(package.entry()).output().unwrap();
    let reported = String::from_utf8(output.stderr).unwrap();
    assert!(
        reported.contains("\n\nThis is an example of `Box.get`.\n"),
        "{reported}"
    );
    assert_eq!(reported.matches("an example of").count(), 1, "{reported}");
}

/// A builder can call a function of any name.
#[test]
fn builder_calls_the_function_it_names() {
    let package = Package::new(
        "record-builder",
        "both : (Result(a, e), Result(b, e), (a, b) -> c) -> Result(c, e)
         both(Ok(x), Ok(y), f) -> Ok(f(x, y))
         both(Error(error), _, _) -> Error(error)
         both(_, Error(error), _) -> Error(error)

         dims : (Str, Str, Str) -> Result({width: Nat, height: Nat, depth: Nat}, [Malformed])
         dims(w, h, d) -> both.{width: Nat.from_str(w), height: Nat.from_str(h), depth: Nat.from_str(d)}

         expect dims(\"3\", \"4\", \"5\") == Ok({width: 3, height: 4, depth: 5})
         expect dims(\"3\", \"x\", \"5\") == Error(Malformed)",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// A builder combines its fields in the order they are written. Joining logs
/// shows the order.
#[test]
fn builder_combines_fields_in_written_order() {
    let package = Package::new(
        "builder-order",
        "Logged(a) : [Logged(a, List(Str))].(
           map2 : (Logged(a), Logged(b), (a, b) -> c) -> Logged(c)
           map2(Logged(x, xs), Logged(y, ys), f) -> Logged(f(x, y), xs.concat(ys))
         )

         step : (Str, Nat) -> Logged(Nat)
         step(name, n) -> Logged(n, [name])

         entries : Logged(a) -> List(Str)
         entries(Logged(_, logged)) -> logged

         value : Logged(a) -> a
         value(Logged(built, _)) -> built

         run = Logged.map2.{open: step(\"open\", 1), write: step(\"write\", 2), close: step(\"close\", 3)}
         first = Result.map2.{zeta: Error(Z), alpha: Error(A)}

         expect entries(run) == [\"open\", \"write\", \"close\"]
         expect value(run) == {open: 1, write: 2, close: 3}
         expect first == Error(Z)",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// Any function that accepts the builder's calls works.
///
/// This tries one whose signature uses an alias, one without a signature, and
/// one for `Either(e, a)`, where the fields differ in the second type
/// parameter.
#[test]
fn builder_calls_any_function_its_calls_fit() {
    let package = Package::new(
        "builder-calls",
        "Checked(a) = Result(a, [Bad])

         both : (Checked(a), Checked(b), (a, b) -> c) -> Checked(c)
         both(x, y, f) -> Result.map2(x, y, f)

         unsigned(x, y, f) -> Result.map2(x, y, f)

         Either(e, a) : [Left(e), Right(a)].(
           both : (Either(e, a), Either(e, b), (a, b) -> c) -> Either(e, c)
           both(Right(x), Right(y), f) -> Right(f(x, y))
           both(Left(error), _, _) -> Left(error)
           both(_, Left(error), _) -> Left(error)
           equals : (Either(e, a), Either(e, a)) -> Bool where Equatable(e) & Equatable(a)
         )

         either : Either(Str, {a: Nat, b: Bool})
         either = Either.both.{a: Right(1), b: Right(True)}

         expect both.{a: Ok(1), b: Ok(2), c: Ok(3)} == Ok({a: 1, b: 2, c: 3})
         expect unsigned.{a: Ok(1), b: Error(Bad)} == Error(Bad)
         expect either == Right({a: 1, b: True})",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// A builder passes a field named `_` to its function in order, and leaves it
/// out of the resulting record.
#[test]
fn builder_leaves_out_fields_named_wild() {
    let package = Package::new(
        "builder-wild",
        "Logged(a) : [Logged(a, List(Str))].(
           map2 : (Logged(a), Logged(b), (a, b) -> c) -> Logged(c)
           map2(Logged(x, xs), Logged(y, ys), f) -> Logged(f(x, y), xs.concat(ys))
         )

         step : (Str, a) -> Logged(a)
         step(name, n) -> Logged(n, [name])

         entries : Logged(a) -> List(Str)
         entries(Logged(_, logged)) -> logged

         value : Logged(a) -> a
         value(Logged(built, _)) -> built

         framed = Logged.map2.{_: step(\"begin\", {}), a: step(\"a\", 1), _: step(\"middle\", True), b: step(\"b\", 2)}
         unframed = Logged.map2.{a: step(\"a\", 1), _: step(\"x\", 0), _: step(\"y\", 0)}

         expect entries(framed) == [\"begin\", \"a\", \"middle\", \"b\"]
         expect value(framed) == {a: 1, b: 2}
         expect entries(unframed) == [\"a\", \"x\", \"y\"]
         expect value(unframed) == {a: 1}",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(4));
}

/// A builder generates expressions that aren't in the source. That must work
/// even when the source is compact and has no spare bytes for their positions.
#[test]
fn record_builders_ignore_whitespace() {
    for (name, padding) in [("compact", String::new()), ("padded", " ".repeat(300))] {
        let package = Package::new(
            &format!("record-builder-{name}"),
            &format!(
                "both : (Result(a, e), Result(b, e), (a, b) -> c) -> Result(c, e)
                 both(Ok(x), Ok(y), f) -> Ok(f(x, y))
                 both(Error(error), _, _) -> Error(error)
                 both(_, Error(error), _) -> Error(error)

                 built : Result({{a: Nat, b: Bool, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat, h: Nat, i: Nat, j: Nat}}, [Malformed])
                 built = both.{{a: Ok(1), b: Ok(True), c: Ok(3), d: Ok(4), e: Ok(5), f: Ok(6), g: Ok(7), h: Ok(8), i: Ok(9), j: Ok(10){padding}}}
                 expect built == Ok({{a: 1, b: True, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9, j: 10}})"
            ),
        );
        assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
    }
}

#[test]
fn unsigned_method_dot_call() {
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

#[test]
fn operator_reaches_unsigned_method() {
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

/// Outside a type's block, reading `v.x` without a signature infers a record
/// that has at least the field `x`. A signature can write that type as
/// `{x: Nat, *}`.
#[test]
fn unsigned_field_read_takes_a_record() {
    let package = Package::new(
        "unsigned-field",
        "Point : {x: Nat, y: Nat}.(
           of(x, y) -> Point({x, y})
         )

         x_of(v) -> v.x
         sum(p) -> p.x + p.y
         next_x(v) -> x_of(v) + 1
         deep(r) -> r.at.x
         xs(ps) -> ps.map(|p| p.x)
         point_x : Point -> Nat
         point_x(p) -> p.x

         written : {x: Nat, *} -> Nat
         written(v) -> x_of(v)

         expect x_of({x: 3, name: \"r\"}) == 3
         expect sum({x: 10, y: 20, z: True}) == 30
         expect next_x({x: 5}) == 6
         expect deep({at: {x: 6}}) == 6
         expect xs([{x: 1, y: 0}, {x: 2, y: 5}]) == [1, 2]
         expect point_x(Point.of(7, 0)) == 7 & written({x: 8, y: 1}) == 8",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(6));
}

/// Inside a type's block, reading a field of a value whose type isn't known yet
/// assumes the block's own type. Helpers in the block then need no signature.
#[test]
fn block_field_read_takes_its_own_type() {
    let package = Package::new(
        "block-field",
        "Point : {x: Nat, y: Nat}.(
           of(x, y) -> Point({x, y})
           sum(p) -> p.x + p.y
           apart(a, b) -> a.x - b.x
           labelled(p) -> {x: p.x, name: \"p\"}.x
         )

         Box(a) : {item: a}.(
           of(item) -> Box({item})
           item(b) -> b.item
         )

         expect Point.of(1, 2).sum() == 3 & Point.of(9, 1).apart(Point.of(2, 5)) == 7
         expect Point.of(4, 0).labelled() == 4
         expect Box.of(4).item() == 4 & Box.of(\"s\").item() == \"s\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// `both.a` reads the field and `both.a()` calls the method.
#[test]
fn field_and_method_share_a_name() {
    let package = Package::new(
        "shared-name",
        "Both : {a: Nat}.(
           of(a) -> Both({a})
           a(both) -> both.a * 100
         )

         read : Both -> Nat
         read(v) -> v.a
         called(v) -> v.a()

         expect Both.of(2).a == 2 & Both.of(2).a() == 200
         expect read(Both.of(2)) == 2 & called(Both.of(2)) == 200
         expect Both.a(Both.of(2)) == 200
         expect [Both.of(2)].map(.a) == [2] & [Both.of(2)].map(.a()) == [200]",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(4));
}

/// In `count(counter) -> counter.count`, the body reads the field and doesn't
/// call the getter again. Another module calls the getter with parentheses.
#[test]
fn getter_named_like_its_field_reads_it() {
    let package = Package::new(
        "getter-modules",
        "import counter {Counter, count_of}

         expect Counter.of(3).count() == 3 & count_of(Counter.of(3)) == 3
         expect [Counter.of(4)].map(.count()) == [4]",
    );
    fs::write(
        package.entry().with_file_name("counter.fn"),
        "export {Counter, count_of}\n\n\
         Counter : {count: Nat}.(\n  \
           of(count) -> Counter({count})\n  \
           count(counter) -> counter.count\n\
         )\n\n\
         count_of : Counter -> Nat\n\
         count_of(v) -> v.count\n\n\
         expect Counter.of(5).count == 5 & Counter.of(5).count() == 5\n",
    )
    .unwrap();
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// The expected strings follow Ori. A record's fields are in order of their
/// names, and each value is printed by its own `inspect`, so a string has
/// quotes.
#[test]
fn records_and_tuples_print() {
    let package = Package::new(
        "structural-to-str",
        "expect {y: 2, x: 1}.inspect() == \"{x: 1, y: 2}\"
         expect (1, \"a\").inspect() == \"(1, \\\"a\\\")\" & {}.inspect() == \"{}\"
         expect {name: \"n\", inner: {z: [1, 2], a: (True, -3)}}.inspect() == \"{inner: {a: (True, -3), z: [1, 2]}, name: \\\"n\\\"}\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

#[test]
fn infallible_result_compares() {
    let package = Package::new(
        "empty-row",
        "never : Result(Nat, [])
         never = Ok(1)

         expect never.inspect() == \"Ok(1)\"
         expect never == Ok(1)",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

#[test]
fn unknown_read_defaults_to_empty_row() {
    let package = Package::new(
        "undecided-row",
        "stub(_) -> Ok(\"\")

         expect [] == [].reverse()
         expect (
           done = Ok(\"done\")
           \"finished: ${done}\" == \"finished: Ok(\\\"done\\\")\"
         )
         expect stub(1).inspect() == \"Ok(\\\"\\\")\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(3));
}

/// Nothing decides the element type of `[]` when a program only prints or
/// compares the list. The compiler then uses the empty type `[]`.
#[test]
fn undecided_type_shown_or_compared_is_empty_row() {
    let package = Package::new(
        "undecided-shown",
        "expect [].inspect() == \"[]\"
         expect \"${[]}\" == \"[]\"
         expect [].reverse() == []
         expect [[]].inspect() == \"[[]]\"",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(4));
}

/// Ori imports `Read` from the host this way.
///
/// A test in `refused/` covers a constructor that is exported without `.*`.
#[test]
fn imports_constructor_alone() {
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
fn no_expectations_runs_nothing() {
    let package = Package::new("no-expectations", "main!(host) -> host.exit!(0)");
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(0));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn reports_failing_expectation() {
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
    // The package's source starts with the host's import and a blank line.
    let entry = package.entry().display().to_string();
    let rule = "─".repeat(65_usize.saturating_sub(entry.len()).max(2));
    let expected = format!(
        "── ✗ fail {rule} {entry}:5:1\n\
         \n\
         expect 1 + 1 == 3\n\
         {S:9}|   |\n\
         {S:9}2   False\n\
         \n\
         error: 1 of 2 expectations fails\n",
        S = "",
    );
    assert_eq!(reported, expected);
}

/// Runs `faun test main.fn --only` with each argument and returns what it
/// prints. The package has one other module, and a file that nothing imports.
fn tested_only<const N: usize>(arguments: [&str; N]) -> [String; N] {
    let package = Package::verbatim(
        "only",
        "import halves {half}\n\nexpect half(4) == 1\nexpect half(6) == 3\n",
    );
    package.write(
        "halves.fn",
        "export {half}\n\nhalf : Nat -> Nat\nhalf(n) -> n / 2\n\n\
         expect half(7) == 3\nexpect (\n  n = half(1)\n  n == 1\n)\n",
    );
    package.write("other.fn", "expect True\n");
    arguments.map(|only| {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .current_dir(package.root())
            .args(["test", "main.fn", "--only", only])
            .output()
            .unwrap();
        String::from_utf8([output.stdout, output.stderr].concat()).unwrap()
    })
}

#[test]
fn only_selects_a_module_or_a_line() {
    let [main, halves, first, second] =
        tested_only(["main.fn", "halves.fn", "./halves.fn:6", "main.fn:4:1"]);
    for module in [main, halves] {
        assert!(
            module.ends_with("error: 1 of 2 expectations fails\n"),
            "{module}"
        );
    }
    assert_eq!(first, "1 expectation passes\n");
    assert_eq!(second, "1 expectation passes\n");
    // Any line of an expectation selects the whole expectation.
    for printed in tested_only(["halves.fn:7:1", "halves.fn:9", "halves.fn:10"]) {
        assert!(printed.contains(" halves.fn:7:1\n"), "{printed}");
        assert!(
            printed.ends_with("error: 1 of 1 expectation fails\n"),
            "{printed}"
        );
    }
}

#[test]
fn only_reports_what_selects_nothing() {
    assert_eq!(
        tested_only(["main.fn:1", "other.fn", "halves"]),
        [
            "error: no `expect` is at line 1 of `main.fn`\n  \
             = help: the nearest is at line 3\n",
            "error: `other.fn` is not a module of this package\n  \
             = help: a package is its root module and what that imports\n",
            "error: `halves` is not a module of this package\n  \
             = help: name the module's file: `halves.fn`\n"
        ]
    );
}

/// Returns the drawing below the header of each failed expectation.
fn drawings(name: &str, source: &str) -> Vec<String> {
    let package = Package::new(name, source);
    let Checked { failed, count } =
        support::test_file_within(&package.entry(), 100_000_000).unwrap();
    assert_eq!(failed.len(), count, "each expectation is false");
    failed
        .into_iter()
        .map(|drawn| {
            let (header, drawing) = drawn.split_once("\n\n").expect("a header");
            assert!(header.starts_with("── ✗ fail ─"), "{header}");
            assert!(header.contains(" main.fn:"), "{header}");
            drawing.to_owned()
        })
        .collect()
}

const FINDING: &str = "\
nums = [3, 1, 2]
count = 2

find : (List(Nat), Nat) -> Result(Nat, [Missing])
find(xs, wanted) -> xs.find(|x| x == wanted)

";

#[test]
#[expect(clippy::too_many_lines, reason = "the drawings are most of it")]
fn failure_shows_each_value_beneath_its_code() {
    let drawn = drawings(
        "drawn-values",
        &format!(
            "{FINDING}\
expect nums.map(|x| x + count).size() == nums.size() * 2
expect Ok(count) == Ok(3)
expect -5 + Int.of_nat(count) >= 0
expect \"${{count}} of ${{nums}}\" == \"2 of 3\"
expect {{a: count, b: 1}} == {{b: 1, a: 3}}
"
        ),
    );
    let expected = [
        "\
expect nums.map(|x| x + count).size() == nums.size() * 2
       |    |                  |      |  |    |      |
       |    [5, 3, 4]          3      |  |    3      6
       [3, 1, 2]                      |  [3, 1, 2]
                                      False",
        "\
expect Ok(count) == Ok(3)
       |  |      |
       |  2      False
       Ok(2)",
        "\
expect -5 + Int.of_nat(count) >= 0
          | |          |      |
          | 2          2      False
          -3",
        "\
expect \"${count} of ${nums}\" == \"2 of 3\"
       |  |           |      |
       |  2           |      False
       |              [3, 1, 2]
       \"2 of [3, 1, 2]\"",
        "\
expect {a: count, b: 1} == {b: 1, a: 3}
       |   |            |
       |   2            False
       {a: 2, b: 1}",
    ];
    assert_eq!(drawn, expected);
}

#[test]
#[expect(clippy::too_many_lines, reason = "the drawings are most of it")]
fn failure_shows_what_was_not_evaluated() {
    let drawn = drawings(
        "drawn-branches",
        &format!(
            "{FINDING}\
expect find(nums, 7).is_ok() & nums.size() > 5
expect !(count == 2 | nums.is_empty())
expect find(nums, 9) is Ok(n) & n > 3
expect find(nums, 3) is (
  Ok(n) then n + count == 100
  Error(_) then count == 2
)
expect (if count > 1 then count else 1) == 3
"
        ),
    );
    let expected = [
        "\
expect find(nums, 7).is_ok() & nums.size() > 5
       |    |        |       | ~~~~~~~~~~~~~~~
       |    |        False   | (not evaluated)
       |    [3, 1, 2]        False
       Error(Missing)",
        "\
expect !(count == 2 | nums.is_empty())
       | |     |    | ~~~~~~~~~~~~~~~
       | 2     True | (not evaluated)
       False        True",
        "\
expect find(nums, 9) is Ok(n) & n > 3
       |    |        |        | ~~~~~
       |    |        False    | (not evaluated)
       |    [3, 1, 2]         False
       Error(Missing)",
        "\
expect find(nums, 3) is (
       |    |
       |    [3, 1, 2]
       Ok(3)

  Ok(n) then n + count == 100
             | | |     |
             3 5 2     False

  Error(_) then count == 2
                ~~~~~~~~~~
                (not evaluated)

)",
        "\
expect (if count > 1 then count else 1) == 3
           |     |        |          ~  |
           2     True     2          |  False
                                     (not evaluated)",
    ];
    assert_eq!(drawn, expected);
}

#[test]
#[expect(clippy::too_many_lines, reason = "the drawings are most of it")]
fn failure_shows_a_block_line_by_line() {
    let drawn = drawings(
        "drawn-blocks",
        &format!(
            "{FINDING}\
expect (
  find(nums, 3) is Ok(n) else return False
  size = nums.size() # three
  if n > 2 return size == n + 1
  n == 3
)

Box : [Box(Nat)].(
  get : Box -> Nat
  get(Box(n)) -> n
  expect (
    n = Box(3).get()
    n == 4
  )
)
"
        ),
    );
    let expected = [
        "\
expect (
  find(nums, 3) is Ok(n) else return False
  |    |        |
  |    |        True
  |    [3, 1, 2]
  Ok(3)

  size = nums.size() # three
         |
         [3, 1, 2]

  if n > 2 return size == n + 1
     | |          |    |  | |
     3 True       3    |  3 4
                       False

  n == 3
  ~~~~~~
  (not evaluated)

)",
        "\
expect (
  n = Box(3).get()
  n == 4
  | |
  3 False

)

This is an example of `Box.get`.",
    ];
    assert_eq!(drawn, expected);
}

/// A type without `inspect` can't be printed, so the drawing names the type in
/// place of the value.
#[test]
fn failure_names_a_type_without_inspect() {
    let drawn = drawings(
        "drawn-without-inspect",
        "Level : Nat.(
           equals : (Level, Level) -> Bool
           next : Level -> Level
           next(Level(n)) -> Level(n + 1)
         )
         level = Level(1)

expect level.next() == Level(1)
expect [level] == []",
    );
    let expected = [
        "\
expect level.next() == Level(1)
             |      |
             |      False
             (`Level` has no `inspect`)",
        "\
expect [level] == []
       |       |
       |       False
       (`Level` has no `inspect`)",
    ];
    assert_eq!(drawn, expected);
}

/// Returns the text below each failure's drawing, which shows where the two
/// sides differ. The drawing itself cuts long values short.
fn differences(name: &str, source: &str) -> Vec<String> {
    let drawn = drawings(name, source);
    let below = drawn.iter().map(|drawn| drawn.split_once("\n\n"));
    below
        .map(|parts| parts.expect("a difference").1.to_owned())
        .collect()
}

#[test]
fn long_sides_list_the_parts_that_differ() {
    let found = differences(
        "drawn-parts",
        "user : (Str, Nat) -> {name: Str, age: Nat, bio: Str}
         user(name, age) -> {name: name, age: age, bio: \"${name} has written a rather long biography for all of us to read one day, which has ${age} words.\"}
         squares = List.range(40).map(|n| n * n)

expect [user(\"Ann\", 30), user(\"Bo\", 41), user(\"Cy\", 52)] == [user(\"Bo\", 41), user(\"Cy\", 53)]
expect Map.of_list([(\"apples\", 3), (\"pears\", 4), (\"plums\", 9)]) == Map.of_list([(\"pears\", 5), (\"apples\", 3)])
expect squares == squares.map(|n| if n % 3 == 0 then n + 1 else n)",
    );
    let expected = [
        "\
left → right
[0]:     {age: 30, bio: \"Ann has written a rather long biogr… (only on the left)
[2].age: 52 → 53
[2].bio:
  left:  …one day, which has 52 words.\"
  right: …one day, which has 53 words.\"
                              ^",
        "\
left → right
[\"pears\"]: 4 → 5
[\"plums\"]: 9 (only on the left)",
        "\
left → right
[0]:  0 → 1
[3]:  9 → 10
[6]:  36 → 37
[9]:  81 → 82
[12]: 144 → 145
[15]: 225 → 226
[18]: 324 → 325
[21]: 441 → 442
[24]: 576 → 577
[27]: 729 → 730
and 4 more",
    ];
    assert_eq!(found, expected);
}

/// The first pair are strings, which have no parts to compare. The second pair,
/// an `Ok` of a list and an `Error` of a string, share no parts.
#[test]
fn long_sides_without_shared_parts_are_shown_whole() {
    let found = differences(
        "drawn-whole",
        "text = \"a long line of text that goes on and on, to the very end\"

expect text == \"a long line of text that goes on and off, to the very end\"
expect Ok(List.range(30)) == Error(text)",
    );
    let expected = [
        "\
left:  \"a long line of text that goes on and on, to the very end\"
right: \"a long line of text that goes on and off, to the very end\"
                                              ^",
        "\
left:  Ok([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19…
right: Error(\"a long line of text that goes on and on, to the very end\")
       ^",
    ];
    assert_eq!(found, expected);
}

#[test]
fn unequal_sides_may_print_the_same() {
    let found = differences(
        "drawn-same",
        "Odd : [Odd(Nat)].(
           equals : (Odd, Odd) -> Bool
           equals(_, _) -> False
           inspect : Odd -> Str
         )

expect [Odd(1)] == [Odd(1)].reverse()",
    );
    assert_eq!(found, ["Both sides print the same."]);
}

/// Any expectation in the standard library may fail one day, and explaining a
/// failure rewrites the expression. The library's expectations contain every
/// kind of expression.
#[test]
fn explains_every_standard_expectation() {
    let platform = faun_driver::platform(&X86_64_LINUX);
    let tests =
        faun_frontend::lower_tests_to_barb(faun_frontend::standard_path(), &platform).unwrap();
    let indexes = (0..tests.expectations.len()).collect();
    for failure in support::explain(tests, indexes) {
        let drawn = failure.to_string();
        assert!(drawn.contains('|'), "{drawn}");
    }
}

#[test]
fn names_expectation_out_of_steps() {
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
        .expect("the fuel report must include the count of earlier expectations");
    let (total, most) = spent
        .split_once(", the most main.fn:8 with ")
        .expect("the most");
    let (total, most): (u64, u64) = (total.parse().unwrap(), most.parse().unwrap());
    assert!(most < total && total < 1_000_000, "{error}");
}

#[test]
fn standard_library_passes() {
    let Checked { failed, count } = support::test_file(faun_frontend::standard_path());
    assert!(count > 0);
    assert_eq!(failed, Vec::<String>::new());
}

#[cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]
#[test]
fn checks_standard_library_source() {
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .env("FAUN_LIBRARY", &source)
        .arg("test")
        .arg(source.join("faun.fn"))
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stdout);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{said}{errors}");
    assert!(
        said.lines().any(|line| {
            line.strip_suffix(" expectations pass")
                .and_then(|count| count.parse::<usize>().ok())
                .is_some_and(|count| count > 0)
        }),
        "{said}"
    );
}

/// A dependency's public modules are the ones its root exports, and the ones
/// that those export in turn. `shapes.area.units` is reached through two
/// exports.
#[test]
fn a_dependency_s_exported_modules_are_imported_by_path() {
    let package = Package::new(
        "exported-modules",
        "package {uses: {shapes: \"vendor/shapes/shapes\"}}

         import shapes.area {square}
         import shapes.area.units {metres}

         expect square(3) == 9
         expect metres(2) == 2000",
    );
    let vendor = package.entry().with_file_name("vendor/shapes");
    fs::create_dir_all(&vendor).unwrap();
    fs::write(
        vendor.join("shapes.fn"),
        "package {}\n\nimport area\n\nexport {area}\n",
    )
    .unwrap();
    fs::write(
        vendor.join("area.fn"),
        "import units\n\nexport {square, units}\n\nsquare : Nat -> Nat\nsquare(n) -> n * n\n",
    )
    .unwrap();
    fs::write(
        vendor.join("units.fn"),
        "export {metres}\n\nmetres : Nat -> Nat\nmetres(kilometres) -> kilometres * 1000\n",
    )
    .unwrap();
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

/// A standard module outside the prelude is imported by its path under `faun`.
#[test]
fn a_standard_module_is_imported_under_faun() {
    let package = Package::new(
        "library-import",
        "import faun.combinatorics {combinations2, permutations}

         expect combinations2([1, 2, 3]).map(|(a, b)| a * b) == [2, 3, 6]
         expect permutations([1, 2], 2) == [[1, 2], [2, 1]]",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(2));
}

#[test]
fn wide_words_bitwise() {
    let package = Package::new(
        "wide-words",
        "expect U64.wrap(1).shift_left(63).rotate_left(1) == 1
         expect U64.wrap(1).rotate_right(1) == 0x8000000000000000
         expect (U64.wrap(0xff00ff00ff00ff00) & 0x0ff00ff00ff00ff0) == 0x0f000f000f000f00
         expect (U32.wrap(0xf0f0f0f0) ^ 0xffffffff) == 0x0f0f0f0f
         expect U16.wrap(0x8001).rotate_left(4) == 0x0018",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(5));
}

#[test]
fn dependency_keeps_own_expectations() {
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

#[test]
fn floats_parse_compute_and_print() {
    let package = Package::new(
        "floats",
        "third : F32
         third = F32.div(1.0, 3.0)

         expect 0.1.add(0.2).inspect() == \"0.30000000000000004\"
         expect F32.add(0.1, 0.2) == 0.3
         expect third.inspect() == \"0.33333334\"
         expect (-2.5).inspect() == \"-2.5\" & 2.5E2 == 250.0 & 1.0e-12.inspect() == \"1.0e-12\"
         expect F64.from_str(\"0.1\") == Ok(0.1) & F32.from_str(\"1e\") == Error(Malformed)
         expect F32.sqrt(2.0).to_bits() == 0x3fb504f3 & F32.nan.equals(F32.nan)
         expect 1e-4 == 0.0001 & 2E10 == 20000000000.0 & F32.mul(1e+2, 1.0) == 100.0
         expect Ok(1e-4) == F64.from_str(\"1e-4\") & Ok(2e10) == F32.from_str(\"2e10\")",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(8));
}

#[test]
fn fixed_rounds_exact_binary_values() {
    let package = Package::new(
        "fixed-rounding",
        r#"expect F64.of_bits(0x4034ccac00000000).to_fixed(3) == "20.799"
           expect F64.of_bits(0x4034ccac0d6e7dae).to_fixed(3) == "20.800"
           expect F64.of_bits(0x3fbfffffffffffff).to_fixed(2) == "0.12"
           expect 0.125.to_fixed(2) == "0.12"
           expect F64.of_bits(0x3fc0000000000001).to_fixed(2) == "0.13"
           expect 0.375.to_fixed(2) == "0.38"
           expect 2.5.to_fixed(0) == "2"
           expect (-3.5).to_fixed(0) == "-4"
           expect 1.0e20.to_fixed(2) == "100000000000000000000.00"
           expect F64.of_bits(1).to_fixed(324) == "0.".concat("0".repeat(323)).concat("5")
           expect (-0.001).to_fixed(2) == "-0.00"
           expect F64.of_bits(0x4034ccac0d6e7dae).inspect() == "20.799500312304808"
           expect "${F64.of_bits(0x4034ccac0d6e7dae)}" == "20.799500312304808""#,
    );
    assert_eq!(
        support::test_file(&package.entry()),
        Checked::all_passed(13)
    );
}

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

/// The numbers come from standard input so that the compiler can't evaluate the
/// operations.
#[test]
fn runtime_bitwise_and_powers() {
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
           U32.wrap(a).rotate_left(b).to_nat(), U32.wrap(a).shift_right(b % 40).to_nat(),
           U8.wrap(a).and(U8.wrap(b)).to_nat(),
         ].map(|n| n.inspect()).join(\" \")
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

/// The float comes from standard input so that the compiler can't evaluate it.
#[test]
fn reads_float_from_stdin() {
    let package = Package::new(
        "float-input",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> (
           text = Str.from_utf8(input.stdin).ok_or(\"\")
           read(F64.from_str(text.trim()))
         )

         read : Result(F64, [Malformed]) -> Str
         read(Ok(x)) -> x.mul(2.0).inspect()
         read(Error(Malformed)) -> \"err\"",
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

/// The expected values were computed by the host's floating-point hardware.
///
/// Running the standard library's own definitions takes several times as long
/// as the rest of the suite. Run this test with
/// `cargo nextest run -p faun --test expectations --run-ignored only`.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
#[ignore = "longer than the rest of the suite; run with --run-ignored only"]
fn floats_follow_ieee() {
    let floats = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/floats");
    for (entry, count) in [("f32.fn", 113), ("f64.fn", 114)] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("test")
            .arg(floats.join(entry))
            .output()
            .unwrap();
        let said = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{entry}: {said}");
        assert_eq!(said, format!("{count} expectations pass\n"), "{entry}");
        // The run above used the processor's float instructions. The standard
        // library's own definitions must give the same results, for targets
        // without those instructions.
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
