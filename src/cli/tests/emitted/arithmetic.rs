//! Tests which arithmetic in a compiled program calls the routines for naturals
//! of any size, and which uses machine instructions.
//!
//! Each test compiles a small program, picks a function from the output of
//! `faun emit target`, and checks which operations it contains.

use crate::support;
use crate::support::emitted::{Emitted, Pattern, Stage};
use faun_machine::ir::{Binary, Class, Relation};

/// `cells` divides each position of a list by `width`, which has no known
/// bound.
fn split_by_width(split: &str) -> Emitted {
    split_by_width_passed("width", split)
}

/// Like [`split_by_width`], but each step passes `passed` as the next width.
fn split_by_width_passed(passed: &str, split: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        cells : (List(U8), Nat, Nat, Nat) -> Nat
        cells(image, width, at, sum) ->
          if at >= image.size() then sum
          else cells(image, {passed}, at + 1, {split})

        main!(host) -> (
          width = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(3)
          image = List.range(host.args!().size() + 40).map(|n| U8.wrap(n))
          host.exit!(U8.wrap(cells(image, width, 0, 0) + cells(image, width + 1, 1, 0)))
        )
        "
        ),
    )
}

/// The position is below the list's length, so the quotient and the remainder
/// both fit a word.
#[test]
fn bounded_number_is_divided_by_a_natural_as_a_machine_number() {
    let emitted = split_by_width("(sum + at % width * 3 + at / width) % 251");
    let cells = emitted.function("cells");
    assert_eq!(cells.count(Pattern::CallPrefix("nat.div")), 0, "{cells:?}");
    assert_eq!(cells.count(Pattern::CallPrefix("nat.mod")), 0, "{cells:?}");
    assert_eq!(cells.count(Pattern::Binary(Binary::Div)), 1, "{cells:?}");
}

/// The dividend, `width * width * width`, has no known bound.
#[test]
fn natural_is_divided_by_a_natural_as_naturals() {
    let emitted = split_by_width("(sum + width * width * width / (width + at)) % 251");
    let cells = emitted.function("cells");
    assert_eq!(cells.count(Pattern::CallPrefix("nat.div")), 1, "{cells:?}");
}

/// Every step passes `width` on unchanged. One conversion to a machine word
/// before the loop is enough for all the divisions.
#[test]
fn natural_a_loop_never_changes_is_converted_before_it() {
    let emitted = split_by_width("(sum + at % width * 3 + at / width) % 251");
    let cells = emitted.function("cells");
    assert_eq!(
        cells.count_in_loops(Pattern::CallPrefix("nat.to_word")),
        0,
        "{cells:?}"
    );
    assert_eq!(
        cells.count(Pattern::CallPrefix("nat.to_word")),
        1,
        "{cells:?}"
    );
}

/// The width changes on every step, so it can't be converted once before the
/// loop.
///
/// Each step compares it with the largest possible position instead. A width
/// below that is already a machine word and needs no conversion.
#[test]
fn natural_a_loop_changes_is_read_as_a_number_where_small() {
    let emitted = split_by_width_passed("width + 1", "(sum + at % width * 3 + at / width) % 251");
    let cells = emitted.function("cells");
    assert_eq!(
        cells.count(Pattern::CallPrefix("nat.to_word")),
        0,
        "{cells:?}"
    );
    assert_eq!(cells.count(Pattern::CallPrefix("nat.div")), 0, "{cells:?}");
}

/// `walk` compares `limit`, which has no known bound, with `compared`.
fn compared_with_limit(compared: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        walk : (Nat, Nat, Nat, Nat) -> Nat
        walk(limit, other, left, sum) ->
          if left == 0 then sum
          else walk(limit * 3, other, left - 1, if limit < {compared} then sum + 1 else sum * 2 % 251)

        main!(host) -> (
          limit = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(3)
          once = walk(limit, limit * limit, host.args!().size() + 40, 0)
          host.exit!(U8.wrap(once + walk(limit + 1, limit * limit, host.args!().size() + 30, 1)))
        )
        "
        ),
    )
}

/// A natural stored as an object is larger than any number of half a word. The
/// comparison only has to check whether `limit` is an object.
#[test]
fn natural_is_compared_with_a_small_number_without_a_call() {
    let emitted = compared_with_limit("1000");
    let walk = emitted.function("walk");
    assert_eq!(
        walk.count(Pattern::CallPrefix("nat.compare")),
        0,
        "{walk:?}"
    );
}

/// Neither natural has a known bound, so both may be objects. A routine then
/// compares their digits.
#[test]
fn natural_is_compared_with_a_natural_by_a_call() {
    let emitted = compared_with_limit("other");
    let walk = emitted.function("walk");
    assert_eq!(
        walk.count(Pattern::CallPrefix("nat.compare")),
        1,
        "{walk:?}"
    );
}

/// `count` steps `k` until it equals `end`, which is below two million. Only
/// that equality test limits `k`.
fn counted_to_an_end(passed: &str, step: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        count : (Nat, Nat, Nat) -> Nat
        count(k, end, total) if k == end then total
        count(k, end, total) -> count(k + {step}, end, (total + k * 3) % 65521)

        main!(host) -> (
          args = host.args!()
          start = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3) % 1000000
          more = Nat.from_utf8(args.get(2).ok_or([])).ok_or(3) % 1000000
          host.exit!(U8.wrap(count({passed}, 0)))
        )
        "
        ),
    )
}

/// `k` starts no greater than `end` and steps by one only while the two differ.
/// It can never pass `end`, so it fits a machine word.
#[test]
fn a_count_stepping_to_the_end_it_started_below_stays_below_it() {
    for passed in ["start, start + more", "start, more + start", "0, more"] {
        let emitted = counted_to_an_end(passed, "1");
        assert_eq!(emitted.function("main!").calls("nat.mul"), 0, "{passed}");
    }
}

/// If `k` starts past `end` or steps over it, the two are never equal and `k`
/// grows without limit.
#[test]
fn a_count_that_may_pass_its_end_stays_a_natural() {
    for (passed, step) in [
        ("start, more", "1"),
        ("start + more, start", "1"),
        ("start, start + more", "2"),
    ] {
        let emitted = counted_to_an_end(passed, step);
        let main = emitted.function("main!");
        assert!(main.calls("nat.mul") > 0, "{passed} by {step}");
    }
}

/// `total` adds up a list of naturals that have no known bound.
fn summed() -> Emitted {
    Emitted::of(
        Stage::Target,
        "
        total : (List(Nat), Nat, Nat) -> Nat
        total(xs, at, sum) ->
          if xs.get(at) is Ok(x) then total(xs, at + 1, sum + x)
          else sum

        main!(host) -> (
          args = host.args!()
          xs = List.range(args.size() + 40).map(|n| n * n)
          host.exit!(U8.wrap(total(xs, 0, 0) + total(xs, 1, 2)))
        )
        ",
    )
}

const BYTE_SUM: &str = "
    total : (List(Nat), Nat) -> Nat
    total([], sum) -> sum
    total([term, *rest], sum) -> total(rest, sum + term.xor(7))

    app : {stdin: List(U8), *} -> Str
    app(input) -> (
      terms = input.stdin.map(.to_nat())
      total(terms, 0).inspect()
    )
    main!(host) -> host.run_stdin!(app)
";

#[test]
fn bounded_terms_over_a_list_are_added_as_machine_numbers() {
    let emitted = Emitted::of(Stage::Target, BYTE_SUM);
    assert_eq!(emitted.calls("nat.add"), 0);
    let package = support::Package::new("bounded-list-sum", BYTE_SUM);
    let input = [0, 1, 127, 255];
    let reference = support::run_file(&package.entry(), &input);
    assert_eq!(reference.written, "381\n");
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let ran = support::faun(&["run", "--target", target], &package.entry(), &[], &input);
        assert_eq!(ran.status, Some(0), "{target}: {}", ran.stderr);
        assert_eq!(ran.stdout, reference.written, "{target}");
    }
}

#[test]
fn a_sum_returned_beside_a_list_keeps_its_bound() {
    let source = r#"
        total : (List(Nat), Nat, List(Nat)) -> (List(Nat), Nat)
        total([], sum, seen) -> (seen, sum)
        total([term, *rest], sum, seen) -> total(rest, sum + term.xor(7), seen.append(term))

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          terms = input.stdin.map(.to_nat())
          (seen, result) = total(terms, 0, [])
          "${seen.size()} ${result}"
        )
        main!(host) -> host.run_stdin!(app)
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    assert_eq!(emitted.calls("nat.add"), 0);
    let package = support::Package::new("sum-and-list", source);
    let run = package.compile().run(&[0, 1, 127, 255]);
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "4 381\n");

    let growing = source.replace("term.xor(7)", "sum + term");
    let emitted = Emitted::of(Stage::Target, &growing);
    assert!(emitted.calls("nat.add") > 0);
}

/// Each of the three sums is bounded by the terms added to it. A sum that adds
/// another sum, or doubles itself, can outgrow a word and needs exact addition.
#[test]
fn every_sum_of_a_fold_is_bounded_by_its_own_terms() {
    let source = r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          sums = input.stdin.fold({red: 0, green: 0, blue: 0}, |{red, green, blue}, byte| (
            v = byte.to_nat()
            {red: red + v, green: green + v / 2, blue: blue + v / 4}
          ))
          "${sums.red} ${sums.green} ${sums.blue}"
        )
        main!(host) -> host.run_stdin!(app)
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    assert_eq!(emitted.calls("nat.add"), 0);
    let package = support::Package::new("three-sums", source);
    let run = package.compile().run(&[0, 1, 127, 255]);
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "383 190 94\n");

    for (blue, written) in [
        ("blue + red", "383 190 129\n"),
        ("blue * 2 + v", "383 190 513\n"),
    ] {
        let growing = source.replace("blue + v / 4", blue);
        let emitted = Emitted::of(Stage::Target, &growing);
        assert!(emitted.calls("nat.add") > 0, "{blue}");
        let package = support::Package::new("three-sums-growing", &growing);
        let run = package.compile().run(&[0, 1, 127, 255]);
        assert_eq!(run.written, written, "{blue}");
    }
}

#[test]
fn list_sum_with_an_unbounded_initial_value_keeps_exact_addition() {
    let source = BYTE_SUM.replace(
        "total(terms, 0).inspect()",
        "start = Nat.from_utf8(input.stdin).ok_or(0)\n      total(terms, start).inspect()",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    let main = emitted.function("main!");
    assert!(
        main.count_in_loops(Pattern::Call("nat.add")) > 0,
        "{main:?}"
    );
    let package = support::Package::new("unbounded-list-sum", &source);
    let input = b"18446744073709551616";
    let reference = support::run_file(&package.entry(), input);
    let expected = input
        .iter()
        .fold(1u128 << 64, |sum, byte| sum + u128::from(byte ^ 7));
    assert_eq!(reference.written, format!("{expected}\n"));
    let ran = support::faun(&["run"], &package.entry(), &[], input);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, reference.written);
}

#[test]
fn a_term_that_grows_with_the_total_keeps_exact_addition() {
    let source = BYTE_SUM.replace("sum + term.xor(7)", "sum + (sum + term.xor(7))");
    let emitted = Emitted::of(Stage::Target, &source);
    let main = emitted.function("main!");
    assert!(
        main.count_in_loops(Pattern::Call("nat.add")) > 0,
        "{main:?}"
    );
    let package = support::Package::new("growing-list-sum", &source);
    let input = [0; 80];
    let reference = support::run_file(&package.entry(), &input);
    assert_eq!(reference.written, format!("{}\n", 7 * ((1u128 << 80) - 1)));
    let ran = support::faun(&["run"], &package.entry(), &[], &input);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, reference.written);
}

/// Reading a number from the list doesn't claim it. The old total needs a
/// release only when it is an object, so the one release is in the branch that
/// calls `nat.add`.
#[test]
fn natural_sum_releases_what_it_consumed_only_where_it_called() {
    let emitted = summed();
    let total = emitted.function("total");
    assert_eq!(
        total.count_in_loops(Pattern::CallPrefix("nat.release")),
        1,
        "{total:?}"
    );
    assert_eq!(
        total.count_within(Pattern::CallPrefix("nat.release"), Pattern::Call("nat.add")),
        1,
        "{total:?}"
    );
    assert_eq!(
        total.count_within(Pattern::CallPrefix("nat.retain"), Pattern::Call("nat.add")),
        0,
        "{total:?}"
    );
}

/// When adding two small naturals overflows, the code subtracts the added
/// number again to recover the old sum. Nothing reads the old sum after the
/// addition, so a target can write the result over it.
#[test]
fn natural_sum_overflowing_takes_back_what_was_added() {
    let emitted = summed();
    let total = emitted.function("total");
    assert_eq!(
        total.count_within(Pattern::Call("nat.add"), Pattern::Binary(Binary::Sub)),
        1,
        "{total:?}"
    );
}

/// The 6502 holds a natural in 16-bit words. Splitting `bits` into words
/// creates divisions whose results are never read.
///
/// They must be removed before they become calls. The one call left divides by
/// 256, and the routine takes only the dividend.
#[test]
fn natural_split_into_words_leaves_no_division_unread() {
    let emitted = Emitted::of_target(
        Stage::Target,
        "mos6502-sim65",
        "
        Writer = {out: List(U8), bits: Nat, count: Nat}

        put : (Writer, Nat, Nat) -> Writer
        put({out, bits, count}, value, width) ->
          whole_bytes(out, bits + value.shift_left(count), count + width)

        whole_bytes : (List(U8), Nat, Nat) -> Writer
        whole_bytes(out, bits, count)
          if count >= 8 then whole_bytes(out.append(U8.wrap(bits % 256)), bits / 256, count - 8)
          else {out, bits, count}

        walk : (Nat, Nat, Writer) -> Writer
        walk(0, _, written) -> written
        walk(left, x, written) -> walk(left - 1, (x * 5 + 1) % 512, put(written, x, 9))

        main!(host) -> (
          args = host.args!()
          out = walk(args.size() * 100, 1, {out: [], bits: 0, count: 0}).out
          host.exit!(U8.wrap(out.size()))
        )
        ",
    );
    let main = emitted.function("main!");
    assert_eq!(
        main.count(Pattern::CallPrefix("nat.div_word")),
        1,
        "{main:?}"
    );
    let divided = emitted.function("nat.div_word");
    assert_eq!(divided.params().len(), 1, "{divided:?}");
}

fn machine_divisors(target: &str, ty: &str) -> Emitted {
    Emitted::of_target(
        Stage::Target,
        target,
        &format!(
            "
        scan : ({ty}, {ty}, {ty}, {ty}) -> {ty}
        scan(_, _, 0, sum) -> sum
        scan(x, divisor, left, sum) ->
          scan(x + 1, divisor, left - 1, sum + x / 7 + x % 5 + x / divisor)

        main!(host) -> (
          x = {ty}.wrap(Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(0))
          divisor = {ty}.wrap(Nat.from_utf8(host.args!().get(2).ok_or([])).ok_or(3))
          host.exit!(U8.wrap(scan(x, divisor, x, 0)))
        )
        "
        ),
    )
}

#[test]
fn machine_division_uses_a_reciprocal_for_constants() {
    for target in ["x86_64-linux", "aarch64-macos"] {
        for ty in ["U8", "U16", "U32", "U64"] {
            let emitted = machine_divisors(target, ty);
            let main = emitted.function("main!");
            assert_eq!(
                main.count_in_loops(Pattern::Binary(Binary::Div)),
                1,
                "{target} {ty}: {main:?}"
            );
            assert_eq!(
                main.count_in_loops(Pattern::Binary(Binary::Mod)),
                0,
                "{target} {ty}: {main:?}"
            );
            assert!(
                main.count_in_loops(Pattern::Binary(Binary::Mul)) > 0,
                "{target} {ty}: {main:?}"
            );
        }
    }
}

#[test]
fn wasm_keeps_machine_division_at_every_width() {
    for ty in ["U8", "U16", "U32", "U64"] {
        let emitted = machine_divisors("wasm32-wasi", ty);
        let main = emitted.function("main!");
        assert_eq!(
            main.count_in_loops(Pattern::Binary(Binary::Div)),
            2,
            "{ty}: {main:?}"
        );
        assert_eq!(
            main.count_in_loops(Pattern::Binary(Binary::Mod)),
            1,
            "{ty}: {main:?}"
        );
    }
}

#[test]
fn machine_division_stays_on_a_target_that_multiplies_in_software() {
    let emitted = machine_divisors("mos6502-sim65", "U16");
    let main = emitted.function("main!");
    assert_eq!(
        main.count_in_loops(Pattern::Binary(Binary::Div)),
        2,
        "{main:?}"
    );
    assert_eq!(
        main.count_in_loops(Pattern::Binary(Binary::Mod)),
        1,
        "{main:?}"
    );
}

#[test]
fn thumb_bounds_division_by_constants() {
    let emitted = Emitted::of_target(
        Stage::Target,
        "armv6m-mkr1010",
        "
        main!(host) -> (
          x = host.bus.read32!(0)
          host.exit!(U8.wrap(x / 7 + x % 5))
        )
        ",
    );
    let main = emitted.function("main!");
    assert!(main.count(Pattern::Binary(Binary::Div)) <= 1, "{main:?}");
    assert!(main.count(Pattern::Binary(Binary::Mod)) <= 1, "{main:?}");
    for helper in ["nat.div", "nat.mod"] {
        assert_eq!(main.count(Pattern::CallPrefix(helper)), 0, "{main:?}");
    }
}

/// Counts the multiples of three among `left` numbers starting at `x`.
fn multiples_of_three(target: &str) -> Emitted {
    Emitted::of_target(
        Stage::Target,
        target,
        "
        count : (U32, U32, U32) -> U32
        count(_, 0, sum) -> sum
        count(x, left, sum) ->
          count(x + 1, left - 1, if x % 3 == 0 then sum + 1 else sum)

        main!(host) -> (
          args = host.args!()
          x = U32.wrap(Nat.from_utf8(args.get(1).ok_or([])).ok_or(0))
          host.exit!(U8.wrap(count(x, x, 0)))
        )
        ",
    )
}

/// `x` is a multiple of an odd constant when its product with the constant's
/// inverse is small enough. Where multiplication is cheap, that replaces the
/// remainder.
#[test]
fn a_multiple_of_an_odd_constant_is_a_product_where_one_is_cheap() {
    for target in ["x86_64-linux", "aarch64-macos"] {
        let emitted = multiples_of_three(target);
        let main = emitted.function("main!");
        for op in [Binary::Mod, Binary::MulHigh] {
            assert_eq!(
                main.count_in_loops(Pattern::Binary(op)),
                0,
                "{target} {op:?}: {main:?}"
            );
        }
        // 3 * 0xaaaa_aaaa_aaaa_aaab is 1 modulo 2^64.
        assert_eq!(
            main.count_in_loops(Pattern::Uses(0xaaaa_aaaa_aaaa_aaab)),
            1,
            "{target}: {main:?}"
        );
    }
    let emitted = multiples_of_three("wasm32-wasi");
    let main = emitted.function("main!");
    assert_eq!(
        main.count_in_loops(Pattern::Binary(Binary::Mod)),
        1,
        "{main:?}"
    );
}

#[test]
fn bounded_natural_division_follows_target_policy() {
    for (target, divisions) in [("x86_64-linux", 0), ("wasm32-wasi", 1)] {
        let emitted = Emitted::of_target(
            Stage::Target,
            target,
            "
            main!(host) -> (
              args = host.args!()
              n = U64.wrap(Nat.from_utf8(args.get(1).ok_or([])).ok_or(0))
              x = n.to_nat()
              host.exit!(U8.wrap(x / 7 + x % 7))
            )
            ",
        );
        let main = emitted.function("main!");
        // wasm32 also divides once to unpack the U64 argument.
        assert_eq!(
            main.count(Pattern::Binary(Binary::Div)),
            divisions * 2,
            "{target}: {main:?}"
        );
        assert_eq!(
            main.count(Pattern::Binary(Binary::Mod)),
            divisions,
            "{target}: {main:?}"
        );
        assert_eq!(
            main.count(Pattern::Binary(Binary::MulHigh)),
            1 - divisions,
            "{target}: {main:?}"
        );
    }
}

/// Returns whether `quotient`, an expression over two `U64`s `a` and `b`, calls
/// the routines that multiply and divide naturals.
fn quotient_calls_natural_routines(target: &str, quotient: &str) -> bool {
    let emitted = Emitted::of_target(
        Stage::Target,
        target,
        &format!(
            "
            main!(host) -> (
              a = U64.wrap(host.args!().size()) * 0x9e3779b97f4a7c15
              b = U64.wrap(host.args!().size()) * 0xbf58476d1ce4e5b9
              host.exit!(U8.wrap({quotient}))
            )
            "
        ),
    );
    let main = emitted.function("main!");
    ["nat.mul", "nat.div"]
        .into_iter()
        .any(|routine| main.count(Pattern::CallPrefix(routine)) > 0)
}

#[test]
fn high_half_of_a_u64_product_needs_no_natural() {
    for target in [
        "x86_64-linux",
        "aarch64-macos",
        "wasm32-wasi",
        "mos6502-sim65",
    ] {
        for quotient in [
            "a.to_nat() * b.to_nat() / 18446744073709551616",
            "(a.to_nat() * b.to_nat()).shift_right(64)",
        ] {
            assert!(
                !quotient_calls_natural_routines(target, quotient),
                "{target}: {quotient}"
            );
        }
        let sum = "(a.to_nat() + 1) * b.to_nat() / 18446744073709551616";
        assert!(quotient_calls_natural_routines(target, sum), "{target}");
    }
}

/// `total` folds over a range, which keeps the current number and a count of
/// the steps left. `kept` has the same two counters, but also uses the steps
/// left in its sum.
fn counted_down(target: &str) -> Emitted {
    Emitted::of_target(
        Stage::Target,
        target,
        "
        total : Nat -> Nat
        total(n) -> List.range(n).fold(0, |sum, i| sum + i * i % 7)

        kept : (Nat, Nat, Nat) -> Nat
        kept(at, 0, sum) -> sum
        kept(at, left, sum) -> kept(at + 1, left - 1, sum + left * at % 7)

        main!(host) -> (
          args = host.args!()
          host.exit!(U8.wrap(total(args.size() + 100) + kept(0, args.size() + 50, 0)))
        )
        ",
    )
}

/// In `total`, only the stopping test reads the number of steps left. The loop
/// drops that counter and compares the current number with the end of the
/// range.
#[test]
fn walk_counts_once_where_one_count_says_when_to_stop() {
    let emitted = counted_down("x86_64-linux");
    let total = emitted.function("range_from.forward+List.fold.counted.asked");
    assert_eq!(
        total.count_in_loops(Pattern::Bounded(Binary::Sub, u64::from(u32::MAX))),
        0,
        "{total:?}"
    );
    let kept = emitted.function("kept.counted.asked");
    assert_eq!(
        kept.count_in_loops(Pattern::Bounded(Binary::Sub, u64::from(u32::MAX))),
        1,
        "{kept:?}"
    );
}

/// On a 16-bit machine, counting down to zero is cheaper than comparing two
/// words, so the loop keeps both counters.
#[test]
fn walk_on_a_sixteen_bit_machine_counts_down() {
    let emitted = counted_down("mos6502-sim65");
    let total = emitted.function("range_from.forward+List.fold.counted.asked");
    assert_eq!(
        total.count_in_loops(Pattern::Bounded(Binary::Sub, 255)),
        1,
        "{total:?}"
    );
}

/// `walk` takes four elements of a `List(element)` per step and adds `term`, an
/// expression over them, to its sum.
fn summed_terms(element: &str, term: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        walk : (List({element}), Nat) -> Nat
        walk([a, b, c, d, *rest], sum) -> walk(rest, sum + {term})
        walk(_, sum) -> sum

        main!(host) -> (
          args = host.args!()
          elements = List.range(args.size() * 4 + 40).map(|i| {element}.wrap(i * 7919))
          host.exit!(U8.wrap(walk(elements, 0)))
        )
        "
        ),
    )
}

/// The four terms and their total all fit a word. They are added as machine
/// words, and only the total is added to the natural.
#[test]
fn bounded_products_are_summed_as_words_before_the_natural() {
    let emitted = summed_terms(
        "U8",
        "a.to_nat() + b.to_nat() * 256 + c.to_nat() * 65536 + d.to_nat() * 16777216",
    );
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::CallPrefix("nat.mul")), 0, "{main:?}");
    assert_eq!(
        main.count_in_loops(Pattern::CallPrefix("nat.add")),
        2,
        "{main:?}"
    );
}

/// The product of two 64-bit numbers can be wider than a word.
#[test]
fn product_wider_than_a_word_is_a_natural_product() {
    let emitted = summed_terms("U64", "a.to_nat() * b.to_nat() + c.to_nat() + d.to_nat()");
    let main = emitted.function("main!");
    assert_eq!(
        main.count_in_loops(Pattern::CallPrefix("nat.mul")),
        1,
        "{main:?}"
    );
}

/// `dot` reads `xs` and `ys` at each index in `List.range(count)`.
fn dotted(count: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        dot : (List(U8), List(U8)) -> Nat
        dot(xs, ys) -> List.range({count}).fold(0, |sum, i| sum + xs.get(i).ok_or(0).to_nat() * ys.get(i).ok_or(0).to_nat())

        main!(host) -> (
          xs = List.range(host.args!().size() + 40).map(|i| U8.wrap(i * 7))
          ys = List.range(host.args!().size() + 30).map(|i| U8.wrap(i * 5))
          host.exit!(U8.wrap(dot(xs, ys)))
        )
        "
        ),
    )
}

/// The index counts from zero up to `xs.size()`, so reading `xs` needs no
/// bounds check. `ys` may be shorter, so reading it does.
#[test]
fn read_at_a_number_below_the_length_it_counts_to_is_not_checked() {
    let counted = dotted("xs.size()")
        .function("main!")
        .count_in_loops(Pattern::Compare(Relation::Less));
    let beyond = dotted("xs.size() + 1")
        .function("main!")
        .count_in_loops(Pattern::Compare(Relation::Less));
    assert_eq!(counted + 1, beyond);
}

#[test]
fn decimal_argument_has_no_startup_error_path() {
    let emitted = Emitted::of(
        Stage::Target,
        "main!(host) -> (
          args = host.args!()
          bytes = args.get(1).ok_or([])
          host.exit!(U8.wrap(Nat.from_utf8(bytes).ok_or(0)))
        )",
    );
    assert!(!emitted.has("stop"));
}

fn rectangular_grid(size: &str, row: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        main!(host) -> (
          width = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(3)
          height = Nat.from_utf8(host.args!().get(2).ok_or([])).ok_or(5)
          at = Nat.from_utf8(host.args!().get(3).ok_or([])).ok_or(4)
          count = Nat.from_utf8(host.args!().get(4).ok_or([])).ok_or(0)
          grid = List.repeat(U8.wrap(count), {size})
          x = at % width
          y = at / width
          value = if x > 0 & x + 1 < width & y > 0 & {row} then (
            center = grid.get(at).ok_or(247)
            neighbor = grid.get(at + width + 1).ok_or(246)
            center + neighbor
          ) else 7
          host.exit!(value)
        )
        "
        ),
    )
}

#[test]
fn an_interior_neighbour_is_below_the_rectangular_extent() {
    let grid = rectangular_grid("width * height", "y + 1 < height");
    assert_eq!(grid.count(Pattern::Yield(246)), 0);
    assert_eq!(grid.count(Pattern::Yield(247)), 0);
}

#[test]
fn a_neighbour_outside_the_guard_keeps_its_check() {
    let grid = rectangular_grid("width * height", "y < height");
    assert_eq!(grid.count(Pattern::Yield(246)), 1);
    assert_eq!(grid.count(Pattern::Yield(247)), 0);
}

#[test]
fn an_independent_buffer_length_keeps_the_checks() {
    let grid = rectangular_grid("count", "y + 1 < height");
    assert_eq!(grid.count(Pattern::Yield(246)), 1);
    assert_eq!(grid.count(Pattern::Yield(247)), 1);
}

#[test]
fn the_quotient_of_a_position_below_a_product_is_below_the_height() {
    let compared = |extent: &str| {
        Emitted::of(
            Stage::Target,
            &format!(
                "
        main!(host) -> (
          width = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(3)
          height = Nat.from_utf8(host.args!().get(2).ok_or([])).ok_or(5)
          at = Nat.from_utf8(host.args!().get(3).ok_or([])).ok_or(4)
          length = Nat.from_utf8(host.args!().get(4).ok_or([])).ok_or(20)
          value = if width > 0 then (
            if at < {extent} then (
              if at / width < height then 7 else 246
            ) else 8
          ) else 8
          host.exit!(value)
        )"
            ),
        )
    };
    assert_eq!(compared("width * height").count(Pattern::Yield(246)), 0);
    assert_eq!(compared("length").count(Pattern::Yield(246)), 1);
}

fn rectangular_times(guard: &str, backedge: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            r"
next : (List(U8), List(U8), Nat, Nat) -> List(U8)
next(image, onto, width, height) -> onto.with_index().map(|(at, old)| (
  x = at % width
  y = at / width
  if x > 0 & x + 1 < width & y > 0 & {guard} then (
    first = image.get(at - width - 1).ok_or(247)
    last = image.get(at + width + 1).ok_or(246)
    first + last
  ) else old
))

main!(host) -> (
  width = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(3)
  height = Nat.from_utf8(host.args!().get(2).ok_or([])).ok_or(5)
  count = Nat.from_utf8(host.args!().get(3).ok_or([])).ok_or(11)
  rounds = Nat.from_utf8(host.args!().get(4).ok_or([])).ok_or(3)
  amount = width * height
  start = List.repeat(U8.wrap(count), amount)
  other = List.repeat(U8.wrap(count + 1), amount)
  (image, _) = rounds.times((start, other), |(a, b)| (
    b = next(a, b, width, height)
    (next(b, a, width, height), {backedge})
  ))
  host.exit!(U8.wrap(image.map(.to_nat()).sum()))
)
"
        ),
    )
}

#[test]
fn both_rectangular_extents_are_preserved_through_times() {
    let grid = rectangular_times("y + 1 < height", "b");
    assert_eq!(grid.count(Pattern::Yield(246)), 0);
    assert_eq!(grid.count(Pattern::Yield(247)), 0);
}

#[test]
fn a_missing_edge_guard_leaves_the_neighbour_check_inside_times() {
    let grid = rectangular_times("y < height", "b");
    assert_eq!(grid.count(Pattern::Yield(246)), 1);
    assert_eq!(grid.count(Pattern::Yield(247)), 0);
}

#[test]
fn a_replaced_buffer_cannot_use_the_initial_extent() {
    let grid = rectangular_times(
        "y + 1 < height",
        "if count > 50 then List.repeat(0, count) else b",
    );
    assert_eq!(grid.count(Pattern::Yield(246)), 1);
    assert_eq!(grid.count(Pattern::Yield(247)), 1);
}

/// `mixed` folds over `count` numbers and takes a remainder by `n` for each.
/// Returns whether the compiled loop knows that `n` is at least one.
fn divides_past_nought(count: &str) -> bool {
    let emitted = Emitted::of(
        Stage::Claims,
        &format!(
            "
            mixed : (Nat, Nat) -> Nat
            mixed(n, m) -> List.range({count}).fold(0, |sum, at| (sum + at * 31 % n) % 65521)

            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(mixed(args.size() % 50, args.size() % 40)))
            )
            "
        ),
    );
    let walk = emitted.function("range_from.forward+List.fold.counted.asked");
    let positive = Class::Bounded(barb::Bounds::new(1, Some(49)));
    walk.params().contains(&positive)
}

/// A range of `n * 8` numbers is empty when `n` is zero, so inside the loop `n`
/// is at least one.
#[test]
fn walk_over_multiple_of_divisor_divides_past_nought() {
    assert!(divides_past_nought("n * 8"));
}

/// A range of `m` numbers may have elements even when `n` is zero.
#[test]
fn walk_over_count_apart_from_divisor_may_divide_by_nought() {
    assert!(!divides_past_nought("m"));
}

/// Compiles `mixed` for the 6502. It folds over `count` numbers and takes a
/// remainder by `n` for each.
fn narrow_walk(count: &str) -> Emitted {
    Emitted::of_target(
        Stage::Claims,
        "mos6502-sim65",
        &format!(
            "
            mixed : Nat -> Nat
            mixed(n) -> List.range({count}).fold(0, |sum, at| (sum + at * 31 % n) % 65521)

            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(mixed(Nat.from_utf8(args.get(1).ok_or([])).ok_or(10))))
            )
            "
        ),
    )
}

/// A range's count is checked against the length of the longest possible list.
/// On a 16-bit machine, passing that check for `n * 8` proves that `n` fits a
/// word.
#[test]
fn checked_count_bounds_its_factor_on_a_narrow_machine() {
    let emitted = narrow_walk("n * 8");
    let bounded = Class::Bounded(barb::Bounds::new(1, Some(8191)));
    let walk = emitted.function("range_from.forward+List.fold.counted.asked");
    assert!(walk.params().contains(&bounded), "{walk:?}");
    assert!(emitted.calls("seq.too_long") > 0);
}

#[test]
fn count_within_longest_list_is_not_checked() {
    let emitted = narrow_walk("n % 12");
    assert_eq!(emitted.calls("seq.too_long"), 0);
}

/// `spelled` builds a string of `length` letters on the 6502. `letter` computes
/// each one from a seed that may need two words and a position that fits in
/// one.
fn spelled(stage: Stage, letter: &str) -> Emitted {
    Emitted::of_target(
        stage,
        "mos6502-sim65",
        &format!(
            "
            letter : (Nat, Nat) -> U8
            letter(seed, at) -> {letter}

            spelled : (Nat, Nat) -> Str
            spelled(length, seed) -> Str.from_ascii(List.range(length).map(|at| letter(seed, at))).ok_or(\"\")

            main!(host) -> (
              args = host.args!()
              n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(5)
              host.println!(spelled(n % 12, n % 60000))
              host.exit!(0)
            )
            "
        ),
    )
}

const DIVIDED: &str = "'a' + U8.wrap((seed * 31 + at * 17) % 26)";

/// In `seed * 31 + at * 17`, the sum may need two words but `at * 17` fits in
/// one.
#[test]
fn term_of_a_wide_sum_is_held_at_its_own_width() {
    let emitted = spelled(Stage::Claims, DIVIDED);
    assert!(emitted.count(Pattern::Bounded(Binary::Mul, 170)) > 0);
}

/// Each letter is a remainder of a two-word number, which is divided one word
/// at a time when the high word is zero.
///
/// The loop must still reserve room for every letter before it starts, as a
/// loop that repeats one letter does.
#[test]
fn loop_dividing_two_words_makes_room_before_it() {
    let grown = |letter| spelled(Stage::Target, letter).count(Pattern::CallPrefix("seq.after"));
    assert_eq!(grown(DIVIDED), grown("'a'"));
}

fn repeated_update(index: &str, item: &str, next: &str) -> usize {
    Emitted::of(
        Stage::Target,
        &format!(
            "
            bump : (List(Nat), Nat) -> List(Nat)
            bump(xs, i) -> xs.drop(i) is (
              [x, *_] then bump(xs.set({index}, {item}), {next})
              _ then xs
            )
            main!(host) -> (
              xs = List.range(host.args!().size() + 5)
              result = host.args!().fold(xs, |row, _| bump(row, 0))
              host.print_lines!([result.inspect()])
              host.exit!(0)
            )
            "
        ),
    )
    .calls("nat.add")
}

#[test]
fn each_pass_raises_each_element_at_most_once() {
    assert_eq!(repeated_update("i", "x + 9", "i + 1"), 0);
    assert_eq!(repeated_update("i", "(i * i).min(x + 9)", "i + 1"), 0);
}

#[test]
fn repeated_updates_need_both_progress_and_a_limit() {
    assert!(repeated_update("i + 1", "x + 9", "i + 1") > 0);
    assert!(repeated_update("i", "x + 9", "i") > 0);
    assert!(repeated_update("i", "(i * i).max(x + 9)", "i + 1") > 0);
    assert!(repeated_update("i", "x + 18446744073709551615", "i + 1") > 0);
}

/// Enough calls that the compiler doesn't inline `plus`. The tests can then
/// check the code of `plus` by itself.
const SUMS: usize = 16;

/// A program that prints the sum of a number from its arguments and `second`.
fn signed_sums(second: &str) -> String {
    let prints = "host.println!(plus(a, b).inspect())\n".repeat(SUMS);
    format!(
        r"
        import faun {{Pos, NegSucc, Succ}}

        gap : (Nat, Nat) -> Int
        gap(a, 0) -> Pos(a)
        gap(0, Succ(b)) -> NegSucc(b)
        gap(Succ(a), Succ(b)) -> gap(a, b)

        plus : (Int, Int) -> Int
        plus(Pos(a), Pos(b)) -> Pos(a + b)
        plus(NegSucc(a), NegSucc(b)) -> NegSucc(a + b + 1)
        plus(Pos(a), NegSucc(b)) -> gap(a, Succ(b))
        plus(NegSucc(a), Pos(b)) -> gap(b, Succ(a))

        main!(host) -> (
          a = host.args!().get(1).try_map(Int.from_utf8).ok_or(0)
          b = host.args!(){second}
          {prints}
          host.exit!(0)
        )
        "
    )
}

/// The bits that are clear in every natural below 2^58. The code tests them
/// once before it adds two integers as signed words.
const NOT_SMALL: Pattern = Pattern::Uses(31 << 59 | 1);

#[test]
fn signed_addition_needs_both_mixed_sign_equations() {
    let source = signed_sums(".get(2).try_map(Int.from_utf8).ok_or(0)");
    let emitted = Emitted::of(Stage::Target, &source);
    assert_eq!(emitted.function("plus").count(NOT_SMALL), 1);
    let different = source.replace("gap(b, Succ(a))", "gap(a, Succ(b))");
    let emitted = Emitted::of(Stage::Target, &different);
    assert_eq!(emitted.function("plus").count(NOT_SMALL), 0);
    check_signed_sums(&source);
}

/// One operand is parsed and the other grows in a loop, so neither has a known
/// bound and they belong to different families. `plus` is still compiled as one
/// definition.
#[test]
fn signed_addition_keeps_its_word_path_between_families() {
    let source = signed_sums(".fold(0, |sum, word| Int.of_nat(word.size()) - sum * 3)");
    let emitted = Emitted::of(Stage::Target, &source);
    assert_eq!(emitted.function("plus").count(NOT_SMALL), 1);
}

fn check_signed_sums(source: &str) {
    let program = support::Package::new("signed-add", source);
    let bound = 1_i128 << 62;
    for (a, b) in [
        (bound - 1, bound - 1),
        (-bound, -bound),
        (17, -17),
        (-17, 16),
        (bound, -bound - 1),
        (1 << 80, -9),
    ] {
        let args: [&str; 2] = [&a.to_string(), &b.to_string()];
        let run = support::faun(&["run"], &program.entry(), &args, b"");
        assert_eq!(run.status, Some(0), "{}", run.stderr);
        assert_eq!(run.stdout, format!("{}\n", a + b).repeat(SUMS));
    }
}

fn flat_grid(size: &str, index: &str, guard: &str) -> usize {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        main!(host) -> (
          args = host.args!()
          width = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
          height = Nat.from_utf8(args.get(2).ok_or([])).ok_or(5)
          row = Nat.from_utf8(args.get(3).ok_or([])).ok_or(4)
          column = Nat.from_utf8(args.get(4).ok_or([])).ok_or(1)
          grid = List.repeat(U8.wrap(row), {size})
          value = if row < height & {guard} then grid.get({index}).ok_or(246) else 7
          host.exit!(value)
        )
    "
        ),
    )
    .count(Pattern::Yield(246))
}

#[test]
fn flat_positions_need_both_dimensions_and_the_right_stride() {
    let size = "width * height";
    let index = "column + width * row";
    let guard = "column < width";
    assert_eq!(flat_grid(size, index, guard), 0);
    assert_eq!(
        flat_grid("height * width", "row * width + column", guard),
        0
    );
    assert_eq!(flat_grid(size, index, "column <= width"), 1);
    assert_eq!(flat_grid("width * row", index, guard), 1);
    assert_eq!(flat_grid(size, "column + height * row", guard), 1);
}

#[test]
fn a_nested_walk_may_stop_early_but_must_stay_inside_the_grid() {
    for (limit, checks) in [("i.min(m)", 0), ("i.max(m)", 1)] {
        let grid = Emitted::of(
            Stage::Target,
            &format!(
                "
            main!(host) -> (
              args = host.args!()
              n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
              m = Nat.from_utf8(args.get(2).ok_or([])).ok_or(4)
              grid = List.range(n * n).map(|i| U8.wrap(i + m))
              sum = List.range(n).fold(0, |sum, i| List.range({limit}).fold(sum, |total, j|
                total + grid.get(j * n + i).ok_or(246).to_nat()
              ))
              host.exit!(U8.wrap(sum))
            )
        "
            ),
        );
        assert_eq!(grid.count(Pattern::Yield(246)), checks);
    }
}

#[test]
fn alternating_grids_need_the_same_extent_on_every_round() {
    for (width, checks) in [("n", 0), ("rounds", 2)] {
        let program = |step: &str| {
            format!(
                "
            step(src, dst, n) -> {step}
              if i >= 1 & i + 1 < n & j >= 1 & j + 1 < n then
                U8.wrap(src.get(k + n).ok_or(246).to_nat() + 1)
              else dst.get(k).ok_or(0)
            ))

            main!(host) -> (
              args = host.args!()
              n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
              rounds = Nat.from_utf8(args.get(2).ok_or([])).ok_or(2)
              a = List.range(n * {width}).map(|i| U8.wrap(i))
              b = List.range(n * n).map(|i| U8.wrap(i + 1))
              (answer, _) = List.range(rounds).fold((a, b), |pair, _| (
                (x, y) = pair
                z = step(x, y, n)
                (step(z, x, n), z)
              ))
              host.exit!(answer.get(n + 1).ok_or(0))
            )
        "
            )
        };
        let flat = program(
            "List.range(n * n).map(|k| (\n              i = k / n\n              j = k % n",
        );
        let grid = Emitted::of(Stage::Target, &flat);
        assert_eq!(grid.count(Pattern::Yield(246)), checks);
    }
}

#[test]
fn a_product_bounds_each_ordered_factor_in_one_direction() {
    for (given, consequence, checks) in [
        ("a * (a + b) <= 100", "a <= 10", 0),
        ("a * (a + b) <= 100", "a <= 9", 1),
        ("a * (a + b) <= 100", "b <= 10", 1),
        ("a <= b & b * a <= 12", "a <= 3", 0),
        ("a <= b & b * a >= 12", "b >= 4", 0),
        ("a <= b & b * a >= 12", "a >= 4", 1),
        ("a * b <= 12", "a <= 3", 1),
    ] {
        let emitted = Emitted::of(
            Stage::Target,
            &format!(
                "
                main!(host) -> (
                  args = host.args!()
                  a = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
                  b = Nat.from_utf8(args.get(2).ok_or([])).ok_or(5)
                  x = if {given} then (if {consequence} then 4 else 246) else 9
                  host.exit!(U8.wrap(x))
                )
                "
            ),
        );
        assert_eq!(
            emitted.count(Pattern::Yield(246)),
            checks,
            "{given}, {consequence}"
        );
    }
}

#[test]
fn a_countdown_product_bounds_the_quotient_by_its_invariant_factor() {
    for (length, checks) in [
        ("w * h", 0),
        ("h * w", 0),
        ("(w + 1) * h", 1),
        ("w * h + 5", 1),
    ] {
        let emitted = Emitted::of(
            Stage::Target,
            &format!(
                "
                main!(host) -> (
                  args = host.args!()
                  w = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
                  h = args.size() % 18
                  cells = List.range({length}).map(|i| if i / w <= 17 then i else 246)
                  host.println!(cells.inspect())
                  host.exit!(0)
                )
                "
            ),
        );
        assert_eq!(emitted.count(Pattern::Yield(246)), checks, "{length}");
    }
}

/// A callback for `cells.with_index()` that divides each position by `w`.
///
/// It yields 246 if the quotient is above 17, and 247 if the remainder isn't
/// below `w`. The compiler removes a branch it can prove is never taken.
const SPLIT: &str = "|(i, cell)| if i / w <= 17 then (if i % w < w then cell else 247) else 246";

/// Counts the branches of [`SPLIT`] that yield 246 and 247 in the compiled
/// program.
fn split_fallbacks(source: &str) -> [usize; 2] {
    let emitted = Emitted::of(Stage::Target, source);
    [246, 247].map(|fallback| emitted.count(Pattern::Yield(fallback)))
}

/// A list of `w * h` elements is empty when `w` is zero. In any other, each
/// position divided by `w` is below `h`. The proof needs every caller of
/// `marks` to pass such a list.
#[test]
fn a_list_as_long_as_a_product_bounds_the_split_of_its_positions() {
    for (first, second, kept) in [
        ("w * h", "w * h", 0),
        ("h * w", "w * h", 0),
        ("w * h", "(w + 1) * h", 1),
        ("w * h + 5", "w * h + 5", 1),
        ("h * 7", "h * 7", 1),
    ] {
        let fallbacks = split_fallbacks(&format!(
            "
            marks : (List(Nat), Nat) -> List(Nat)
            marks(cells, w) -> cells.with_index().map({SPLIT})

            main!(host) -> (
              args = host.args!()
              w = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
              h = args.size() % 18
              cells = List.range({first}).map(|i| i % 7)
              others = List.range({second}).map(|i| i % 5)
              host.println!(marks(cells, w).inspect())
              host.println!(marks(others, w).inspect())
              host.println!(cells.inspect())
              host.println!(others.inspect())
              host.exit!(0)
            )
            "
        ));
        assert_eq!(fallbacks, [kept; 2], "{first}, {second}");
    }
}

/// `map_with_state` returns a list beside the final state. The list is as long
/// as the range it was built from.
#[test]
fn a_list_built_beside_state_keeps_the_product_it_was_counted_over() {
    for (length, kept) in [("w * h", 0), ("w * h + 5", 1)] {
        let fallbacks = split_fallbacks(&format!(
            "
            main!(host) -> (
              args = host.args!()
              w = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
              h = args.size() % 18
              (_, cells) = List.range({length}).map_with_state(1, |state, i| (state * 5 % 7, state + i))
              host.println!(cells.with_index().map({SPLIT}).inspect())
              host.println!(cells.inspect())
              host.exit!(0)
            )
            "
        ));
        assert_eq!(fallbacks, [kept; 2], "{length}");
    }
}

#[test]
fn plain_subtraction_needs_ordered_operands_and_can_narrow_the_result() {
    for (guard, operation) in [
        ("x <= y", Binary::Sub),
        ("x <= y + 1", Binary::Monus),
        // Each operand can need five bits, but their difference fits in four.
        // Subtract at the wider class before narrowing the result.
        ("x >= 1 & x <= y", Binary::Sub),
    ] {
        let emitted = Emitted::of(
            Stage::Claims,
            &format!(
                "
                main!(host) -> (
                  args = host.args!()
                  x = args.size() % 17
                  y = args.get(1).ok_or([]).size() % 17
                  answer = if {guard} then y - x else 99
                  host.exit!(U8.wrap(answer))
                )
                "
            ),
        );
        assert_eq!(emitted.count(Pattern::Bounded(operation, 16)), 1, "{guard}");
    }
}

#[test]
fn nested_grids_need_a_common_extent_on_every_path() {
    for (grids, checks) in [
        ("[a, b].drop(j)", 0),
        ("[a, b].keep(i).reverse()", 0),
        ("[a, b].set(i, a).drop(j)", 0),
        (
            "List.range(j).map(|k| List.repeat(U8.wrap(k), m * n)).drop(i)",
            0,
        ),
        ("[a, short].drop(j)", 1),
        ("(if i == 0 then [b, short] else [b, a]).drop(j)", 1),
        ("[a, b].set(i, short).drop(j)", 1),
    ] {
        let program = Emitted::of(
            Stage::Target,
            &format!(
                "
            main!(host) -> (
              args = host.args!()
              n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(3)
              m = Nat.from_utf8(args.get(2).ok_or([])).ok_or(5)
              i = Nat.from_utf8(args.get(3).ok_or([])).ok_or(2)
              j = Nat.from_utf8(args.get(4).ok_or([])).ok_or(1)
              a = List.repeat(U8.wrap(i), n * m)
              b = List.repeat(U8.wrap(j), m * n)
              short = List.repeat(U8.wrap(j), m * n - 1)
              grids = {grids}
              total = grids.fold(0, |s, grid|
                if i < m & j < n then s + grid.get(i * n + j).ok_or(246).to_nat() else s
              )
              host.exit!(U8.wrap(total))
            )
        "
            ),
        );
        assert_eq!(program.count(Pattern::Yield(246)), checks, "{grids}");
    }
}

#[test]
fn a_shared_stride_and_height_keep_both_coordinate_guards() {
    let source = "
        import faun.combinatorics {product2}

        pixel(w, h, src, p) -> (
          (y, x) = p
          if !(x >= 1 & x + 1 < w & y >= 1 & y + 1 < h) return 0
          i = y * w + x
          src.get(i + w + 1).ok_or(246).to_nat()
        )

        main!(host) -> (
          args = host.args!()
          w = Nat.from_utf8(args.get(1).ok_or([])).ok_or(4)
          h = w
          src = List.range(w * h).map(U8.wrap)
          total = product2(List.range(h), List.range(w)).map(|p| pixel(w, h, src, p)).sum()
          host.exit!(U8.wrap(total))
        )
    ";
    for (offset, checks) in [("i + w + 1", 0), ("i + w + 2", 1)] {
        let program = Emitted::of(Stage::Target, &source.replace("i + w + 1", offset));
        assert_eq!(program.count(Pattern::Yield(246)), checks, "{offset}");
    }
}

/// The loop counts to `(size - 2) * (size - 2)`, so dividing by `size - 2`
/// gives a row below `size - 2`, whose first index fits a word.
///
/// Dividing by any other width can give a row as large as the count.
#[test]
fn a_position_inside_a_grid_fits_a_word() {
    let source = "
        main!(host) -> (
          size = host.stdin.read_all!().ok_or([]).size()
          cells = List.range(size * size).map(|k| U8.wrap(k))
          total = List.range((size - 2) * (size - 2)).fold(0, |hash, k| (
            i = (k / (size - 2) + 1) * size + k % (size - 2) + 1
            (hash * 31 + cells.get(i).ok_or(0).to_nat()) % 65521
          ))
          host.exit!(U8.wrap(total))
        )
    ";
    for (stride, wide) in [("size - 2)", false), ("size - 3)", true)] {
        let source = source
            .replace("k / (size - 2)", &format!("k / ({stride}"))
            .replace("k % (size - 2)", &format!("k % ({stride}"));
        let program = Emitted::of(Stage::Target, &source);
        let main = program.function("main!");
        let multiplied = main.count_in_loops(Pattern::Call("nat.mul"));
        assert_eq!(multiplied > 0, wide, "{stride}");
    }
}

/// The largest natural stored without an allocation is just below 2^31 on a
/// 32-bit target and 2^63 on a 64-bit one. This compares numbers near those
/// limits, and near 2^64, with constants on both sides.
#[test]
fn naturals_compare_with_large_constants_without_building_them() {
    let source = r#"
        bit : Bool -> Str
        bit(True) -> "1"
        bit(False) -> "0"

        compared : Nat -> Str
        compared(v) -> [
            "${bit(v < 2147483647)}${bit(2147483647 < v)}${bit(v <= 2147483647)}${bit(v == 2147483647)}",
            "${bit(v < 2147483648)}${bit(2147483648 < v)}${bit(v <= 2147483648)}${bit(v == 2147483648)}",
            "${bit(v < 9223372036854775807)}${bit(9223372036854775807 < v)}${bit(v <= 9223372036854775807)}${bit(v == 9223372036854775807)}",
            "${bit(v < 9223372036854775808)}${bit(9223372036854775808 < v)}${bit(v <= 9223372036854775808)}${bit(v == 9223372036854775808)}",
            "${bit(v < 18446744073709551615)}${bit(18446744073709551615 < v)}${bit(v <= 18446744073709551615)}${bit(v == 18446744073709551615)}",
            "${bit(v < 18446744073709551616)}${bit(18446744073709551616 < v)}${bit(v <= 18446744073709551616)}${bit(v == 18446744073709551616)}",
        ].fold("", |text, piece| text.concat(piece))

        main!(host) -> (
          n = host.args!().size()
          near = [1, 2147483648, 9223372036854775808, 18446744073709551616]
          near.each!(|base| List.range(3).each!(|k|
            host.println!(compared(base + n * k - 1))
          ))
          host.exit!(0)
        )
    "#;
    let program = Emitted::of(Stage::Target, source);
    assert_eq!(program.calls("nat.from_word"), 0);
    let expected = "101010101010101010101010 101010101010101010101010 101010101010101010101010 001110101010101010101010 010000111010101010101010 010001001010101010101010 010001000011101010101010 010001000100001110101010 010001000100010010101010 010001000100010000111010 010001000100010001000011 010001000100010001000100";
    let package = support::Package::new("large", source);
    for target in support::MACHINES {
        let ran = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        let lines: Vec<_> = ran.stdout.split_whitespace().collect();
        assert_eq!(lines.join(" "), expected, "{target}: {}", ran.stderr);
    }
}

/// A path of length `n` has steps of one or three. Unfolding reaches
/// the same shorter path by taking those steps in either order.
#[test]
fn carries_the_counts_of_shorter_paths_in_a_loop() {
    let emitted = Emitted::of(
        Stage::Target,
        r#"
        paths : U64 -> U64
        paths(n) if n < 3 then 1
        paths(n) -> paths(n - 1) + paths(n - 3)

        main!(host) -> host.run!(|{args}| (
          n = args.get(1).try_map(Nat.from_utf8).ok_or(20)
          "${paths(U64.wrap(n))}"
        ))
        "#,
    );
    let paths = emitted.function("paths");
    assert_eq!(paths.count(Pattern::Call("paths")), 0, "{paths:?}");
    // One addition for the count and one for the index.
    assert_eq!(paths.count_in_loops(Pattern::Binary(Binary::Add)), 2);
}
