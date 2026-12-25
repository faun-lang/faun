//! Tests that a list is never built if it is only walked once or only compared.
//!
//! `List.range(n).fold(...)`, `List.repeat(x, n).sum()` and a walk through
//! `List.range(n).map(...)` cost the same as the loop written by hand. So does
//! `key == [grey]`, because the comparison destructures `key` where the caller
//! built it.

use crate::support::{Counted, Package, run_counting_fuel};

struct Measured {
    printed: String,
    fuel: u64,
}

fn measure_fuel(package: &Package, steps: usize) -> Measured {
    let Counted {
        status,
        written,
        fuel,
    } = run_counting_fuel(&package.entry(), &vec![0; steps]);
    assert_eq!(status, 0);
    Measured {
        printed: written.trim().to_owned(),
        fuel,
    }
}

fn measure_step_cost(package: &Package) -> Measured {
    let Measured { fuel: first, .. } = measure_fuel(package, 100);
    let Measured {
        printed,
        fuel: second,
    } = measure_fuel(package, 200);
    Measured {
        printed,
        fuel: (second - first) / 100,
    }
}

fn build_stepping_program(name: &str, source: &str) -> Package {
    Package::new(
        name,
        &format!(
            r#"
            import faun {{Succ}}

            {source}

            steps : (Nat, Nat, Nat) -> Nat
            steps(_, 0, total) -> total
            steps(at, Succ(left), total) -> steps(at + 1, left, step(at, total))

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> "${{steps(0, input.stdin.size(), 0)}}"

            main!(host) -> host.run_stdin!(app)
            "#
        ),
    )
}

/// `slack` is the percentage that a step may cost above the loop written by
/// hand.
fn assert_as_cheap(name: &str, slack: u64, natural: &str, by_hand: &str) {
    let natural = build_stepping_program(name, natural);
    let by_hand = build_stepping_program(&format!("{name}-by-hand"), by_hand);
    let Measured {
        printed: natural_printed,
        fuel: natural_step,
    } = measure_step_cost(&natural);
    let Measured {
        printed: hand_printed,
        fuel: hand_step,
    } = measure_step_cost(&by_hand);
    assert_eq!(natural_printed, hand_printed);
    assert!(
        natural_step * 100 <= hand_step * (100 + slack),
        "a step cost {natural_step} fuel written naturally and {hand_step} by hand"
    );
}

#[test]
fn folded_range() {
    assert_as_cheap(
        "unbuilt-range-fold",
        2,
        r"
        step : (Nat, Nat) -> Nat
        step(at, total) -> List.range(48).fold(total, |sum, column| sum + column + at)
        ",
        r"
        columns : (Nat, Nat, Nat, Nat) -> Nat
        columns(_, _, 0, sum) -> sum
        columns(at, column, Succ(left), sum) -> columns(at, column + 1, left, sum + column + at)

        step : (Nat, Nat) -> Nat
        step(at, total) -> columns(at, 0, 48, total)
        ",
    );
}

/// The step ignores the element. So the range's index is never computed, and
/// the fold costs the same as `n.times`.
#[test]
fn elementless_fold_costs_times() {
    assert_as_cheap(
        "unbuilt-range-unread",
        0,
        r"
        step : (Nat, Nat) -> Nat
        step(at, total) -> List.range(48).fold(total, |sum, _| (sum * 3 + at) % 1000003)
        ",
        r"
        step : (Nat, Nat) -> Nat
        step(at, total) -> 48.times(total, |sum| (sum * 3 + at) % 1000003)
        ",
    );
}

/// Returns a program that calls `fib` on a number read from its input, which is
/// the input's bytes in base 256 plus their count. Nothing bounds that number.
///
/// To get the number `n`, a test passes `n` zero bytes.
fn build_reading_program(name: &str, source: &str) -> Package {
    Package::new(
        name,
        &format!(
            r#"
            {source}

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> (
              read = input.stdin.fold(0, |n, byte| n * 256 + byte.to_nat())
              "${{fib(read + input.stdin.size())}}"
            )

            main!(host) -> host.run_stdin!(app)
            "#
        ),
    )
}

/// `n.times` counts down with the predecessor that a `Succ` pattern gives. Once
/// a pattern has shown that `k` isn't zero, `k - 1` should cost the same.
#[test]
fn predecessor_costs_times() {
    let natural = build_reading_program(
        "unbuilt-count-down",
        r"
        down : (Nat, Nat, Nat) -> Nat
        down(0, a, _) -> a
        down(k, a, b) -> down(k - 1, b, (a + b) % 1000003)

        fib : Nat -> Nat
        fib(n) -> down(n, 0, 1)
        ",
    );
    let times = build_reading_program(
        "unbuilt-count-times",
        r"
        fib : Nat -> Nat
        fib(n) -> (
          (a, _) = n.times((0, 1), |(a, b)| (b, (a + b) % 1000003))
          a
        )
        ",
    );
    let Measured {
        printed: natural_printed,
        fuel: natural_step,
    } = measure_step_cost(&natural);
    let Measured {
        printed: times_printed,
        fuel: times_step,
    } = measure_step_cost(&times);
    assert_eq!(natural_printed, times_printed);
    assert!(
        natural_step <= times_step,
        "a step cost {natural_step} fuel counted down and {times_step} with times"
    );
}

#[test]
fn summed_repeat() {
    assert_as_cheap(
        "unbuilt-repeat",
        2,
        r"
        step : (Nat, Nat) -> Nat
        step(at, total) -> total + List.repeat(at % 5, 48).sum()
        ",
        r"
        repeated : (Nat, Nat, Nat) -> Nat
        repeated(_, 0, sum) -> sum
        repeated(value, Succ(left), sum) -> repeated(value, left, sum + value)

        step : (Nat, Nat) -> Nat
        step(at, total) -> total + repeated(at % 5, 48, 0)
        ",
    );
}

#[test]
fn recursive_filter_map() {
    // Queens walks a range again for every queen it places.
    assert_as_cheap(
        "unbuilt-queens",
        20,
        r"
        clear : (Nat, List(Nat), Nat) -> Bool
        clear(_, [], _) -> True
        clear(column, [queen, *_], distance) if queen == column | queen + distance == column | column + distance == queen then False
        clear(column, [_, *queens], distance) -> clear(column, queens, distance + 1)

        ways : (Nat, Nat, List(Nat)) -> Nat
        ways(_, 0, _) -> 1
        ways(size, rows, queens) -> List.range(size)
          .keep_if(|column| clear(column, queens, 1))
          .map(|column| ways(size, rows - 1, [column, *queens]))
          .sum()

        step : (Nat, Nat) -> Nat
        step(at, total) -> total + ways(4 + at % 2, 4 + at % 2, [])
        ",
        r"
        clear : (Nat, List(Nat), Nat) -> Bool
        clear(_, [], _) -> True
        clear(column, [queen, *_], distance) if queen == column | queen + distance == column | column + distance == queen then False
        clear(column, [_, *queens], distance) -> clear(column, queens, distance + 1)

        columns : (Nat, Nat, Nat, List(Nat), Nat) -> Nat
        columns(size, column, rows, queens, sum) -> (
          if column >= size return sum
          more = if clear(column, queens, 1) then ways(size, rows - 1, [column, *queens]) else 0
          columns(size, column + 1, rows, queens, sum + more)
        )

        ways : (Nat, Nat, List(Nat)) -> Nat
        ways(_, 0, _) -> 1
        ways(size, rows, queens) -> columns(size, 0, rows, queens, 0)

        step : (Nat, Nat) -> Nat
        step(at, total) -> total + ways(4 + at % 2, 4 + at % 2, [])
        ",
    );
}

#[test]
fn compared_literal() {
    // This is PNG's tRNS test: a grey sample is hidden if it equals the only
    // element of the key.
    assert_as_cheap(
        "unbuilt-literal",
        // The comparison costs more for four reasons. It computes the literal's
        // remainder, which is several operations, before it looks at the list.
        //
        // The match by hand releases the key in the branch that matched it. The
        // comparison is a call and can't do that, which costs about ten fuel a
        // step.
        //
        // The match also knows where `key` returns the empty list, and doesn't
        // release that one. This saves about seven fuel. It is evaluated inside
        // the arms of `key`, which decide its result, and the comparison isn't.
        // This saves about seven more.
        22,
        r"
        key : Nat -> List(Nat)
        key(at) -> if at % 3 == 0 then [] else [at % 5]

        step : (Nat, Nat) -> Nat
        step(at, total) -> if key(at / 3) == [at % 5] then total + 1 else total
        ",
        r"
        key : Nat -> List(Nat)
        key(at) -> if at % 3 == 0 then [] else [at % 5]

        step : (Nat, Nat) -> Nat
        step(at, total) -> if key(at / 3) is (
          [k] then k == at % 5
          _ then False
        ) then total + 1 else total
        ",
    );
}

#[test]
fn longer_literal_by_element() {
    // For an RGB sample, PNG's tRNS test compares three elements with three.
    // The literal is computed before the comparison starts, while the match by
    // hand stops at the first element that differs. That costs about three
    // fuel a step.
    assert_as_cheap(
        "unbuilt-literal-rgb",
        12,
        r"
        key : Nat -> List(Nat)
        key(at) -> if at % 4 == 0 then [] else [at % 2, at % 3, at % 5]

        step : (Nat, Nat) -> Nat
        step(at, total) -> if key(at) == [at % 2, (at / 2) % 3, at % 5] then total + 1 else total
        ",
        r"
        key : Nat -> List(Nat)
        key(at) -> if at % 4 == 0 then [] else [at % 2, at % 3, at % 5]

        step : (Nat, Nat) -> Nat
        step(at, total) -> if key(at) is (
          [r, g, b] then r == at % 2 & g == (at / 2) % 3 & b == at % 5
          _ then False
        ) then total + 1 else total
        ",
    );
}

#[test]
fn mapped_range_indexed() {
    // `get` also reads two positions past the end. It must find nothing there,
    // as it would in a list that was built.
    assert_as_cheap(
        "unbuilt-positions",
        5,
        r"
        indexed : (List(Nat), Nat, Nat) -> Nat
        indexed(xs, i, sum) -> (
          if i >= xs.size() + 2 return sum
          indexed(xs, i + 1, sum + xs.get(i).ok_or(7))
        )

        step : (Nat, Nat) -> Nat
        step(at, total) -> indexed(List.range(48).map(|column| column * 3 + at), 0, total)
        ",
        r"
        columns : (Nat, Nat, Nat, Nat) -> Nat
        columns(_, _, 0, sum) -> sum + 14
        columns(at, column, Succ(left), sum) -> columns(at, column + 1, left, sum + column * 3 + at)

        step : (Nat, Nat) -> Nat
        step(at, total) -> columns(at, 0, 48, total)
        ",
    );
}

#[test]
fn neighbouring_rows_can_each_be_returned() {
    let package = Package::new(
        "neighbouring-rows",
        r"
        app(input) -> (
          n = input.stdin.size()
          rows = List.range(n + 2).map(|y| List.range(n + 1).map(|x| y * 10 + x))
          List.range(n).map(|y| [
            rows.get(y).ok_or([]),
            rows.get(y + 1).ok_or([]),
            rows.get(y + 2).ok_or([])
          ]).reverse().inspect()
        )
        main!(host) -> host.run_stdin!(app)
        ",
    );
    let program = package.compile();
    for n in [0, 1, 2, 9] {
        let result = program.count_calls(&vec![0; n]);
        let rows: Vec<Vec<_>> = (0..n + 2)
            .map(|y| (0..=n).map(|x| y * 10 + x).collect())
            .collect();
        let expected = rows.windows(3).rev().collect::<Vec<_>>();
        assert_eq!(result.status, 0);
        assert_eq!(result.written.trim(), format!("{expected:?}"));
    }
}

#[test]
fn overlapping_reads_keep_their_own_fallbacks() {
    for fallback in [7, 19] {
        let package = Package::new(
            "overlapping",
            &format!(
                "
                app(input) -> (
                  xs = input.stdin
                  List.range(xs.size() + 2).fold(0, |s, i|
                    s + xs.get(i + 2).ok_or(7).to_nat() * 3 + xs.get(i).ok_or({fallback}).to_nat()
                  ).inspect()
                )
                main!(host) -> host.run_stdin!(app)
                "
            ),
        );
        let program = package.compile();
        for xs in [&[][..], &[3], &[1, 2, 3, 4]] {
            let result = program.count_calls(xs);
            let expected: usize = (0..xs.len() + 2)
                .map(|i| {
                    3 * usize::from(*xs.get(i + 2).unwrap_or(&7))
                        + usize::from(*xs.get(i).unwrap_or(&fallback))
                })
                .sum();
            assert_eq!(result.status, 0);
            assert_eq!(result.written.trim(), expected.to_string());
        }
    }
}
