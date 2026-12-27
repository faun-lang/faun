//! Tests that several ways of writing the same program compile equally well.
//! Each test compares them using the output of `faun emit target`.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::step_cost::{STEPS, StepCost};
use faun_machine::ir::Binary;
use faun_machine::ir::block::Match;

/// A program that blurs each element of a grid `n` elements wide.
struct Blur {
    element: &'static str,
    /// Returns an expression for the mean of the elements at four indices.
    mean: fn([&str; 4]) -> String,
}

const BYTES: Blur = Blur {
    element: "U8",
    mean: |[a, b, c, d]| {
        let read = |at| format!("image.get({at}).ok_or(0).to_nat()");
        let sum = [a, b, c, d].map(read).join(" + ");
        format!("U8.wrap(({sum}) / 4)")
    },
};

const FLOATS: Blur = Blur {
    element: "F64",
    mean: |[a, b, c, d]| {
        let read = |at| format!("image.get({at}).ok_or(0.0)");
        let sum = [a, b, c, d].map(read).join(" + ");
        format!("0.25 * ({sum})")
    },
};

const NEIGHBOURS: [&str; 4] = ["i - 1", "i + 1", "i - n", "i + n"];

const COORDINATES: &str = "(x, y) = (i % n, i / n)";

impl Blur {
    /// Returns whether the compiled blur computes several elements at a time.
    fn batches(&self, coordinates: &str, chosen: &str, indices: [&str; 4]) -> bool {
        let Self { element, mean, .. } = self;
        let chosen = chosen.replace("MEAN", &mean(indices));
        let emitted = Emitted::of_level(
            Stage::Target,
            "x86-64-v3",
            &format!(
                "
        inside : (Nat, Nat) -> Bool
        inside(x, n) -> x > 0 & x + 1 < n

        blur : (List({element}), List({element}), Nat) -> List({element})
        blur(image, onto, n) -> onto.with_index().map(|(i, old)| (
          {coordinates}
          {chosen}
        ))

        main!(host) -> (
          n = host.args!().size() + 30
          image = List.range(n * n).map(|i| {element}.WIDEN(i % 97))
          (blurred, _) = 9.times((image, image), |(from, onto)| (blur(from, onto, n), from))
          host.exit!(if blurred == image & inside(n, n * n) then 1 else 0)
        )
        "
            )
            .replace(
                "WIDEN",
                if *element == "U8" {
                    "wrap"
                } else {
                    "round_of_nat"
                },
            ),
        );
        emitted.batches() > 0
    }
}

/// Each condition checks that a pixel isn't on the border of the grid.
#[test]
fn a_blur_batches_however_its_border_is_written() {
    for blur in [BYTES, FLOATS] {
        for chosen in [
            "if x > 0 & x + 1 < n & y > 0 & y + 1 < n then MEAN else old",
            "if x > 0 & x < n - 1 & y > 0 & y < n - 1 then MEAN else old",
            "if x >= 1 & y >= 1 & x + 1 < n & y + 1 < n then MEAN else old",
            "if x != 0 & x != n - 1 & y != 0 & y != n - 1 then MEAN else old",
            "if x == 0 | y == 0 | x + 1 == n | y + 1 == n then old else MEAN",
            "if y > 0 & y + 1 < n then (if x > 0 & x + 1 < n then MEAN else old) else old",
            "if inside(x, n) & inside(y, n) then MEAN else old",
        ] {
            assert!(
                blur.batches(COORDINATES, chosen, NEIGHBOURS),
                "{} {chosen}",
                blur.element
            );
        }
    }
}

#[test]
fn a_blur_batches_however_its_column_is_written() {
    let chosen = "if x > 0 & x + 1 < n & y > 0 & y + 1 < n then MEAN else old";
    for column in ["i % n", "i - y * n", "i - n * (i / n)"] {
        let coordinates = format!("y = i / n\n          x = {column}");
        for blur in [BYTES, FLOATS] {
            assert!(
                blur.batches(&coordinates, chosen, NEIGHBOURS),
                "{} {column}",
                blur.element
            );
        }
    }
}

/// This `if` picks a pixel's value and doesn't depend on its position, so it
/// doesn't prevent batching.
#[test]
fn a_difference_kept_above_zero_batches() {
    let difference = Blur {
        element: "F64",
        mean: |[a, b, _, _]| {
            let read = |at| format!("image.get({at}).ok_or(0.0)");
            let (left, right) = (read(a), read(b));
            format!("(d = {left} - {right}\n            if d < 0.0 then 0.0 else d)")
        },
    };
    let chosen = "if x > 0 & x + 1 < n & y > 0 & y + 1 < n then MEAN else old";
    assert!(difference.batches(COORDINATES, chosen, NEIGHBOURS));
}

/// These conditions leave out a column inside the row, so the blurred pixels
/// don't match the grid's border.
#[test]
fn a_blur_does_not_batch_across_a_test_within_the_row() {
    for blur in [BYTES, FLOATS] {
        for chosen in [
            "if x > 0 & x + 2 < n & y > 0 & y + 1 < n then MEAN else old",
            "if x > 0 & x < n - 2 & y > 0 & y + 1 < n then MEAN else old",
        ] {
            assert!(
                !blur.batches(COORDINATES, chosen, NEIGHBOURS),
                "{} {chosen}",
                blur.element
            );
        }
    }
}

#[test]
#[ignore = "optimization observed by just compare"]
fn compare_blur_coordinates() {
    let chosen = "if x > 0 & x + 1 < n & y > 0 & y + 1 < n then MEAN else old";
    let indices = [
        "y * n + x - 1",
        "y * n + x + 1",
        "(y - 1) * n + x",
        "(y + 1) * n + x",
    ];
    super::compare::optimization(
        "vectorized blur",
        BYTES.batches(COORDINATES, chosen, indices),
    );
}

/// Returns whether `made` is computed several bytes at a time. `made` is an
/// expression for a list of bytes that may use the lists `from` and `onto` and
/// the byte `k`.
///
/// The lengths of the lists have no known bound except the size of memory.
fn maps(made: &str) -> bool {
    repeats(
        made,
        "(result, _) = 9.times((from, from), |(a, b)| (made(a, b, k), a))",
    )
}

/// Like [`maps`], but `result` is the code that applies `made` repeatedly.
fn repeats(made: &str, result: &str) -> bool {
    let emitted = Emitted::of_level(
        Stage::Target,
        "x86-64-v3",
        &format!(
            "
        made : (List(U8), List(U8), U8) -> List(U8)
        made(from, onto, k) -> {made}

        main!(host) -> (
          from = host.stdin.read_all!().ok_or([])
          k = U8.wrap(host.args!().size())
          {result}
          host.exit!(if result == from then 1 else 0)
        )
        "
        ),
    );
    emitted.batches() > 0
}

#[test]
fn a_repeated_map_of_bytes_batches_whether_or_not_it_keeps_the_last() {
    for result in [
        "(result, _) = 9.times((from, from), |(a, b)| (made(a, b, k), a))",
        "result = 9.times(from, |a| made(a, [], k))",
        "result = 40.times(from, |a| made(a, [], k))",
        "result = host.args!().size().times(from, |a| made(a, [], k))",
    ] {
        assert!(repeats("from.map(|p| p ^ 90)", result), "{result}");
    }
}

#[test]
fn a_map_of_bytes_batches_whatever_it_makes_of_each() {
    for each in [
        "p + 9",
        "255 - p",
        "p ^ k",
        "p & 90",
        "p >> 3",
        "if p < 100 then 0 else 255",
        "if k <= p then p else k",
    ] {
        assert!(maps(&format!("from.map(|p| {each})")), "{each}");
    }
}

#[test]
fn an_average_of_two_lists_batches_however_they_are_read() {
    for made in [
        "from.map2(onto, |p, q| U8.wrap((p.to_nat() + q.to_nat()) / 2))",
        "from.with_index().map(|(i, p)| U8.wrap((p.to_nat() + onto.get(i).ok_or(0).to_nat()) / 2))",
    ] {
        assert!(maps(made), "{made}");
    }
}

/// The first product can overflow a 16-bit lane. The second fits, but only
/// products with a constant are batched.
#[test]
fn a_map_of_products_lanes_cannot_make_is_not_batched() {
    for each in [
        "U8.wrap(p.to_nat() * 300 / 7)",
        "U8.wrap(p.to_nat() * p.to_nat() / 256)",
    ] {
        let made = format!("from.map(|p| {each})");
        assert!(!maps(&made), "{each}");
    }
}

/// Returns whether `total` is computed several bytes at a time. `total` is an
/// expression for a number that may use the byte lists `from` and `onto`.
fn totals(total: &str) -> bool {
    let emitted = Emitted::of_level(
        Stage::Target,
        "x86-64-v3",
        &format!(
            "
        total : (List(U8), List(U8)) -> Nat
        total(from, onto) -> {total}

        main!(host) -> (
          from = host.stdin.read_all!().ok_or([])
          host.exit!(U8.wrap(total(from, from.drop(1))))
        )
        "
        ),
    );
    emitted.batches() > 0
}

#[test]
fn a_total_of_bytes_batches_however_it_is_written() {
    for total in [
        "from.fold(0, |sum, p| sum + p.to_nat())",
        "from.fold(0, |sum, p| p.to_nat() + sum)",
        "from.map(|p| p.to_nat()).sum()",
        "from.fold(U32.wrap(0), |sum, p| sum + U32.of_u8(p)).to_nat()",
        "from.fold(0, |sum, p| if p < 100 then sum + 1 else sum)",
        "from.fold(0, |sum, p| if p >= 100 then sum else 1 + sum)",
        "from.fold(0, |sum, p| if p >= 48 & p <= 57 then sum + 1 else sum)",
        "from.fold(U8.wrap(0), |most, p| most.max(p)).to_nat()",
        "from.fold(U8.wrap(0), |most, p| if p > most then p else most).to_nat()",
        "from.fold(U8.wrap(0), |odd, p| p ^ odd).to_nat()",
        "List.map2(from, onto, |p, q| p.to_nat() * q.to_nat()).sum()",
        "List.map2(from, onto, |p, q| if p < q then q - p else p - q).fold(0, |sum, d| sum + d.to_nat())",
    ] {
        assert!(totals(total), "{total}");
    }
}

/// Adler-32 keeps a sum of the bytes and a sum of those sums.
#[test]
fn a_sum_of_sums_batches_whichever_comes_first() {
    for step in [
        "(low + U32.of_u8(p), high + low)",
        "(low + U32.of_u8(p), high + (low + U32.of_u8(p)))",
        "(U32.of_u8(p) + low, U32.of_u8(p) + low + high)",
    ] {
        let sums = format!("from.fold((U32.wrap(1), U32.wrap(0)), |(low, high), p| {step})");
        let total = format!(
            "(\n          (low, high) = {sums}\n          (low ^ high).to_nat()\n        )"
        );
        assert!(totals(&total), "{step}");
    }
}

/// Each byte changes the effect of the next, so the bytes can't be taken
/// together.
#[test]
fn a_fold_that_depends_on_the_order_of_its_bytes_is_not_batched() {
    for total in [
        "from.fold(U32.wrap(0), |sum, p| (sum << 1) ^ U32.of_u8(p)).to_nat()",
        "from.fold(U32.wrap(0), |sum, p| sum * 31 + U32.of_u8(p)).to_nat()",
        "from.fold(0, |sum, p| if sum < 1000 then sum + p.to_nat() else sum)",
    ] {
        assert!(!totals(total), "{total}");
    }
}

/// Folds over a list of bytes with `step`, which returns the next `total`.
fn counted(step: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        kept : List(U8) -> Nat
        kept(bytes) -> bytes.fold(0, |total, byte| {step})

        main!(host) -> (
          bytes = host.stdin.read_all!().ok_or([])
          host.exit!(U8.wrap(kept(bytes)))
        )
        "
        ),
    )
}

/// Each byte adds at most a constant, so the list's length bounds the count
/// whichever branch is taken.
#[test]
fn a_count_fits_a_word_however_its_step_is_chosen() {
    for step in [
        "total + (if byte > 9 then 1 else 0)",
        "if byte > 9 then total + 1 else total",
        "if byte > 9 then (if byte > 99 then total + 2 else total + 1) else total",
    ] {
        let emitted = counted(step);
        assert_eq!(emitted.count(Pattern::CallPrefix("nat.add")), 0, "{step}");
    }
}

/// Doubling grows the total exponentially, so the list's length doesn't keep it
/// within a word.
#[test]
fn a_total_one_arm_doubles_is_a_natural_of_any_size() {
    let emitted = counted("if byte > 9 then total + total else total + 1");
    assert_ne!(emitted.count(Pattern::CallPrefix("nat.add")), 0);
}

/// Counts the searches that skip to the next byte equal to a given one.
fn searches(step: &str) -> usize {
    counted(step).count(Pattern::Find(Match::Equal))
}

#[test]
fn a_count_of_one_byte_searches_for_it_however_it_is_written() {
    for step in [
        "if byte == 10 then total + 1 else total",
        "if 10 == byte then total + 1 else total",
        "if byte != 10 then total else 1 + total",
        "total + (if byte == 10 then 1 else 0)",
        "(if byte == 10 then 1 else 0) + total",
        "if byte == 10 then total else total + 1",
    ] {
        assert_eq!(searches(step), 1, "{step}");
    }
}

/// Every byte changes the total here, so a search can't skip any.
#[test]
fn a_count_does_not_skip_bytes_that_each_change_it_otherwise() {
    for step in [
        "if byte == 10 then total else total + 2",
        "total + (if byte == 10 then 1 else 3)",
        "if byte < 10 then total + 1 else total",
    ] {
        assert_eq!(searches(step), 0, "{step}");
    }
}

/// Half of all byte values are outside ASCII. A search that stops that often
/// costs many times more than testing each byte.
#[test]
fn a_count_searches_only_for_bytes_that_are_few() {
    for step in [
        "if byte < 100 then total + 1 else total",
        "if byte >= 100 then total + 1 else total",
        "if byte < 128 then total else total + byte.to_nat()",
    ] {
        assert_eq!(counted(step).count(Pattern::Search), 0, "{step}");
    }
}

/// Counts the multiplications in a program that divides each number of a list
/// and puts it back together with `whole`.
fn rebuilt(whole: &str) -> usize {
    let emitted = Emitted::of(
        Stage::Target,
        &format!(
            "
        whole : (List(Nat), Nat, Nat) -> List(Nat)
        whole(numbers, n, m) -> numbers.map(|i| {whole})

        main!(host) -> (
          n = host.args!().size() + 3
          numbers = whole(List.range(n + 90), n, n + 1)
          host.exit!(U8.wrap(numbers.sum()))
        )
        "
        ),
    );
    emitted.count(Pattern::Binary(Binary::Mul))
}

#[test]
fn a_number_is_its_quotients_multiple_and_its_remainder() {
    let split = rebuilt("(i / n) * n + i % m");
    for whole in [
        "(i / n) * n + i % n",
        "i % n + n * (i / n)",
        "i - (i / n) * n + i % n",
    ] {
        assert!(rebuilt(whole) < split, "{whole}");
    }
}

/// Reads three fields of a record and keeps a list of the keys that were read.
const NOTED_KEYS: &str = r#"
    Read(a) : [Read(a, List(Str)), Missing(Str)]

    field : (List(U8), Nat, Str) -> Read(U8)
    field(row, at, key) -> row.get(at) is (
      Ok(value) then Read(value, [key])
      Error(_) then Missing(key)
    )

    concat : (Read(a), Read(b), (a, b) -> c) -> Read(c)
    concat(Missing(key), _, _) -> Missing(key)
    concat(_, Missing(key), _) -> Missing(key)
    concat(Read(x, xs), Read(y, ys), combine) -> Read(combine(x, y), xs.concat(ys))

    known : List(U8) -> Nat
    known(row) ->
      concat.{a: field(row, 0, "a"), b: field(row, 1, "b"), c: field(row, 2, "c")} is (
        Read({a, b, c}, keys) then a.to_nat() + b.to_nat() * c.to_nat() + (if keys.contains("c") then 1 else 0)
        Missing(key) then key.size()
      )

    app : {stdin: List(U8), *} -> Str
    app({stdin, *}) -> List.range(stdin.size()).map(|at| known(stdin.drop(at))).sum().inspect()
"#;

/// Each field adds a list with one constant key. The compiler joins the lists
/// before the program runs.
#[test]
fn joining_lists_of_known_keys_joins_nothing() {
    let step = StepCost::of(NOTED_KEYS);
    assert_eq!(step.calls_to("seq.join") / STEPS, 0);
    assert_eq!(step.allocations() / STEPS, 0);
}

/// Counts the allocations each search makes. `kept` defines a function that
/// picks some elements of a list, and the search looks for a key among them.
fn blocks_a_search(kept: &str) -> u64 {
    let step = StepCost::of(&format!(
        "
    Slot : [Full(Nat, Nat), Gone]

    kept : List(Slot) -> List((Nat, Nat))
    {kept}

    has : (List(Slot), Nat) -> Bool
    has(slots, wanted) -> kept(slots).map(|(key, _)| key).any(|key| key == wanted)

    app : {{stdin: List(U8), *}} -> Str
    app({{stdin, *}}) -> (
      slots = List.range(20).map(|n| if n == stdin.size() % 7 then Gone else Full(n, n))
      (stdin.with_index().count(|(at, _)| has(slots, at % 30)) > 0).inspect()
    )"
    ));
    step.allocations() / STEPS
}

/// These are different ways to write the filter. Its result is only searched,
/// so the list is never built.
#[test]
fn keeping_some_elements_builds_no_list_to_search() {
    for kept in [
        "kept(slots) -> slots.flat_map(|slot| slot is (
          Full(key, value) then [(key, value)]
          Gone then []
        ))",
        "kept(slots) -> slots.fold([], |built, slot| slot is (
          Full(key, value) then built.append((key, value))
          Gone then built
        ))",
        "kept(slots) -> slots.fold([], |built, slot| (
          slot is Full(key, value) else return built
          if key == 3 then built else [*built, (key, value)]
        ))",
        "kept(slots) -> onto(slots, [])

        onto : (List(Slot), List((Nat, Nat))) -> List((Nat, Nat))
        onto([], built) -> built
        onto([slot, *rest], built) -> onto(rest, slot is (
          Full(key, value) then built.concat([(key, value)])
          Gone then built
        ))",
    ] {
        assert_eq!(blocks_a_search(kept), 0, "{kept}");
    }
}

/// The loop reads the new list twice, once for its size and once to pass it on,
/// so the list must be built.
#[test]
fn a_kept_list_read_as_it_grows_is_built() {
    let kept = "kept(slots) -> onto(slots, [], 0)

    onto : (List(Slot), List((Nat, Nat)), Nat) -> List((Nat, Nat))
    onto([], built, _) -> built
    onto([slot, *rest], built, seen) -> (
      next = slot is (
        Full(key, value) then built.append((key, value + seen))
        Gone then built
      )
      onto(rest, next, next.size())
    )";
    assert!(blocks_a_search(kept) > 0);
}

/// The search reads the keys from the map's own entries.
#[test]
fn searching_the_keys_of_a_map_builds_no_list() {
    let step = StepCost::of(
        "
    app : {stdin: List(U8), *} -> Str
    app({stdin, *}) -> (
      table = Map.of_list(List.range(12).map(|n| (n, n * stdin.size())))
      found = stdin.with_index().count(|(at, _)| table.keys().any(|key| key == at % 30))
      found.inspect()
    )",
    );
    assert_eq!(step.allocations() / STEPS, 0);
}
