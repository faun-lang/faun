//! Tests how a declared type shaped like a list is stored.
//!
//! It is a chain of cells when the program extends values that are still in
//! use. It is a buffer when the program doesn't, or when a function that walks
//! it calls itself outside tail position. The 6502 always uses a buffer, so
//! running on every machine compares the two layouts.

use crate::support::{MACHINES, Package, Ran, faun};

/// Builds every trail one step longer than `known`, then every trail one step
/// longer than each of those. The loop reads each trail again after extending
/// it.
const BRANCHING: &str = r#"
        import faun {Succ}

        Trail : [Start, Step(Nat, Trail)]

        known : Trail
        known = Step(1, Step(2, Start))

        total : (Trail, Nat) -> Nat
        total(Start, sum) -> sum
        total(Step(n, rest), sum) -> total(rest, sum + n)

        same : (Trail, Trail) -> Bool
        same(Start, Start) -> True
        same(Step(a, left), Step(b, right)) -> a == b & same(left, right)
        same(_, _) -> False

        branches : (Trail, Nat, List(Trail)) -> List(Trail)
        branches(_, 0, built) -> built
        branches(trail, Succ(left), built) -> branches(trail, left, [Step(left, trail), *built])

        longest : (List(Trail), Trail) -> Result(Trail, [None])
        longest([], Start) -> Error(None)
        longest([], best) -> Ok(best)
        longest([each, *rest], best) if total(each, 0) > total(best, 0) then longest(rest, each)
        longest([_, *rest], best) -> longest(rest, best)

        round : Nat -> Nat
        round(n) -> (
          first = branches(known, n + 4, [])
          second = first.flat_map(|trail| branches(trail, n + 2, []))
          sum = second.fold(0, |sum, each| sum + total(each, 0))
          best = longest(second, Start) is (
            Ok(Step(top, rest)) then top * 100 + total(rest, 0)
            Ok(Start) then 1
            Error(None) then 2
          )
          twins = first.fold(0, |count, each| if same(each, Step(n, known)) then count + 1 else count)
          sum * 1000 + best * 10 + twins
        )

        main!(host) -> (
          args = host.args!()
          n = args.size()
          host.println!("${round(n)} ${round(n + 1)} ${total(known, 0)}")
          host.exit!(0)
        )
        "#;

fn round(n: u64) -> u64 {
    let known = vec![1, 2];
    let branches = |trail: &[u64], count: u64| -> Vec<Vec<u64>> {
        (0..count).map(|left| [&[left], trail].concat()).collect()
    };
    let first = branches(&known, n + 4);
    let second: Vec<Vec<u64>> = first
        .iter()
        .flat_map(|trail| branches(trail, n + 2))
        .collect();
    let total = |trail: &[u64]| trail.iter().sum::<u64>();
    let sum: u64 = second.iter().map(|each| total(each)).sum();
    // On a tie, `longest` keeps the earlier trail.
    let heaviest = second.iter().map(|each| total(each)).max().unwrap();
    let best = second.iter().find(|each| total(each) == heaviest).unwrap();
    let best = best[0] * 100 + total(&best[1..]);
    let twin = [&[n], &known[..]].concat();
    let twins = u64::from(first.contains(&twin));
    sum * 1000 + best * 10 + twins
}

/// Returns the text that describes how `target` stores the type `name`, from
/// the report of `faun emit storage`.
fn layout(package: &Package, target: &str, name: &str) -> String {
    let Ran { stdout, stderr, .. } = faun(
        &[
            "emit", "storage", "--facts", "--target", target, "--only", name,
        ],
        &package.entry(),
        &[],
        b"",
    );
    let (_, found) = stdout
        .split_once(&format!("\n{name}: "))
        .unwrap_or_else(|| panic!("{target}: no layout of {name}: {stdout}{stderr}"));
    found.to_owned()
}

#[test]
fn a_type_extended_while_in_use_is_a_chain_and_runs_everywhere() {
    let package = Package::new("chained-types", BRANCHING);
    let expected = format!("{} {} 3", round(1), round(2));
    assert_eq!(expected, "92071 171081 3");
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected.as_str()),
            "{target}: {stderr}"
        );
    }
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let layout = layout(&package, target, "Trail");
        assert!(layout.starts_with("cell"), "{target}: {layout}");
        assert!(
            layout.contains("Why: values are extended while still in use"),
            "{target}: {layout}"
        );
    }
    let layout = layout(&package, "mos6502-sim65", "Trail");
    assert!(layout.starts_with("three words"), "{layout}");
}

#[test]
fn a_type_built_once_and_folded_over_stays_a_buffer() {
    let package = Package::new(
        "chains-built-once",
        r#"
        import faun {Succ}

        Trail : [Start, Step(Nat, Trail)]

        built : (Nat, Trail) -> Trail
        built(0, trail) -> trail
        built(Succ(left), trail) -> built(left, Step(left, trail))

        total : (Trail, Nat) -> Nat
        total(Start, sum) -> sum
        total(Step(n, rest), sum) -> total(rest, sum + n)

        main!(host) -> (
          args = host.args!()
          n = args.size()
          host.println!("${total(built(n + 9, Start), 0)}")
          host.exit!(0)
        )
        "#,
    );
    let layout = layout(&package, "x86_64-linux", "Trail");
    assert!(layout.starts_with("three words"), "{layout}");
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!((status, stdout.trim()), (Some(0), "45"));
}

/// `added` and `weight` walk the trail and call themselves outside tail
/// position, and the trail is also extended while in use.
///
/// A chain would need stack for every step, but both functions can walk a
/// buffer in a loop.
const WAITING: &str = r#"
        import faun {Succ}

        Trail : [Start, Step(Nat, Trail)]

        added : (Trail, Nat) -> Trail
        added(Start, n) -> Step(n, Start)
        added(Step(m, rest), n) -> Step(m, added(rest, n))

        counted : (Nat, Trail) -> Trail
        counted(0, trail) -> trail
        counted(Succ(left), trail) -> counted(left, Step(left % 7, trail))

        weight : Trail -> Nat
        weight(Start) -> 0
        weight(Step(n, rest)) -> n + weight(rest)

        main!(host) -> (
          args = host.args!()
          n = args.get(1).try_map(Nat.from_utf8).ok_or(10)
          trail = counted(n, Start)
          one = Step(1, trail)
          two = Step(2, trail)
          host.println!("${weight(added(one, 5))} ${weight(two)}")
          host.exit!(0)
        )
        "#;

#[test]
fn a_type_walked_outside_tail_position_stays_a_buffer_and_runs_deep() {
    let package = Package::new("chains-waiting", WAITING);
    let layout = layout(&package, "x86_64-linux", "Trail");
    assert!(layout.starts_with("three words"), "{layout}");
    let weight = |n: u64| (0..n).map(|left| left % 7).sum::<u64>();
    for (target, n) in [("x86_64-linux", 1_000_000), ("wasm32-wasi", 300_000)] {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(
            &["run", "--target", target],
            &package.entry(),
            &[&n.to_string()],
            b"",
        );
        let expected = format!("{} {}", weight(n) + 6, weight(n) + 2);
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected.as_str()),
            "{target}: {stderr}"
        );
    }
}

/// A list of 1000000007 numbers can't exist on a 16-bit machine, so `Both` is
/// never built there. The remaining constructors' tags fit in an address, but
/// the tag of `Both` is too large.
///
/// Code that matches on `Both` must still compile.
const PAST_THE_ADDRESS: &str = r#"
Tree : [Leaf(Nat), Left(Tree), Right(Nat), Named(Tree, Str), Both(Tree, Nat, Tree, Nat)]

depth : Tree -> Nat
depth(Leaf(_)) -> 0
depth(Left(_)) -> 1
depth(Right(_)) -> 2
depth(Named(_, _)) -> 3
depth(Both(left, _, _, _)) -> depth(left)

main!(host) -> (
  n = Nat.from_utf8(host.args!().get(1).ok_or([])).ok_or(7)
  tree = (n is (
    1000000007 then Both(Leaf(0), 0, Leaf(0), List.range(n).size())
    _ then Leaf(0)
  ))
  host.println!("${depth(tree)}")
  host.exit!(0)
)
"#;

#[test]
fn a_tag_no_cell_has_can_be_too_large_for_an_address() {
    let package = Package::new("tag-past-the-address", PAST_THE_ADDRESS);
    for target in MACHINES {
        let Ran { stdout, stderr, .. } =
            faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(stdout, "0\n", "{target}: {stderr}");
    }
}
