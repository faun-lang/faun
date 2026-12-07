//! Tests that a list of counted elements grown an element at a time keeps
//! each element's claim exactly once: a claim counted twice would leave its
//! natural allocated, and the 6502's heap would fill; one given up twice
//! would free a natural still read, and the sums would differ.

mod support;

use support::{MACHINES, Package, Ran, faun};

const BIG: u128 = 1 << 70;
const MODULUS: u128 = 1_000_003;
const ROUNDS: u128 = 120;
const LENGTH: u128 = 40;

/// Each element is too large to be held in a word, so it is an allocation.
fn expected(argc: u128) -> u128 {
    let mut sum = 0;
    for round in (1..=ROUNDS).rev() {
        let first = BIG * argc + round;
        let appended: u128 = (0..LENGTH).map(|at| first + at).sum();
        let pushed: u128 = (0..LENGTH).map(|at| first + 2 * at).sum();
        // A front of the appended list, grown again after its rest is dropped.
        let regrown: u128 = (0..10).map(|at| first + at).sum::<u128>() + first;
        sum = (sum + appended + pushed + regrown) % MODULUS;
    }
    sum
}

#[test]
fn grown_lists_keep_each_claim_once() {
    let package = Package::new(
        "grown-lists",
        r"
        import std {Succ}

        appended : (Nat, Nat, List(Nat)) -> List(Nat)
        appended(0, _, built) -> built
        appended(Succ(left), next, built) -> appended(left, next + 1, built.append(next))

        pushed : (Nat, Nat, List(Nat)) -> List(Nat)
        pushed(0, _, built) -> built
        pushed(Succ(left), next, built) -> pushed(left, next + 2, [next, *built])

        total : List(Nat) -> Nat
        total(list) -> list.fold(0, |sum, each| sum + each)

        rounds : (Nat, Nat, Nat) -> Nat
        rounds(0, _, sum) -> sum
        rounds(Succ(left), big, sum) -> (
          first = big + left + 1
          grown = appended(40, first, [])
          regrown = grown.take(10).append(first)
          rounds(left, big, (sum + total(grown) + total(pushed(40, first, [])) + total(regrown)) % 1000003)
        )

        main!(host) -> (
          printed = host.println!(rounds(120, 1180591620717411303424 * host.args.len(), 0).to_str())
          host.exit!(0)
        )
        ",
    );
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected(1).to_string().as_str()),
            "{target}: {stderr}"
        );
    }
}
