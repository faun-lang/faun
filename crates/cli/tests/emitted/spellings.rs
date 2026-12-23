//! Tests that the way a program is written does not decide how well it
//! compiles, read from `faun emit target`: each case is one program in
//! several spellings, which must all be compiled as the first is.

use crate::support::emitted::{Emitted, Pattern, Stage};
use faun_machine::ir::Binary;

/// A count of the bytes of a list that `step` keeps.
fn counted(step: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        kept : List(U8) -> Nat
        kept(bytes) -> bytes.fold(0, |total, byte| {step})

        main!(host) -> (
          bytes = List.range(host.args!().size() + 90).map(|n| U8.wrap(n * 7))
          host.exit!(U8.wrap(kept(bytes)))
        )
        "
        ),
    )
}

/// A list's length bounds a count whichever arm adds to it.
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

/// Doubling is not bounded by how many times it is done.
#[test]
fn a_total_one_arm_doubles_is_a_natural_of_any_size() {
    let emitted = counted("if byte > 9 then total + total else total + 1");
    assert_ne!(emitted.count(Pattern::CallPrefix("nat.add")), 0);
}

/// Splits each number of a list by a divisor and puts it back together.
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
