//! Tests of the arithmetic a program is left with, read from `faun emit
//! target`: which operations call the routines for naturals of any size.
//!
//! A case is one test: a small program, the function to read, and the
//! operations it must or must not contain.

mod support;

use support::emitted::{Emitted, Stage};

/// `cells` splits each position of a list by a `width` nothing bounds.
fn split_by_width(split: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
        cells : (List(U8), Nat, Nat, Nat) -> Nat
        cells(image, width, at, sum) ->
          if at >= image.len() then sum
          else cells(image, width, at + 1, {split})

        main!(host) -> (
          width = Nat.from_str(host.args.get(1).ok_or(\"\")).ok_or(3)
          image = List.range(host.args.len() + 40).map(|n| U8.wrap(n))
          host.exit!(U8.wrap(cells(image, width, 0, 0) + cells(image, width + 1, 1, 0)))
        )
        "
        ),
    )
}

/// The position is below the list's length, so neither result is more.
#[test]
fn bounded_number_is_divided_by_a_natural_as_a_machine_number() {
    let emitted = split_by_width("(sum + at % width * 3 + at / width) % 251");
    let cells = emitted.function("cells");
    assert_eq!(cells.count("call nat.div"), 0, "{cells:?}");
    assert_eq!(cells.count("call nat.mod"), 0, "{cells:?}");
    assert_eq!(cells.count(" = Div "), 1, "{cells:?}");
}

/// Nothing bounds `width * width * width`, the number divided.
#[test]
fn natural_is_divided_by_a_natural_as_naturals() {
    let emitted = split_by_width("(sum + width * width * width / (width + at)) % 251");
    let cells = emitted.function("cells");
    assert_eq!(cells.count("call nat.div"), 1, "{cells:?}");
}
