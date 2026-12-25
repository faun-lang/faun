//! Tests functions that combine the result of their recursive call with
//! something more. They are compiled to loops and run natively.

use crate::support::{Package, Ran, faun};

/// Each recursive function, and a fold that computes the same number.
const COMBINED: &str = r#"
summed : List(Nat) -> Nat
summed([]) -> 5
summed([x, *rest]) -> x * x + summed(rest)

product : Nat -> Nat
product(0) -> 1
product(n) -> product(n - 1) * n

wrapped : List(U8) -> U8
wrapped([]) -> 7
wrapped([x, *rest]) -> wrapped(rest) + x + 3

multiplied : List(U32) -> U32
multiplied([]) -> 1
multiplied([x, *rest]) -> x * multiplied(rest)

joined : List(U64) -> U64
joined([]) -> 1
joined([x, *rest]) -> joined(rest) | x.shift_left(7)

masked : List(U16) -> U16
masked([]) -> 0xfff
masked([x, *rest]) -> masked(rest) & (x | 0xf0)

mixed : List(U64) -> U64
mixed([]) -> 0
mixed([x, *rest]) if x % 3 == 0 then mixed(rest)
mixed([x, *rest]) if x == 1000 then 12345
mixed([x, *rest]) -> mixed(rest) ^ (x * 40503)

# Not one operation, so it must stay a recursion.
polynomial : List(U64) -> U64
polynomial([]) -> 1
polynomial([x, *rest]) -> polynomial(rest) * 31 + x

split : Nat -> Nat
split(n) if n < 2 then n
split(n) -> split(n - 1) + split(n - 2)

main!(host) -> (
  args = host.args!()
  n = 300 + args.size()
  numbers = List.range(n)
  words = numbers.map(U64.wrap)
  checks = [
    summed(numbers) == numbers.fold(5, |sum, x| sum + x * x),
    product(60) == List.range(60).fold(1, |product, x| product * (x + 1)),
    wrapped(numbers.map(U8.wrap)) == numbers.fold(7, |sum, x| sum + U8.wrap(x) + 3),
    multiplied(numbers.map(|x| U32.wrap(x * 2 + 1))) == numbers.fold(1, |product, x| product * U32.wrap(x * 2 + 1)),
    joined(words) == words.fold(1, |bits, x| bits | x.shift_left(7)),
    masked(numbers.map(U16.wrap)) == numbers.fold(0xfff, |bits, x| bits & (U16.wrap(x) | 0xf0)),
    mixed(words) == words.keep_if(|x| x % 3 != 0).fold(0, |bits, x| bits ^ (x * 40503)),
    mixed([4, 6, 1000, 5]) == (12345 ^ (4 * 40503)),
    polynomial(words) == words.reverse().fold(1, |value, x| value * 31 + x),
    split(15 + args.size()) == 987,
  ]
  host.println!("${checks}")
  host.exit!(0)
)
"#;

#[test]
fn combines_as_fold_does() {
    let package = Package::new("accumulated", COMBINED);
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    assert_eq!(stdout.trim(), format!("[{}]", ["True"; 10].join(", ")));
}

#[test]
fn takes_no_stack_for_each_step() {
    let package = Package::new(
        "accumulated-deep",
        r#"
        triangle : Nat -> Nat
        triangle(0) -> 0
        triangle(n) -> n + triangle(n - 1)

        main!(host) -> (
          args = host.args!()
          host.println!("${triangle(50000000 * args.size())}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!((status, stdout.trim()), (Some(0), "1250000025000000"));
}

/// Each link holds two values, so that the chain isn't turned into a list.
/// `links` is read twice, so it is still held after the first sum.
#[test]
fn takes_no_stack_for_each_link_of_a_chain() {
    let package = Package::new(
        "accumulated-chain",
        r#"
        Links : [End, Link(Nat, Nat, Links)]

        linked : (Nat, Links) -> Links
        linked(0, links) -> links
        linked(n, links) -> linked(n - 1, Link(n, 2, links))

        summed : (Links, Nat) -> Nat
        summed(End, _) -> 0
        summed(Link(x, y, rest), by) -> x * y * by + summed(rest, by)

        main!(host) -> (
          args = host.args!()
          links = linked(3000000 * args.size(), End)
          host.println!("${summed(links, 1)} ${summed(links, 10)}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(
        (status, stdout.trim()),
        (Some(0), "9000003000000 90000030000000")
    );
}
