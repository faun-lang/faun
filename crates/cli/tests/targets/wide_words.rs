//! A number wider than a 16-bit or a 32-bit word, beside a word, is on every
//! target what it is where a word holds it: as an operand, a count, an index,
//! an argument and a result of a recursive call, loop state, a record's
//! field, a list's element and a 64-bit number, and as a count or an index
//! that is sometimes within a list and sometimes past the word.

use crate::support::{MACHINES, Package, Ran, faun};

/// A program printing what a word `w` and a number `v`, `LIMIT + w`, come
/// to, each reached a different way.
const SOURCE: &str = r#"
        import std.host {Host}

        step : (Nat, Nat, Nat) -> Nat
        step(acc, 0, w) -> acc + w
        step(acc, k, w) -> step(acc + k, k - 1, w)

        pick : (Nat, Nat, Nat) -> Nat
        pick(a, b, 0) -> a.min(b)
        pick(a, b, k) -> pick(b, a, k - 1)

        count : (Nat, Nat, Nat) -> Nat
        count(acc, w, 0) -> acc
        count(acc, w, k) -> count(if acc < w then w else acc - w, w, k - 1)

        swap : ({a: Nat, b: Nat}, Nat) -> Nat
        swap({a, b}, 0) -> a - b
        swap({a, b}, k) -> swap({a: b, b: a}, k - 1)

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(0)
          list = List.range(n + 3)
          w = list.len()
          v = LIMIT + w
          counts = list.drop(v).len() * 100 + list.take(v).len() * 10 + list.drop(v - LIMIT - 1).len()
          got = list.get(v).ok_or(7)
          sum = w + v
          over = v - w
          under = w - v
          least = v.min(w)
          most = w.max(v)
          quotient = v / w
          remainder = v % w
          stepped = step(v, n + 2, w)
          picked = pick(v, w, n + 1)
          counted = count(v, w, n + 2)
          swapped = swap({a: w, b: v}, n + 1)
          folded = list.fold(v, |acc, x| acc + x)
          listed = [w, v].get(n % 2).ok_or(0)
          wrapped = U64.wrap(v % 18446744073709551616) + U64.wrap(w)
          host.println!("${counts} ${got} ${sum} ${over} ${under} ${least} ${most} ${quotient} ${remainder}")
          host.println!("${stepped} ${picked} ${counted} ${swapped} ${folded} ${listed} ${wrapped}")
          host.exit!(0)
        )
        "#;

/// What the program prints for a list of `steps + 3` elements.
fn expected(limit: u128, steps: u128) -> String {
    let w = steps + 3;
    let v = limit + w;
    let counts = w * 10 + 1;
    let triangle = (steps + 2) * (steps + 3) / 2;
    let mut counted = v;
    for _ in 0..steps + 2 {
        counted = if counted < w { w } else { counted - w };
    }
    let (a, b) = if steps.is_multiple_of(2) {
        (v, w)
    } else {
        (w, v)
    };
    let swapped = a.saturating_sub(b);
    let folded = v + w * (w - 1) / 2;
    let listed = if steps.is_multiple_of(2) { w } else { v };
    let wrapped = (v + w) % (1 << 64);
    let first = format!(
        "{counts} 7 {} {} 0 {w} {v} {} {}",
        w + v,
        v - w,
        v / w,
        v % w
    );
    let second = format!(
        "{} {w} {counted} {swapped} {folded} {listed} {wrapped}",
        v + triangle + w
    );
    format!("{first}\n{second}")
}

/// A count and an index that are one where the list is short and past the
/// word where it is not, consumed an element at a time.
const COUNTED: &str = r#"
        import std.host {Host}

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(0)
          list = List.range(n + 3)
          k = if n > 0 then LIMIT + list.len() - 2 else 1
          dropped = list.drop(k).fold(0, |a, x| a + x + 1)
          taken = list.take(k).fold(0, |a, x| a + x + 1)
          indexed = list.get(k).ok_or(7)
          host.println!("${dropped} ${taken} ${indexed}")
          host.exit!(0)
        )
        "#;

fn counted(limit: u128, steps: u128) -> String {
    let w = steps + 3;
    let k = if steps > 0 { limit + w - 2 } else { 1 };
    let dropped: u128 = (k..w).map(|x| x + 1).sum();
    let taken: u128 = (0..k.min(w)).map(|x| x + 1).sum();
    let indexed = if k < w { k } else { 7 };
    format!("{dropped} {taken} {indexed}")
}

/// A list whose length is known to be past the word where it is built, in
/// a branch the run does not take: found by the fuzzer.
const KNOWN: &str = r#"
        import std.host {Host}

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(0)
          empty = List.repeat(List.repeat(U8.wrap(0), 0), 0)
          rows = n is (
            LIMIT then List.repeat(0, n).fold(List.range(1).map(|_| List.repeat(empty, n)).last().ok_or([]), |rows, _| rows.append(empty)).first().ok_or(empty)
            _ then empty
          )
          host.println!("${rows}")
          host.exit!(0)
        )
        "#;

const LIMITS: [u128; 5] = [
    (1 << 16) - 1,
    1 << 16,
    (1 << 32) - 1,
    1 << 32,
    (1 << 64) - 4,
];

#[test]
fn holds_wide_number_beside_word_alike_on_every_target() {
    alike_on_every_target("wide-words", SOURCE, expected);
}

#[test]
fn counts_past_the_word_alike_on_every_target() {
    alike_on_every_target("wide-counts", COUNTED, counted);
}

#[test]
fn builds_list_known_longer_than_the_word() {
    alike_on_every_target("wide-known", KNOWN, |_, _| "[]".to_owned());
}

fn alike_on_every_target(name: &str, source: &str, expected: fn(u128, u128) -> String) {
    for limit in LIMITS {
        let package = Package::new(name, &source.replace("LIMIT", &limit.to_string()));
        for steps in [0u8, 1] {
            for target in MACHINES {
                let Ran {
                    status,
                    stdout,
                    stderr,
                } = faun(
                    &["run", "--target", target],
                    &package.entry(),
                    &[&steps.to_string()],
                    b"",
                );
                assert_eq!(
                    (status, stdout.trim()),
                    (Some(0), expected(limit, steps.into()).as_str()),
                    "{target}, {limit}, {steps}: {stderr}"
                );
            }
        }
    }
}
