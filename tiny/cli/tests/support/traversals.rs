//! A program that defines `map` or `fold` itself gets the same code as one that
//! calls the library, whether or not its definitions have signatures.
use crate::{Check, Folder};
use libtest_mimic::Trial;
use std::fs;

const DEFINITIONS: &str = "change : (List(a), a -> b) -> List(b)
change([], _) -> []
change([x, *xs], g) -> [g(x), *change(xs, g)]
retain : (List(a), a -> Bool) -> List(a)
retain([], _) -> []
retain([x, *xs], p) if p(x) then [x, *retain(xs, p)] else retain(xs, p)
reduce : (List(a), b, (b, a) -> b) -> b
reduce([], initial, _) -> initial
reduce([x, *xs], s, g) -> reduce(xs, g(s, x), g)
";

const HELPERS: &str = "inc(x) -> x + 1
odd(x) -> x % 2 != 0
plus(a, b) -> a + b
values(x) -> [x, x + 1]
scale(i) -> i * 3
test(v) -> v % 3 != 0
step(total, value) -> 3 * total + value
";

/// A call to the program's own functions, and the same with the library's.
const PAIRS: &[(&str, &str)] = &[
    ("change(xs, |i| i + n).sum()", "xs.map(|i| i + n).sum()"),
    (
        "retain(xs, |v| (v + n) % 3 != 0).sum()",
        "xs.keep_if(|v| (v + n) % 3 != 0).sum()",
    ),
    ("change(xs, test).count(|x| x)", "xs.map(test).count(|x| x)"),
    (
        "reduce(xs, n, |t, v| 3 * t + v + n)",
        "xs.fold(n, |t, v| 3 * t + v + n)",
    ),
    (
        "retain(change(xs, |i| i + n), test).sum()",
        "xs.map(|i| i + n).keep_if(test).sum()",
    ),
    (
        "retain(xs, test).map(scale).sum()",
        "xs.keep_if(test).map(scale).sum()",
    ),
    (
        "reduce(retain(change(xs, scale), test), n, step)",
        "xs.map(scale).keep_if(test).fold(n, step)",
    ),
    (
        "2 * retain(change(xs, scale), test).sum() + 3",
        "2 * xs.map(scale).keep_if(test).sum() + 3",
    ),
    (
        "retain(xs.map(scale), test).sum()",
        "xs.map(scale).keep_if(test).sum()",
    ),
    (
        "change(retain(change(xs, scale), test), |i| i + n).sum()",
        "xs.map(scale).keep_if(test).map(|i| i + n).sum()",
    ),
    (
        "change(xs, |i| change(xs, |j| i + j).sum()).sum()",
        "xs.map(|i| xs.map(|j| i + j).sum()).sum()",
    ),
    ("reduce([], n, step)", "[].fold(n, step)"),
    ("change(values(n), inc).sum()", "values(n).map(inc).sum()"),
    (
        "reduce(retain(xs, odd), n, plus)",
        "xs.keep_if(odd).fold(n, plus)",
    ),
    (
        "retain(change(xs, scale).reverse(), test).sum()",
        "xs.map(scale).reverse().keep_if(test).sum()",
    ),
];

pub(crate) fn trials() -> Vec<Trial> {
    let one = |&(own, library)| Trial::test(format!("same_code/{own}"), move || same(own, library));
    PAIRS.iter().map(one).collect()
}

fn same(own: &str, library: &str) -> Check {
    let inferred: String = DEFINITIONS
        .split_inclusive('\n')
        .filter(|line| !line.contains(" : "))
        .collect();
    let expected = code("", library)?;
    for definitions in [DEFINITIONS, &inferred] {
        assert!(code(definitions, own)? == expected, "{definitions}");
    }
    Ok(())
}

fn code(definitions: &str, value: &str) -> Check<Vec<u8>> {
    let text = format!(
        "{definitions}{HELPERS}main!(host) -> host.run!(|{{args}}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  xs = List.range(n)
  value = {value}
  \"${{value}}\"
))"
    );
    let folder = Folder::new();
    Ok(fs::read(folder.build(&text)?)?)
}
