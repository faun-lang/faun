"""Compare list traversals written in a program, and changed versions of them, with stock."""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from lists import output, source

functions = """length : List(a) -> Nat
length([]) -> 0
length([_, *more]) -> 1 + length(more)

vacant([]) -> True
vacant([_, *]) -> False

change : (List(a), a -> b) -> List(b)
change([], _) -> []
change([x, *xs], g) -> [g(x), *change(xs, g)]

combine([x, *xs], [y, *ys], g) -> [g(x, y), *combine(xs, ys, g)]
combine(_, _, _) -> []

retain : (List(a), a -> Bool) -> List(a)
retain([], _) -> []
retain([x, *xs], p) if p(x) then [x, *retain(xs, p)] else retain(xs, p)

reduce : (List(a), b, (b, a) -> b) -> b
reduce([], initial, _) -> initial
reduce([x, *xs], s, g) -> reduce(xs, g(s, x), g)

find([], _) -> False
find([x, *xs], p) -> p(x) | find(xs, p)

run([], init, _) -> (init, [])
run([x, *xs], s, g) -> (
  (next, v) = g(s, x)
  (last, vs) = run(xs, next, g)
  (last, [v, *vs])
)

scan([], _, _) -> []
scan([x, *xs], s, g) -> (
  step = g(s, x)
  [step, *scan(xs, step, g)]
)
"""

main = source('''xs = List.range(n)
  ys = change(xs, |x| x + n)
  zs = retain(ys, |x| x % 3 != 0)
  pairs = combine(xs, zs, |x, y| x + 2 * y)
  sums = scan(pairs, 1, |s, x| s + x)
  (last, seq) = run(sums, 0, |a, b| (a + b, a + 1))
  found = find(seq, |x| x > 10)
  value = reduce(sums, 2, |s, x| 2 * s + x)
  empty = if vacant(sums) then 1 else 0
  "${length(sums)} ${value} ${empty} ${last} ${found.to_nat()}"''')

stock, tiny = sys.argv[1:]
inputs = (0, 1, 2, 3, 7, 11, 25)
with TemporaryDirectory() as folder:
    root = Path(folder) / "main.fn"
    image = root.with_name("tiny")
    baseline = root.with_name("stock")

    def compare(text, valid=True):
        root.write_text(text)
        result = run([stock, "build", root, "-o", baseline], capture_output=True)
        assert (result.returncode == 0) == valid, (text, result.stderr)
        if valid:
            expected = [output(baseline, n) for n in inputs]
            baseline.unlink()
        result = run([tiny, "demand", root, "-o", image], capture_output=True)
        if not valid:
            assert result.returncode == 1 and not image.exists() and b"panicked" not in result.stderr, text
            return
        assert result.returncode == 0, (text, result.stderr)
        assert [output(image, n) for n in inputs] == expected, text
        code = image.read_bytes()
        image.unlink()
        return code

    # A user traversal should generate exactly the library loop, including fusion.
    inferred = "\n".join(line for line in functions.split("\n") if " : " not in line)

    def same_loop(local, library, result="value"):
        def program(expr):
            helpers = "inc(x) -> x + 1\nodd(x) -> x % 2 != 0\nplus(a, b) -> a + b\nvalues(x) -> [x, x + 1]\n"
            return helpers + source(f'xs = List.range(n)\n  value = {expr}\n  "${{{result}}}"')

        expected = compare(program(library))
        for mode, definitions in (("generic", functions), ("inferred", inferred)):
            actual = compare(definitions + program(local))
            assert actual == expected, (mode, local, library)

    f = "|i| i + n"
    test = "|v| (v + n) % 3 != 0"
    step = "n, |total, value| 3 * total + value + n"
    mapped, mapped_call = f"change(xs, {f})", f"xs.map({f})"
    kept, kept_call = f"retain(xs, {test})", f"xs.keep_if({test})"
    nested, chain = f"retain({mapped}, {test})", f"{mapped_call}.keep_if({test})"
    same_loop(mapped, mapped_call, "value.sum()")
    same_loop(kept, kept_call, "value.sum()")
    same_loop(f"change(xs, {test})", f"xs.map({test})", "value.count(|x| x)")
    same_loop(f"reduce(xs, {step})", f"xs.fold({step})")
    same_loop(f"{mapped}.sum()", f"{mapped_call}.sum()")
    same_loop(f"{kept}.sum()", f"{kept_call}.sum()")
    same_loop(f"{nested}.sum()", f"{chain}.sum()")
    same_loop(f"{kept}.map({f}).sum()", f"{kept_call}.map({f}).sum()")
    same_loop(f"reduce({nested}, {step})", f"{chain}.fold({step})")

    same_loop(f"2 * {nested}.sum() + 3", f"2 * {chain}.sum() + 3")
    same_loop(f"retain({mapped_call}, {test}).sum()", f"{chain}.sum()")
    same_loop(f"change({nested}, {f}).sum()", f"{chain}.map({f}).sum()")
    same_loop("change(xs, |i| change(xs, |j| i + j).sum()).sum()",
              "xs.map(|i| xs.map(|j| i + j).sum()).sum()")

    same_loop(f"reduce([], {step})", f"[].fold({step})")
    same_loop("change(values(n), inc).sum()", "values(n).map(inc).sum()")
    same_loop("reduce(retain(xs, odd), n, plus)", "xs.keep_if(odd).fold(n, plus)")
    same_loop(f"retain({mapped}.reverse(), {test}).sum()", f"{mapped_call}.reverse().keep_if({test}).sum()")

    compare(functions + main)
    for old, new in [
        ("1 + length(more)", "2 + length(more)"),
        ("-> False", "-> True"),
        ("g(x, y)", "g(y, x)"),
        ("[g(x),", "[g(x), g(x),"),
        ("g(s, x), g", "s, g"),
        ("else retain(xs, p)", "else []"),
        ("p(x) | find", "p(x) & find"),
        ("last, [v, *vs]", "next, [v, *vs]"),
        ("scan(xs, step, g)", "scan(xs, s, g)"),
    ]:
        assert old in functions
        compare(functions.replace(old, new) + main)
    compare(source('''xs = [3, 5, 7].append(n).reverse().drop(1)
  "${xs.first().ok_or(0)} ${xs.size()} ${Nat.gcd(18, n)} ${n.times(1, |x| x + 2)}"'''))
    for old, new in [
        ("[g(x),", "[g(g(x)),"),
        ("g(s, x), g", "g(x, s), g"),
        ("a -> b) -> List(b)", "a -> b) -> List(Bool)"),
        ("a -> b) -> List(b)", "a -> b) -> List(a)"),
        ("a -> Bool) -> List(a)", "a -> Bool) -> List(b)"),
        ("(b, a) -> b) -> b", "(b, a) -> b) -> a"),
        ("a -> Bool) -> List(a)", "a -> Nat) -> List(a)"),
        ("(b, a) -> b", "(a, b) -> b"),
        ("List(a) -> Nat", "List(a) -> Bool"),
        ("length([]) -> 0", ""),
    ]:
        compare(functions.replace(old, new) + main, False)

print("nine traversals, identical loops, changed bodies, ordinary methods and invalid clauses checked")
