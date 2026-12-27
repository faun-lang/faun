"""A traversal written in a program should compile like its library equivalent."""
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

library = main
for local, method, arg in [
    ("change", "map", "xs"), ("combine", "map2", "xs"), ("retain", "keep_if", "ys"),
    ("run", "map_with_state", "sums"), ("find", "any", "seq"),
    ("scan", "running_fold", "pairs"), ("reduce", "fold", "sums"),
    ("length", "size", "sums"), ("vacant", "is_empty", "sums"),
]:
    library = library.replace(f"{local}({arg}, ", f"{arg}.{method}(")
    library = library.replace(f"{local}({arg})", f"{arg}.{method}()")

stock, tiny = sys.argv[1:]
with TemporaryDirectory() as folder:
    root = Path(folder) / "main.fn"
    root.write_text(functions + main)
    baseline = root.with_name("stock")
    run([stock, "build", root, "-o", baseline], check=True)
    for mode in ("ssa", "demand"):
        for name, text in [("user", functions + main), ("library", library)]:
            root.write_text(text)
            image = root.with_name(mode + name)
            run([tiny, mode, root, "-o", image], check=True)
        assert root.with_name(mode + "user").read_bytes() == image.read_bytes()
        for n in (0, 1, 2, 3, 7, 11, 25):
            assert output(image, n) == output(baseline, n), (mode, n)
        for old, new in [
            ("1 + length(more)", "2 + length(more)"),
            ("-> False", "-> True"),
            ("[g(x),", "[g(g(x)),"),
            ("g(x, y)", "g(y, x)"),
            ("else retain(xs, p)", "else []"),
            ("g(s, x), g", "g(x, s), g"),
            ("p(x) | find", "p(x) & find"),
            ("last, [v, *vs]", "next, [v, *vs]"),
            ("scan(xs, step, g)", "scan(xs, s, g)"),
            ("List(a) -> Nat", "List(a) -> Bool"),
        ]:
            assert old in functions
            root.write_text(functions.replace(old, new) + main)
            rejected = root.with_name("rejected")
            p = run([tiny, mode, root, "-o", rejected], capture_output=True)
            assert p.returncode == 1 and not rejected.exists() and b"panicked" not in p.stderr, old

print("nine list traversals match stock output and produce identical code to library calls")
