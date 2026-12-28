"""Compare tiny-core with stock Faun on Linux."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

stock, tiny = sys.argv[1:]
here = Path(__file__).parent


def check(source, folder, cases):
    images = []
    for mode in ("build", "demand"):
        image = folder / mode
        compiler = stock if mode == "build" else tiny
        p = run([compiler, mode, source, "-o", image], capture_output=True,
                env=dict(os.environ, TINY_TIME="1", FAUN_CACHE=str(folder / "cache")))
        assert p.returncode == 0, (source, mode, p.stderr)
        if mode == "demand" and source.name in ("main.fn", "score.fn"):
            forward = source.name == "main.fn"
            assert int(p.stderr.split()[-1]) == (7 if forward else 8), (source, mode, p.stderr)
        images.append(image)
    for count in cases:
        outputs = [run([exe] + ["x"] * count, capture_output=True, timeout=5) for exe in images]
        assert outputs[0].returncode >= 0
        assert len({(p.returncode, p.stdout, p.stderr) for p in outputs}) == 1, (source, outputs)


def reject(source):
    image = source.with_suffix(".out")
    p = run([tiny, "demand", source, "-o", image], capture_output=True, timeout=5)
    assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, (source, "demand", p)


for path in [*sorted((here / "cases").glob("*.fn")), here / "semantic/main.fn",
             *sorted((here / "stream").glob("*.fn"))]:
    if path.name == "inputs.fn":
        continue
    with TemporaryDirectory() as work:
        check(path, Path(work), [0, 1, 2, 3, 6, 10])
        print(path, "ok")

with TemporaryDirectory() as work:
    folder = Path(work)
    source = folder / "main.fn"
    (folder / "ops.fn").write_text((here / "semantic/ops.fn").read_text() + "\nprivate(x) -> x\n")
    for call in ["identity(True) + 1", "apply(add, True)", "identity(1, 2)",
                 "apply(1, 2)", "apply(unknown, 2)", "if 1 then 2 else 3",
                 "if True then 1 else False", "True | 2", "False & 3", "missing(2)",
                 "private(2)"]:
        names = "private" if call == "private(2)" else "apply, identity"
        source.write_text(f"import ops {{{names}}}\nadd(x) -> x + 1\n"
                          f"main!(h) -> h.exit!(U8.wrap({call}))\n")
        reject(source)
    for invalid in ("main!(h) -> h.exit!(U8.wrap(List.range(2).size(,)))",
                    "main!(h) -> h.exit!(U8.wrap(True))",
                    "two : Int -> (Int, Int)\ntwo(x) -> (y = x y, x)\nmain!(h) -> ((a, b) = two(3) h.exit!(U8.wrap(a+b)))",
                    "f() -> 1 main!(h) -> h.exit!(U8.wrap(f()))",
                    "unused(x) -> x + main!(h) -> h.exit!(1)",
                    "twice(x) -> x * 2 main!(h) -> h.exit!(U8.wrap(twice(1) + False))",
                    "main!(h) -> h.exit!(U8.wrap(f(1))) f(x) -> True"):
        source.write_text(invalid)
        reject(source)
    print("import, callback, arity and type errors ok")

with TemporaryDirectory() as work:
    folder = Path(work)
    source = folder / "score.fn"
    # Each module passes a different private step to the same recursive function.
    (folder / "loop.fn").write_text("""export {repeat}
repeat : (Nat -> Nat, Nat, Nat) -> Nat
repeat(f, n, x) -> if n == 0 then x else repeat(f, n - 1, f(x))
""")
    (folder / "lib.fn").write_text("""export {base}
import loop {repeat}
step(x) -> x + 1
base(n) -> repeat(step, n, 2)
""")
    program = """import loop {repeat: apply}
import lib {base}
step(x) -> x * 2
wait(n) -> if n == 0 then False else wait(n)
score(n) if n == 0 & wait(n) then 0
         if n > 0 | wait(n) then apply(step, n, base(n))
         else 1
main!(h) -> h.exit!(U8.wrap(score(h.args!().size())))
"""
    source.write_text(program)
    check(source, folder, [0, 2, 5])
    for old, new in [("repeat: apply", "repeat: step"), ("{base}", "{base, step}"),
                     ("x * 2", "x == 2"), ("step(x)", "step(x, y)")]:
        source.write_text(program.replace(old, new))
        reject(source)
    print("recursive callbacks, module scopes and short-circuit guards ok")

with TemporaryDirectory() as work:
    folder = Path(work)
    source = folder / "contract.fn"
    (folder / "lib.fn").write_text("export {inc}\ninc : Nat -> Nat\ninc(n) -> n + 1\n")
    source.write_text("import lib {inc}\nmain!(h) -> h.exit!(U8.wrap(inc(h.args!().size())))\n")
    check(source, folder, [0, 2, 5])
    for decl in ["inc : Bool -> Nat", "inc : Nat -> Bool", "inc : (Nat, Nat) -> Nat",
                 "bad : Nat -> Nat", "inc : Missing -> Nat"]:
        (folder / "lib.fn").write_text(f"export {{inc}}\n{decl}\ninc(n) -> n + 1\n")
        reject(source)
    (folder / "lib.fn").write_text("export {main!} main!(h) -> h.exit!(1)")
    source.write_text("import lib {main!} f(x) -> x")
    reject(source)
    print("imported signatures and local entry point ok")

# A delayed error must still prevent publication of an executable.
with TemporaryDirectory() as work:
    root = Path(work)
    source = root / "deep.fn"
    n = 1024
    calls = "".join(f"f{i} : Nat -> Nat\nf{i}(x) -> f{i+1}(x + 1)\n" for i in range(n))
    calls += f"main!(h) -> h.exit!(U8.wrap(f0(h.args!().size())))\nf{n} : Nat -> Nat\n"
    source.write_text(calls + f"f{n}(x) -> True\n")
    reject(source)
    source.write_text(calls + f"f{n}(x) -> x + 7\n")
    image = root / "demand"
    p = run([tiny, "demand", source, "-o", image], capture_output=True)
    assert p.returncode == 0 and run([image]).returncode == (n + 8) % 256, p
    print("deep typed calls and late rejection ok")

# An earlier ordinary call can queue an untyped callback before the map needs it.
for callback in ("twice", "|x| twice(x)"):
    with TemporaryDirectory() as work:
        source = Path(work) / "queued.fn"
        source.write_text(f"""twice(x) -> x * 2
main!(h) -> h.exit!(U8.wrap(twice(3) + List.range(h.args!().size()).map({callback}).sum()))
""")
        check(source, Path(work), [0, 1, 4, 12])

# The combiner discovers another helper after main has queued its builders.
# Fused functions must never take the helper's number.
with TemporaryDirectory() as work:
    source = Path(work) / "nested.fn"
    text = (here / "adt/irregular.fn").read_text()
    source.write_text(text.replace("mix(x, a, b) ->", "mix(x, a, b) -> helper(x, a, b)\nhelper(x, a, b) ->"))
    check(source, Path(work), [1, 4, 8, 13])
    print("queued callbacks and nested tree helpers ok")

with TemporaryDirectory() as work:
    source = Path(work) / "nested.fn"
    body = "(" * 200 + "x" + ")" * 200
    source.write_text(f"f(x) -> {body}\nmain!(h) -> h.exit!(U8.wrap(f(1)))\n")
    check(source, Path(work), [0])

with TemporaryDirectory() as work:
    source = Path(work) / "nested.fn"
    source.write_text("apply(f, x) -> f(x)\nmain!(h) -> h.exit!(U8.wrap(apply(|x| apply(|y| x + y, 2), 1)))")
    check(source, Path(work), [0])
    nested = source.read_text()
    for invalid in ("|y| (x = x + y x)", "|x| x"):
        source.write_text(nested.replace("|y| x + y", invalid))
        reject(source)

with TemporaryDirectory() as work:
    source = Path(work) / "nested-map.fn"
    source.write_text("""apply(f, x) -> f(x)
score(n) -> List.range(4).map(|x| apply(|y| apply(|z| x + y + z + n, 3), 2)).sum()
main!(h) -> h.exit!(U8.wrap(score(h.args!().size())))
""")
    check(source, Path(work), [0, 1, 5])

with TemporaryDirectory() as work:
    source = Path(work) / "forward.fn"
    source.write_text("""pass(x, f, y) -> f(x, y)
add(a, b) -> a + b
score(n) -> pass(n, add, 1) + pass(3, |x, y| n * x + y, 2)
main!(h) -> h.exit!(U8.wrap(score(h.args!().size())))
""")
    check(source, Path(work), [0, 2, 5])

with TemporaryDirectory() as work:
    source = Path(work) / "recursive.fn"
    source.write_text("""run(f, x) -> f(x)
inc(x) -> x + 2
probe : U64 -> Int
probe(x) -> if x > 0 then 2 else run(probe, 3)
main!(h) -> h.exit!(U8.wrap(run(inc, 1) + probe(0)))
""")
    check(source, Path(work), [0])

for body in ("-1.max(2)", "(-1).max(2)", "-3.add(4)", "if -4.0.sqrt() < 0.0 then 1 else 2"):
    with TemporaryDirectory() as work:
        source = Path(work) / "negate.fn"
        source.write_text(f"main!(h) -> h.exit!(U8.wrap({body}))")
        check(source, Path(work), [0])

with TemporaryDirectory() as work:
    source = Path(work) / "generic.fn"
    source.write_text("""apply : (a -> b, a) -> b
apply(f, x) -> f(x)
score(n) -> apply(|x| x + n, n) + apply(|x| if x then 2 else 3, True)
main!(h) -> h.exit!(U8.wrap(score(h.args!().size())))
""")
    check(source, Path(work), [0, 1, 3])
    # Both variables can have the same machine type at a call site.
    for body in ("x", "f(0)", "f(x) + x", "f(f(x))"):
        source.write_text(f"""apply : (a -> b, a) -> b
apply(f, x) -> {body}
main!(h) -> h.exit!(U8.wrap(apply(|x| x + 1, 7)))
""")
        reject(source)

with TemporaryDirectory() as work:
    source = Path(work) / "conditional.fn"
    source.write_text("""choose : (a, a, a -> b, Bool) -> b
choose(x, y, f, test) -> if test then f(x) else f(y)
main!(h) -> h.exit!(U8.wrap(choose(3, 7, |n| n + 1, h.args!().size() > 1)))
""")
    check(source, Path(work), [0, 1])
    valid = source.read_text()
    for name in ("x", "y"):
        source.write_text(valid.replace(f"f({name})", name))
        reject(source)

for callback in ("|v| v + 1", "|v| v + a + b"):
    with TemporaryDirectory() as work:
        source = Path(work) / "capture.fn"
        source.write_text(f"""f(n) -> n + 9
apply(g, x) -> g(x)
score(f, n) -> apply(|y| f(y) + n, 2)
main!(h) -> (
  a = h.args!().size()
  b = a + 2
  h.exit!(U8.wrap(score({callback}, 3)))
)
""")
        check(source, Path(work), [0, 1, 5])

for term in ("x + f(x)", "f(x) + y + n"):
    with TemporaryDirectory() as work:
        source = Path(work) / "recursive.fn"
        source.write_text(f"""apply(g, x) -> g(x)
f(n) -> List.range(n).map(|x| apply(|y| {term}, 3)).sum()
main!(h) -> h.exit!(U8.wrap(f(4)))
""")
        check(source, Path(work), [0])

with TemporaryDirectory() as work:
    source = Path(work) / "targets.fn"
    source.write_text("""apply(g, x) -> g(x)
score(f, n) -> apply(|y| f(y) + n, 2)
main!(h) -> (
  a = h.args!().size()
  h.exit!(U8.wrap(score(|x| x + a, 1) + score(|x| x * 2, 3)))
)
""")
    check(source, Path(work), [0, 3, 7])
