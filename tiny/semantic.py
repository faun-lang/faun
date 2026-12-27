"""Compare the production parser + tiny semantic pass with stock Faun on Linux."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

stock, tiny = sys.argv[1:]
here = Path(__file__).parent
modes = ("front-ssa", "front-stream", "demand")


def check(source, folder, cases):
    executables = []
    for mode in ("build", *modes):
        image = folder / mode
        compiler = stock if mode == "build" else tiny
        p = run([compiler, mode, source, "-o", image], capture_output=True,
                env=dict(os.environ, TINY_TIME="1", FAUN_CACHE=str(folder / "cache")))
        assert p.returncode == 0, (source, mode, p.stderr)
        if mode in modes and source.name == "main.fn":
            # main!, score, increment, double, two identities, two apply instances.
            assert int(p.stderr.split()[-1]) == 8, p.stderr
        executables.append(image)
    for count in cases:
        outputs = [run([exe] + ["x"] * count, capture_output=True, timeout=5)
                   for exe in executables]
        assert outputs[0].returncode >= 0
        assert len({(p.returncode, p.stdout, p.stderr) for p in outputs}) == 1, (source, outputs)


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
        for mode in modes:
            out = folder / "invalid"
            p = run([tiny, mode, source, "-o", out], capture_output=True)
            assert p.returncode == 1 and not out.exists() and b"panicked" not in p.stderr, (call, p)
    print("import, callback, arity and type errors ok")

# A failed check after a callee was emitted must leave no partial executable.
with TemporaryDirectory() as work:
    folder = Path(work)
    source = folder / "late.fn"
    source.write_text("twice(x) -> x * 2\nmain!(h) -> h.exit!(U8.wrap(twice(1) + False))\n")
    image = folder / "late"
    for mode in modes:
        p = run([tiny, mode, source, "-o", image], capture_output=True)
        assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p

    for invalid in ("f() -> 1 main!(h) -> h.exit!(U8.wrap(f()))",
                    "unused(x) -> x + main!(h) -> h.exit!(1)",
                    "main!(h) -> h.exit!(U8.wrap(f(1))) f(x) -> True"):
        source.write_text(invalid)
        errors = []
        for mode in ("front-stream", "demand"):
            p = run([tiny, mode, source, "-o", image], capture_output=True)
            assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr
            errors.append(p.stderr)
        assert errors[0] == errors[1]

with TemporaryDirectory() as work:
    folder = Path(work)
    source = folder / "contract.fn"
    (folder / "lib.fn").write_text("export {inc}\ninc : Nat -> Nat\ninc(n) -> n + 1\n")
    source.write_text("import lib {inc}\nmain!(h) -> h.exit!(U8.wrap(inc(h.args!().size())))\n")
    check(source, folder, [0, 2, 5])
    for decl in ["inc : Bool -> Nat", "inc : Nat -> Bool", "inc : (Nat, Nat) -> Nat",
                 "bad : Nat -> Nat", "inc : Missing -> Nat"]:
        (folder / "lib.fn").write_text(f"export {{inc}}\n{decl}\ninc(n) -> n + 1\n")
        for mode in modes:
            image = folder / "invalid"
            p = run([tiny, mode, source, "-o", image], capture_output=True)
            assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
    print("imported signatures ok")

# A declared result lets the caller finish first. An error in a delayed
# callee must still prevent publication of an executable.
with TemporaryDirectory() as work:
    root = Path(work)
    source = root / "deep.fn"
    n = 1024
    calls = "".join(f"f{i} : Nat -> Nat\nf{i}(x) -> f{i+1}(x + 1)\n" for i in range(n))
    calls += f"main!(h) -> h.exit!(U8.wrap(f0(h.args!().size())))\nf{n} : Nat -> Nat\n"
    for bad in (False, True):
        source.write_text(calls + f"f{n}(x) -> " + ("True" if bad else "x + 7") + "\n")
        for mode in modes:
            image = root / (mode + str(bad))
            p = run([tiny, mode, source, "-o", image], capture_output=True)
            if bad:
                assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
            else:
                assert p.returncode == 0 and run([image]).returncode == (n + 8) % 256, p
    print("deep typed calls and late rejection ok")
