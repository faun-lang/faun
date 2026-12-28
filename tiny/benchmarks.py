"""Check full syntax and native output against unchanged faun-lang/benchmarks inputs."""
import argparse
import io
import os
import runpy
import re
import tomllib
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory

from adt import MEASURE, measure, order


PROGRAMS = """
bedcov bilateral-grid binary-trees blake3 blur camera-pipe conjugate-gradient crc32 deriv
dijkstra edit-distance expression-problem fannkuch-redux fibonacci graph histogram iterators
jacobi-2d local-laplacian lz77 mandelbrot matmul merge-sort n-body nl-means nqueens
particles primes quicksort raytrace rbtree regex-nfa run-length sha256 shortest-path
sort-shapes spectral-norm sudoku union-find varint
""".split()


def execute(image, *args, timeout=120, data=None):
    p = run([image, *args], input=data, capture_output=True, timeout=timeout, check=True)
    assert not p.stderr, p
    return p.stdout


def census(tiny, roots):
    compiled = []
    with TemporaryDirectory() as work:
        for source in roots:
            name = source.parent.name
            image = Path(work) / name
            p = run([tiny, "demand", source, "-o", image], capture_output=True, timeout=30)
            if p.returncode == 0:
                assert image.is_file()
                compiled.append(name)
                continue
            assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
            error = p.stderr.decode().strip()
            context = ""
            if match := re.search(r"at byte (\d+)", error):
                i = int(match[1])
                text = source.read_bytes()
                context = (text[max(0, i-20):i] + b"^" + text[i:i+20]).decode(errors="replace")
            print("demand", name, error, context.replace("\n", " "))
    print("demand", f"{len(compiled)}/{len(roots)} compiled", *compiled)


def check(args, folder):
    source = folder / "main.fn"
    name = folder.name
    settings = tomllib.loads((folder / "program.toml").read_text())
    generator = None
    if "input" in settings:
        generator = runpy.run_path(str(args.repo / "inputs.py"))["GENERATORS"][settings["input"]]

    def invocation(test):
        if not generator:
            return test, None
        buf = io.BytesIO()
        generator(int(test[0]), buf)
        return (), buf.getvalue()

    check_arg = str(settings["check"])
    expected = (folder / "expected.out").read_bytes()
    # These take many times longer for each larger size.
    steep = name in ("deriv", "fannkuch-redux", "nqueens")
    tests = [(str(i),) for i in range(9 if steep else 16)] + [("+007",)]
    if generator:
        tests[-1] = ("17",)
    if name in ("fibonacci", "primes"):
        tests += [(), ("",), ("abc",), ("+",), ("-2",), ("12x",)]
    size = str(args.size if args.size is not None else settings["full" if args.full else "check"])
    with TemporaryDirectory() as work:
        os.environ["FAUN_CACHE"] = str(Path(work) / "cache")
        baseline = Path(work) / "stock"
        run([args.stock, "build", source, "-o", baseline], check=True)
        image = Path(work) / "demand"
        run([args.tiny, "demand", source, "-o", image], check=True)
        samples = dict.fromkeys([*tests, (check_arg,), (size,)])
        for test in samples:
            argv, data = invocation(test)
            output = execute(baseline, *argv, data=data, timeout=args.timeout)
            if test == (check_arg,):
                assert output == expected
            actual = execute(image, *argv, data=data, timeout=args.timeout)
            assert actual == output, (name, "demand", test, actual[:256], output[:256])
            if args.runs and test == (size,):
                timed = argv, data, output
        print(name, "demand", len(samples), "outputs match")
        if args.runs:
            time_program(args, source, size, *timed)


def time_program(args, source, size, argv, data, expected):
    modes = ("stock", "demand")
    builds = {mode: [] for mode in modes}
    runs = {mode: [] for mode in modes}
    for trial in range(args.runs):
        for mode in order(modes, trial):
            with TemporaryDirectory() as work:
                image = Path(work) / mode
                os.environ["FAUN_CACHE"] = str(Path(work) / "cache")
                cmd = [args.stock, "build"] if mode == "stock" else [args.tiny, mode]
                builds[mode].append(measure(args, [*cmd, source, "-o", image], 0, building=True)[0])
                runs[mode].append(measure(args, [image, *argv], 0, stdout=expected, data=data)[0])
    for mode in modes:
        print(f"{source.parent.name} {size} {mode} compile {median(builds[mode])/1e6:.3f} ms "
              f"run {median(runs[mode])/1e6:.3f} ms ({median(runs[mode])/median(runs['stock']):.2f}x)")


def check_recurrence(stock, tiny):
    helper = "other : U64 -> U64\nother(n) -> n + 1\n"
    for prefix, step in [("", "term(n - 3) * term(n - 2) - term(n - 1)"),
                         (helper, "term(n - 1) + other(n - 2)")]:
        with TemporaryDirectory() as work:
            source = Path(work) / "main.fn"
            source.write_text(prefix + """term : U64 -> U64
term(n) if n < 3 then U64.wrap(7)
term(n) -> """ + step + """
main!(host) -> host.run!(|{args}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  "${term(U64.wrap(n))}"
))
""")
            os.environ["FAUN_CACHE"] = str(Path(work) / "cache")
            baseline, image = Path(work) / "stock", Path(work) / "tiny"
            run([stock, "build", source, "-o", baseline], check=True)
            run([tiny, "demand", source, "-o", image], check=True)
            for n in ("0", "2", "3", "7", "14"):
                assert execute(baseline, n) == execute(image, n), (step, n)
    print("wrapping recurrence and separate callee checked")


def check_fill(tiny):
    with TemporaryDirectory() as work:
        source, image = Path(work) / "main.fn", Path(work) / "program"
        source.write_text("""mark : (Nat, List(Bool), Nat) -> List(Bool)
mark(_, xs, i) if i >= xs.size() then xs
mark(step, xs, i) -> mark(step, xs.set(i, True), i + step)
main!(h) -> h.run!(|{args}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  xs = mark(3, List.repeat(False, n), 1)
  "${xs.count(|x| x)}"
))
""")
        run([tiny, "demand", source, "-o", image], check=True)
        for n in (0, 1, 2, 4, 5, 16, 32, 255):
            assert execute(image, str(n)) == f"{len(range(1, n, 3))}\n".encode()


def check_ownership(tiny):
    with TemporaryDirectory() as work:
        source, image = Path(work) / "main.fn", Path(work) / "program"
        source.write_text("""main!(h) -> h.run!(|{args}| (
  xs = List.repeat(False, 3)
  ys = xs.set(0, True)
  "${ys.count(|x| x)} ${xs.count(|x| x)}"
))
""")
        run([tiny, "demand", source, "-o", image], check=True)
        assert execute(image) == b"1 0\n"
        image.unlink()
        source.write_text("""make(n) -> List.repeat(True, n)
main!(h) -> h.run!(|{args}| if make(1) == make(1) then "1" else "2")
""")
        p = run([tiny, "demand", source, "-o", image], capture_output=True)
        assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
    print("shared update preserved and forward list comparison rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("tiny", type=Path)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--programs", nargs="+", default=PROGRAMS)
    parser.add_argument("--census", action="store_true", help="list first errors and stop")
    parser.add_argument("--runs", type=int, default=0, help="time fresh builds and runs on one CPU")
    sizes = parser.add_mutually_exclusive_group()
    sizes.add_argument("--full", action="store_true")
    sizes.add_argument("--size", type=int, help="additional argument to check and time")
    args = parser.parse_args()
    args.timeout = 360 if args.full else 120
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    programs = args.repo / "programs"
    roots = sorted(programs.glob("*/main.fn"))
    result = execute(args.tiny, "syntax", *roots)
    assert len(result.splitlines()) == len(roots) > 0
    print(len(roots), "benchmark roots parsed")
    if args.census:
        census(args.tiny, roots)
        raise SystemExit
    with TemporaryDirectory() as work:
        if args.runs:
            os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
            args.timer = Path(work) / "timer"
            run(["cc", "-O2", f"-DTIMEOUT={args.timeout}", "-x", "c", "-", "-o", args.timer],
                input=MEASURE, text=True, check=True)
        check_recurrence(args.stock, args.tiny)
        check_ownership(args.tiny)
        check_fill(args.tiny)
        for name in args.programs:
            check(args, programs / name)
