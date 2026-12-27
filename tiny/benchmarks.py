"""Check full syntax and native output against unchanged faun-lang/benchmarks inputs."""
import argparse
import os
import re
import tomllib
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory

from adt import MEASURE, measure, order


def execute(image, *args):
    p = run([image, *args], capture_output=True, timeout=120, check=True)
    assert not p.stderr, p
    return p.stdout


def census(compilers, roots):
    for mode, tiny in compilers.items():
        compiled = []
        with TemporaryDirectory() as work:
            for source in roots:
                name = source.parent.name
                image = Path(work) / name
                p = run([tiny, mode, source, "-o", image], capture_output=True, timeout=30)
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
                print(mode, name, error, context.replace("\n", " "))
        print(mode, f"{len(compiled)}/{len(roots)} compiled", *compiled)


def check(args, folder):
    source = folder / "main.fn"
    name = folder.name
    settings = tomllib.loads((folder / "program.toml").read_text())
    assert "input" not in settings, "stdin generator required"
    check_arg = str(settings["check"])
    expected = (folder / "expected.out").read_bytes()
    tests = [(str(i),) for i in range(16)] + [("+007",)]
    if name in ("fibonacci", "primes"):
        tests += [(), ("",), ("abc",), ("+",), ("-2",), ("12x",)]
    size = str(args.size if args.size is not None else settings["full" if args.full else "check"])
    with TemporaryDirectory() as work:
        os.environ["FAUN_CACHE"] = str(Path(work) / "cache")
        baseline = Path(work) / "stock"
        run([args.stock, "build", source, "-o", baseline], check=True)
        assert execute(baseline, check_arg) == expected
        if size != check_arg:
            tests.append((size,))
        outputs = {test: execute(baseline, *test) for test in tests}
        outputs[(check_arg,)] = expected
        for mode, tiny in args.compilers.items():
            image = Path(work) / mode
            run([tiny, mode, source, "-o", image], check=True)
            for test, output in outputs.items():
                actual = execute(image, *test)
                assert actual == output, (name, mode, test, actual, output)
            print(name, mode, len(outputs), "outputs match")
        if args.runs:
            time_program(args, source, size, outputs[(size,)])


def time_program(args, source, size, expected):
    modes = ("stock", *args.compilers)
    builds = {mode: [] for mode in modes}
    runs = {mode: [] for mode in modes}
    for trial in range(args.runs):
        for mode in order(modes, trial):
            with TemporaryDirectory() as work:
                image = Path(work) / mode
                os.environ["FAUN_CACHE"] = str(Path(work) / "cache")
                cmd = [args.stock, "build"] if mode == "stock" else [args.compilers[mode], mode]
                builds[mode].append(measure(args, [*cmd, source, "-o", image], 0, building=True)[0])
                runs[mode].append(measure(args, [image, size], 0, stdout=expected)[0])
    for mode in modes:
        print(f"{source.parent.name} {size} {mode} compile {median(builds[mode])/1e6:.3f} ms "
              f"run {median(runs[mode])/1e6:.3f} ms ({median(runs[mode])/median(runs['stock']):.2f}x)")


def check_recurrence(stock, tiny, mode):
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
            run([tiny, mode, source, "-o", image], check=True)
            for n in ("0", "2", "3", "7", "14"):
                assert execute(baseline, n) == execute(image, n), (step, n)
    print("wrapping recurrence and separate callee checked")


def check_fill(tiny, mode):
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
        run([tiny, mode, source, "-o", image], check=True)
        for n in (0, 1, 2, 4, 5, 16, 32, 255):
            assert execute(image, str(n)) == f"{len(range(1, n, 3))}\n".encode()


def check_ownership(compilers):
    with TemporaryDirectory() as work:
        source, image = Path(work) / "main.fn", Path(work) / "program"
        for expr in ("xs.set(0, True).size() + xs.size()",
                     "if make(1) == make(1) then 1 else 2"):
            source.write_text("""make(n) -> List.repeat(True, n)
main!(h) -> h.run!(|{args}| (
  xs = List.repeat(False, 3)
  "${""" + expr + """}"
))
""")
            for mode, tiny in compilers.items():
                p = run([tiny, mode, source, "-o", image], capture_output=True)
                assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
    print("shared update and forward list comparison rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("tiny", type=Path)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--programs", nargs="+", default=[
        "quicksort", "varint", "fibonacci", "primes", "blur", "iterators", "jacobi-2d", "matmul", "spectral-norm", "mandelbrot",
    ])
    parser.add_argument("--grammar", action="store_true", help="also test direct grammar emission")
    parser.add_argument("--baseline", type=Path, help="use this tiny-core for ssa and demand with --grammar")
    parser.add_argument("--census", action="store_true", help="list first errors and stop")
    parser.add_argument("--runs", type=int, default=0, help="time fresh builds and runs on one CPU")
    sizes = parser.add_mutually_exclusive_group()
    sizes.add_argument("--full", action="store_true")
    sizes.add_argument("--size", type=int, help="additional argument to check and time")
    args = parser.parse_args()
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    if args.baseline and not args.grammar:
        parser.error("--baseline requires --grammar")
    args.compilers = dict.fromkeys(("ssa", "demand"), args.baseline or args.tiny)
    if args.grammar:
        args.compilers["grammar"] = args.tiny
    programs = args.repo / "programs"
    roots = sorted(programs.glob("*/main.fn"))
    result = execute(args.tiny, "syntax", *roots)
    assert len(result.splitlines()) == len(roots) > 0
    print(len(roots), "benchmark roots parsed")
    if args.census:
        census(args.compilers, roots)
        raise SystemExit
    with TemporaryDirectory() as work:
        if args.runs:
            os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
            os.environ["TINY_JOBS"] = "1"
            args.timer = Path(work) / "timer"
            run(["cc", "-O2", "-x", "c", "-", "-o", args.timer], input=MEASURE, text=True, check=True)
        direct = "grammar" if args.grammar else "ssa"
        check_recurrence(args.stock, args.tiny, direct)
        check_ownership(args.compilers)
        check_fill(args.tiny, direct)
        for name in args.programs:
            check(args, programs / name)
