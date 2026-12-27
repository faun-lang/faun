"""Check full syntax and native output against unchanged faun-lang/benchmarks inputs."""
import sys
import tomllib
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def execute(image, *args):
    p = run([image, *args], capture_output=True, timeout=30, check=True)
    assert not p.stderr, p
    return p.stdout


def check(name, folder, stock, tiny, full):
    source = folder / "main.fn"
    settings = tomllib.loads((folder / "program.toml").read_text())
    with TemporaryDirectory() as work:
        baseline = Path(work) / "stock"
        run([stock, "build", source, "-o", baseline], check=True)
        check_arg = str(settings["check"])
        expected = (folder / "expected.out").read_bytes()
        assert execute(baseline, check_arg) == expected
        tests = [(), ("",), ("abc",), ("+",), ("-2",), ("+007",), ("12x",)]
        tests += [(str(i),) for i in range(16)]
        if full:
            tests.append((str(settings["full"]),))
        for mode in ("ssa", "demand"):
            image = Path(work) / mode
            run([tiny, mode, source, "-o", image], check=True)
            assert execute(image, check_arg) == expected
            for args in tests:
                assert execute(image, *args) == execute(baseline, *args), (name, mode, args)
            print(name, mode, len(tests) + 1, "outputs match")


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
            baseline, image = Path(work) / "stock", Path(work) / "tiny"
            run([stock, "build", source, "-o", baseline], check=True)
            run([tiny, "ssa", source, "-o", image], check=True)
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
        run([tiny, "ssa", source, "-o", image], check=True)
        for n in (0, 1, 2, 4, 5, 16, 32, 255):
            assert execute(image, str(n)) == f"{len(range(1, n, 3))}\n".encode()


def check_ownership(tiny):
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
            for mode in ("ssa", "demand"):
                p = run([tiny, mode, source, "-o", image], capture_output=True)
                assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p
    print("shared update and forward list comparison rejected")


if __name__ == "__main__":
    stock, tiny, repo, *options = sys.argv[1:]
    programs = Path(repo) / "programs"
    roots = sorted(programs.glob("*/main.fn"))
    result = execute(tiny, "syntax", *roots)
    assert len(result.splitlines()) == len(roots) > 0
    print(len(roots), "benchmark roots parsed")
    check_recurrence(stock, tiny)
    check_ownership(tiny)
    check_fill(tiny)
    for name in ("fibonacci", "primes"):
        check(name, programs / name, stock, tiny, "--full" in options)
