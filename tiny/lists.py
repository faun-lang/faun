"""Compare list loops and pair bindings with stock Faun."""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def source(body):
    return """main!(host) -> host.run!(|{args}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  """ + body + """
))
"""


def output(image, n):
    result = run([image, str(n)], timeout=5, capture_output=True, check=True)
    assert not result.stderr, result
    return result.stdout


def check(stock, tiny, body):
    with TemporaryDirectory() as folder:
        root = Path(folder) / "main.fn"
        root.write_text(source(body))
        baseline = root.with_name("stock")
        run([stock, "build", root, "-o", baseline], check=True)
        for mode in ("ssa", "demand"):
            image = root.with_name(mode)
            run([tiny, mode, root, "-o", image], check=True)
            for n in (0, 1, 2, 3, 14, 127, 1024):
                got, expected = output(image, n), output(baseline, n)
                assert got == expected, (body, mode, n, got, expected)


def reject(tiny, expr):
    with TemporaryDirectory() as folder:
        root = Path(folder) / "main.fn"
        root.write_text(source('"${' + expr + '}"'))
        for mode in ("ssa", "demand"):
            image = root.with_name(mode)
            p = run([tiny, mode, root, "-o", image], capture_output=True)
            assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p


if __name__ == "__main__":
    stock, tiny = sys.argv[1:]
    check(stock, tiny, '''(a, b) = n.times((12, 34), |(x, y)| (y, x))
  last = List.range(n).fold(42, |_, i| i)
  sum = List.range(n).fold(a, |s, i| s + i)
  "${a} ${b} ${last} ${sum}"''')
    check(stock, tiny, '''xs = List.range(n).map(|x| x + n).keep_if(|x| x % 3 != 0).map(|x| x * 2)
  ys = xs.with_index().keep_if(|(k, _)| k % 2 == 0).map(|(k, x)| k + x)
  zs = ys.map2(xs, |x, y| x + y)
  "${xs.size()} ${ys.size()} ${zs.sum()}"''')
    check(stock, tiny, '''xs = List.repeat(7, n)
  (a, b) = 5.times((xs, xs), |(prev, _)| (prev.map(|x| x + 1), prev))
  combined = 3.times(a, |row| row.with_index().map(|(i, x)| x + b.get(i).ok_or(0)))
  "${a.sum()} ${b.sum()} ${xs.sum()} ${combined.sum()}"''')
    for expr in ("List.range(n).keep_if(|x| x).size()",
                 "List.range(n).fold(0, |s, i| True)",
                 "n.times((0, 1), |(x, y)| x)",
                 "List.repeat(1, n).get(0).ok_or(True)",
                 "List.range(n).map(|(x, y)| x).size()"):
        reject(tiny, expr)
    print("list and pair checks passed")
