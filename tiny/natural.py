"""Compare a renamed successor type with stock and reject almost-matching recurrences."""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from lists import output, source

stock, tiny = sys.argv[1:]
text = Path(__file__).with_name("natural").joinpath("main.fn").read_text()
with TemporaryDirectory() as folder:
    root = Path(folder) / "main.fn"
    root.write_text(text)
    baseline = root.with_name("stock")
    run([stock, "build", root, "-o", baseline], check=True)
    for mode in ("ssa", "demand"):
        def compile_source(source, name):
            root.write_text(source)
            image = root.with_name(name)
            p = run([tiny, mode, root, "-o", image], capture_output=True)
            if name == "reject":
                assert p.returncode == 1 and b"panicked" not in p.stderr and not image.exists(), p
            else:
                p.check_returncode()
            return image

        image = compile_source(text, mode)
        for n in (0, 1, 2, 3, 12, 71):
            assert output(image, n) == output(baseline, n)
        renamed = text.replace("None", "Zero").replace("More", "Succ")
        assert compile_source(renamed, mode + "-renamed").read_bytes() == image.read_bytes()
        definitions = text.split("main!(")[0]
        custom = definitions + source('''x = Tally.of_nat(n)
  y = More(More(None))
  "${x.combine(y).amount()} ${(x * y + y).amount()} ${x.repeat(3, |v| v + 5)}"''')
        plain = source('''x = n
  y = 0 + 1 + 1
  "${x + y} ${x * y + y} ${x.times(3, |v| v + 5)}"''')
        a = compile_source(custom, mode + "-custom")
        b = compile_source(plain, mode + "-plain")
        assert a.read_bytes() == b.read_bytes()
        for before, after in [
            ("More(combine(x, y))", "More(combine(y, x))"),
            ("-> More(x + y)", "-> More(x + x)"),
            ("-> y + x * y", "-> x + x * y"),
            ("-> x - y", "-> y - x"),
            ("-> 1 + amount(x)", "-> 2 + amount(x)"),
            ("amount : Tally -> Nat", "amount : Tally -> Bool"),
            ("n.times(None", "n.times(More(None)"),
            ("repeat(x, f(value), f)", "repeat(x, value, f)"),
        ]:
            assert before in text
            compile_source(text.replace(before, after), "reject")
print("renamed naturals and modified recurrences checked")
