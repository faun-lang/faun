"""Compare supported programs with stock Faun on Linux x86-64."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

FULL, DIRECT, CHECKED = (Path(arg).resolve() for arg in sys.argv[1:])
ALL = (FULL, DIRECT, CHECKED)


def check(source, stdout, status, compilers=ALL):
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "main.fn"
        src.write_text(source)
        for index, exe in enumerate(compilers):
            image = src.with_name(f"test-{index}")
            subprocess.run([exe, "build", src, "-o", image], check=True, stdout=subprocess.DEVNULL)
            run = subprocess.run([image], capture_output=True, timeout=5)
            assert (run.stdout, run.stderr, run.returncode) == (stdout, b"", status), (exe, run)


def reject(source):
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "main.fn"
        src.write_text(source)
        image = src.with_name("out")
        for exe in (DIRECT, CHECKED):
            run = subprocess.run([exe, "build", src, "-o", image], capture_output=True, timeout=5)
            assert run.returncode > 0 and not image.exists(), (exe, run)


os.environ.pop("FAUN_LIBRARY", None)
os.environ.pop("FAUN_BUILD_CACHE", None)
check("main!(h) -> h.exit!(255)\n", b"", 255)
check(r'''main!(h) -> (
  h.print!("")
  h.print!("Hi, \\ \"")
  h.println!("🌱\u{1f44b}")
  _ = h.stdout.write_some!("a\0b".to_utf8())
  h.exit!(23)
)
''', 'Hi, \\ "🌱👋\na\0b'.encode(), 23)
check('main!(h) -> (\n  h.println!("")\n  h.exit!(0)\n)\n', b"\n", 0)
check('''Host : [Dummy].(
  println! : (Host, Str) => {}
  println!(_, _) -> {}
)
main!(h) -> (
  Dummy.println!("ignored")
  h.println!("real")
  h.exit!(15)
)
''', b"real\n", 15, (FULL, CHECKED))
reject("main!(h) -> h.exit!(256)\n")
reject("main!(h) -> h.exit!(\n")
reject('main!(h) -> (\n  other.println!("oops")\n  h.exit!(0)\n)\n')
reject("main!(h) -> (\n  _ = h.args!()\n  h.exit!(0)\n)\n")
print("Greeting, escape, shadowing, status and rejection checks passed")
