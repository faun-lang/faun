"""Compare tiny-fast with stock Faun: python3 fast.py FAUN TINY_FAST FILE..."""
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

FAUN, FAST = (Path(arg).resolve() for arg in sys.argv[1:3])


def run(command, folder):
    try:
        done = subprocess.run(
            command, cwd=folder, stdin=subprocess.DEVNULL, capture_output=True, timeout=20
        )
    except subprocess.TimeoutExpired:
        return "timeout"
    return done.returncode, done.stdout, done.stderr


def compare(source):
    """The result, after building and running the program with both."""
    source = Path(source).resolve()
    with tempfile.TemporaryDirectory() as folder:
        # Programs can print their own path, so both use the same one.
        out = Path(folder) / "out"
        if run([FAUN, "build", source, "-o", out], folder)[0] or not out.exists():
            return "not a program"
        expected = run([out], folder)
        out.unlink()
        built = run([FAST, source, out], folder)
        if built[0]:
            return "unsupported " + built[2].decode().strip()
        return "same" if run([out], folder) == expected else "DIFFERENT"


with ThreadPoolExecutor(4) as pool:
    results = list(pool.map(compare, sys.argv[3:]))
for source, result in zip(sys.argv[3:], results):
    if result not in ("same", "not a program"):
        print(source, result)
print(results.count("same"), "programs behave the same")
sys.exit("DIFFERENT" in results)
