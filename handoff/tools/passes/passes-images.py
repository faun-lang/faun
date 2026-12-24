#!/usr/bin/env python3
"""images.py OLD NEW: build eval/ and the benchmarks with both compilers for three targets; say which images differ.
A refactor must leave every image identical."""
import sys, subprocess, tempfile, hashlib, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
old, new = (str(Path(p).resolve()) for p in sys.argv[1:3])
sources = sorted(Path("/home/user/faun/eval").glob("*/*.fn")) + sorted(Path("/home/user/benchmarks/programs").glob("*/main.fn"))
def one(job):
    source, target, d = job
    def image(which, faun):
        out = Path(d) / f"{which}-{target}-{abs(hash(source))}"
        r = subprocess.run([faun, "build", "--target", target, source.name, "-o", out], cwd=source.parent, capture_output=True)
        if r.returncode: return "failed", 0
        out = next(out.parent.glob(out.name + "*")); data = out.read_bytes(); out.unlink(); return hashlib.sha256(data).hexdigest(), len(data)
    return source, target, image("a", old), image("b", new)
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as d, ThreadPoolExecutor(2) as pool:
    jobs = [(s, t, d) for s in sources for t in ("x86_64-linux", "wasm32-wasi", "mos6502-sim65")]
    same = 0; sizes = {}
    for source, target, (ha, na), (hb, nb) in pool.map(one, jobs):
        if ha == hb: same += 1; continue
        a, b, n = sizes.get(target, (0, 0, 0)); sizes[target] = (a + na, b + nb, n + 1)
        if "failed" in (ha, hb): print(f"FAILED {source.parent.name}/{source.name} {target}: old {na} new {nb}")
    print(f"{same} of {len(jobs)} identical")
    for t, (a, b, n) in sizes.items(): print(f"{t}: {n} differ, {a} -> {b} bytes ({b/a-1:+.2%})" if a else t)
