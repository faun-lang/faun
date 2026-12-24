#!/usr/bin/env python3
"""grew.py OLD NEW: build the evals, the examples and the benchmarks for three targets; list each image whose size changed."""
import sys, subprocess, tempfile, hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
old, new = (str(Path(p).resolve()) for p in sys.argv[1:3])
R=Path(__import__("os").environ["FAUN_CHECKOUT"])
sources = sorted(R.glob("eval/*/*.fn")) + sorted(R.glob("examples/**/*.fn")) + sorted(R.glob("**/written/*.fn")) + sorted((Path(__import__("os").environ["BENCHMARKS"])/"programs").glob("*/main.fn"))
def image(faun, source, target, d, which):
    d = tempfile.mkdtemp(dir=d)
    out = Path(d) / f"{which}-{target}-{abs(hash(source))}"
    r = subprocess.run([faun, "build", "--target", target, source.name, "-o", out], cwd=source.parent, capture_output=True)
    if r.returncode: return None
    out = next(out.parent.glob(out.name + "*"), None)
    if out is None: return None
    data = out.read_bytes(); out.unlink(); return hashlib.sha256(data).hexdigest(), len(data)
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as d, ThreadPoolExecutor(2) as pool:
    jobs = [(s, t) for s in sources for t in ("x86_64-linux", "wasm32-wasi", "mos6502-sim65")]
    same = failed = 0; up=[]; down=[]
    for (s,t),(a,b) in zip(jobs, pool.map(lambda j: (image(old,*j,d,"a"), image(new,*j,d,"b")), jobs)):
        if a is None or b is None:
            if (a is None) != (b is None): print("ONE FAILED", s, t, a, b)
            else: failed += 1
            continue
        if a==b: same += 1; continue
        (up if b[1]>a[1] else down).append((b[1]-a[1], a[1], b[1], t, f"{s.parent.name}/{s.name}"))
    print(f"{len(jobs)} images: {same} identical, {failed} built by neither, {len(up)} larger, {len(down)} smaller or the same size")
    for r in sorted(up, reverse=True)+sorted(down): print(*r)
