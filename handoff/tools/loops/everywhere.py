#!/usr/bin/env python3
"""everywhere.py OLD NEW: build eval, examples and std with both compilers, and count instructions (no arguments, empty input)
where the x86-64 image differs. The benchmarks are fb.py count's."""
import sys, subprocess, tempfile, re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os; R = Path(os.environ["FAUN_REPO"])  # a checkout: its eval and examples are built
fauns = [str(Path(p).resolve()) for p in sys.argv[1:3]]
sources = sorted([*R.glob("eval/probes/**/*.fn"), *R.glob("eval/workloads/**/*.fn"), *R.glob("examples/**/*.fn")])
def count(exe):
    try: r = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", exe], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120)
    except subprocess.TimeoutExpired: return None, "timeout"
    m = re.search(rb"I\s+refs:\s+([\d,]+)", r.stderr)
    return (int(m[1].replace(b",", b"")) if m else None), (r.returncode, r.stdout)
def one(s, d):
    outs = []
    for i, f in enumerate(fauns):
        o = Path(d) / f"{i}-{abs(hash(s))}"
        r = subprocess.run([f, "build", "--target", "x86_64-linux", s.name, "-o", o], cwd=s.parent, capture_output=True)
        outs.append(o if r.returncode == 0 else None)
    if not all(o and o.exists() for o in outs): return s, "failed" if [bool(o and o.exists()) for o in outs] in ([True,False],[False,True]) else "no build", None, None
    a, b = (o.read_bytes() for o in outs)
    if a == b: res = (s, "same", None, None)
    else: res = (s, "differs", count(outs[0]), count(outs[1])) + (len(b) - len(a),)
    for o in outs: o.unlink()
    return res
with tempfile.TemporaryDirectory(dir=os.environ.get("OUT", "/tmp")) as d, ThreadPoolExecutor(3) as pool:
    tally = {}; bytes_ = 0
    for r in pool.map(lambda s: one(s, d), sources):
        tally[r[1]] = tally.get(r[1], 0) + 1
        if r[1] == "failed": print("FAILED ONE WAY", r[0])
        if r[1] == "differs":
            (x, ox), (y, oy) = r[2], r[3]; bytes_ += r[4]
            print(f"{(y/x if x and y else 0):.3f} {r[0].relative_to(R)} {x} {y} {r[4]:+} bytes", "" if ox == oy else "OUTPUT DIFFERS", flush=True)
    print(tally, f"{bytes_:+} bytes")
