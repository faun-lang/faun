#!/usr/bin/env python3
"""images.py FAUN A B...: build every program with FAUN under each setting (- for none, else a variable to set, or @PATH another compiler) and say which images differ from the first."""
import sys, subprocess, tempfile, hashlib, os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
S = Path("/tmp/claude-0/s/021592350813/scratchpad")
faun, *sets = sys.argv[1:]
tree = Path(os.environ.get("TREE", S/"wt/merge"))
files = [*tree.glob("eval/**/*.fn"), *tree.glob("examples/**/*.fn"), *tree.glob("src/cli/tests/found/*.fn"), *(S/"wt/merge-bench/programs").glob("*/main.fn")]
sources = sorted(f for f in files if "\nmain!" in "\n" + f.read_text())
targets = os.environ.get("TARGETS", "x86_64-linux wasm32-wasi mos6502-sim65").split()
def one(job):
    i, source, target, d = job; got = []
    for n, s in enumerate(sets):
        env = dict(os.environ); exe = faun
        if s.startswith("@"): exe = s[1:]
        elif s != "-": env[s] = "1"
        out = Path(d)/f"{i}-{n}-{target}"
        r = subprocess.run([exe, "build", "--target", target, source.name, "-o", out], cwd=source.parent, capture_output=True, env=env)
        made = list(out.parent.glob(out.name + "*"))
        if r.returncode or not made: got.append(("failed " + r.stderr.decode()[:80].replace("\n", " "), 0)); continue
        data = made[0].read_bytes(); made[0].unlink(); got.append((hashlib.sha256(data).hexdigest(), len(data)))
    return source, target, got
with tempfile.TemporaryDirectory(dir=S/"merge") as d, ThreadPoolExecutor(2) as pool:
    jobs = [(i, s, t, d) for i, s in enumerate(sources) for t in targets]
    same = [0]*len(sets); failed = 0
    for source, target, got in pool.map(one, jobs):
        base = got[0]
        if all(g[0].startswith("failed") for g in got): failed += 1; continue
        for n, g in enumerate(got):
            if g == base: same[n] += 1
            else: print(sets[n], source.relative_to(S), target, base[1], g[1], g[0] if g[0].startswith("failed") else "", flush=True)
    print(len(jobs), "builds,", failed, "fail everywhere; same as the first:", dict(zip(sets, same)))
