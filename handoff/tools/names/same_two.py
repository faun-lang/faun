"""same_two.py FAUN_A,FAUN_B OLDROOT NEWROOT FILES(relative)...: build OLDROOT's files with A and NEWROOT's with B for three targets, and compare."""
import sys, subprocess, tempfile, hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
fauns, old, new, *files = sys.argv[1:]; fauns = fauns.split(','); files = sorted(set(files))
def one(job):
    f, target, d = job; r = []
    for side, root, faun in (("a", old, fauns[0]), ("b", new, fauns[-1])):
        p = Path(root) / f; out = Path(d) / f"{side}{target}{f.replace('/', '_')}"
        c = subprocess.run([faun, "build", "--target", target, p.name, "-o", out], cwd=p.parent, capture_output=True, text=True)
        if c.returncode: r.append(("failed", c.stderr)); continue
        out = next(out.parent.glob(out.name + "*"), None)
        if out is None: r.append(("failed", c.stdout + c.stderr)); continue
        r.append(("ok", hashlib.sha256(out.read_bytes()).hexdigest())); out.unlink()
    return f, target, r
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as d, ThreadPoolExecutor(2) as pool:
    jobs = [(f, t, d) for f in files for t in ("x86_64-linux", "wasm32-wasi", "mos6502-sim65")]; same = failed = 0
    for f, t, (a, b) in pool.map(one, jobs):
        if a[0] != b[0]: print("ONLY ONE BUILDS", f, t, (a[1] + b[1])[:600])
        elif a[0] == "failed": failed += 1; print("both fail", f, t, b[1].split("\n")[0][:150])
        elif a[1] == b[1]: same += 1
        else: print("DIFFERENT", f, t)
    print(f"{same} of {len(jobs)} identical, {failed} built by neither")
