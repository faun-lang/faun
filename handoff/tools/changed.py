"""changed.py OLD NEW [MOST] : the benchmarks whose image bin/faun-OLD and bin/faun-NEW build differently, those whose run changed
most first: user instructions, and branch misses at 60 instructions each. Counts only, so it may run beside other jobs, under heavy.
The names of the MOST (12) that changed by over 0.5% are written to changed.txt, for time.sh."""
import concurrent.futures as cf, hashlib, os, subprocess, sys, tempfile
from pathlib import Path
S = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
ROOT = "/vault/repos/.worktrees/benchmarks/timing"
sys.path.insert(0, ROOT); os.chdir(ROOT)
import bench
old, new = sys.argv[1:3]
most = int(sys.argv[3]) if len(sys.argv) > 3 else 12
names = [p for p in bench.PROGRAMS if p != "binary-trees"]
def count(image, name, d, label):
    command, stdin = bench.invocation(name, "c", "full")
    with open(stdin or os.devnull, "rb") as inp, open(d / f"{label}.out", "wb") as out:
        left = subprocess.run(["timeout", "-k", "5", "60", "perf", "stat", "-x,", "-e", "instructions:u,branch-misses:u", "-o", d / f"{label}.c", image, *command[1:]],
            cwd=bench.BUILD, stdin=inp, stdout=out, stderr=subprocess.DEVNULL).returncode
    found = [int(l.split(",")[0]) for l in (d / f"{label}.c").read_text().splitlines() if ":u" in l and l[0].isdigit()] if left != 124 else []
    return found, (left, hashlib.sha256((d / f"{label}.out").read_bytes()).hexdigest())
def one(name):
    with tempfile.TemporaryDirectory() as d:
        d = Path(d); source = bench.folder_of(name) / "main.fn"
        for label, faun in (("old", old), ("new", new)):
            if subprocess.run([S / "bin" / f"faun-{faun}", "build", source, "-o", d / label], capture_output=True).returncode: return name, f"NOT BUILT by {faun}"
        if (d / "old").read_bytes() == (d / "new").read_bytes(): return name, None
        a, b = (count(d / label, name, d, label) for label in ("old", "new"))
        if len(b[0]) != 2 or len(a[0]) != 2: return name, "TOO LONG or uncounted"
        if a[1] != b[1]: return name, "DIFFERENT OUTPUT"
        cost = lambda c: c[0] + 60 * c[1]
        return name, (cost(b[0]) / cost(a[0]), b[0][0] / a[0][0], a[0][1], b[0][1])
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 8))) as pool: found = list(pool.map(one, names))
for n, r in found:
    if isinstance(r, str): print(n, r)
rows = sorted(((r, n) for n, r in found if isinstance(r, tuple)), key=lambda x: -abs(x[0][0] - 1))
print(f"{len(rows)} of {len(names)} images differ")
for (cost, i, a, b), n in rows:
    if abs(cost - 1) > .005: print(f"  {n:22} cost {cost:.3f}  instructions {i:.3f}  branch misses {a/1e6:.1f}M to {b/1e6:.1f}M")
(S / "changed.txt").write_text(" ".join([n for r, n in rows if abs(r[0] - 1) > .005][:most]))
