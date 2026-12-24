"""runs.py OLD NEW [PROGRAM...] : what the benchmarks built by two compilers, bin/faun-OLD and bin/faun-NEW, execute at full size:
user instructions, peak memory, and whether they print the same. Not time: ask the coordinator for a timing run."""
import concurrent.futures as cf, hashlib, math, os, subprocess, sys, tempfile
from pathlib import Path
S = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
ROOT = "/vault/repos/.worktrees/benchmarks/timing"
sys.path.insert(0, ROOT); os.chdir(ROOT)
import bench
old, new = sys.argv[1:3]
names = sys.argv[3:] or [p for p in bench.PROGRAMS if p != "binary-trees"]
def one(job):
    faun, name = job
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        source = bench.folder_of(name) / "main.fn"
        done = subprocess.run([S / "bin" / f"faun-{faun}", "build", source, "-o", d / "x"], capture_output=True, text=True)
        if done.returncode: return None
        command, stdin = bench.invocation(name, "c", "full")
        with open(stdin or os.devnull, "rb") as inp, open(d / "out", "wb") as out:
            left = subprocess.run(["timeout", "-k", "5", "120", "perf", "stat", "-x,", "-e", "instructions:u", "-o", d / "c", "time", "-f", "%M", "-o", d / "m", d / "x", *command[1:]], cwd=bench.BUILD, stdin=inp, stdout=out, timeout=140).returncode
        count = next(int(l.split(",")[0]) for l in (d / "c").read_text().splitlines() if "instructions" in l)
        return count, int((d / "m").read_text().split()[-1]), (left, hashlib.sha256((d / "out").read_bytes()).hexdigest())
jobs = [(f, n) for n in names for f in (old, new)]
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 8))) as pool: found = dict(zip(jobs, pool.map(one, jobs)))
rows = []
for n in names:
    a, b = found[old, n], found[new, n]
    if not a or not b: print("NOT BUILT", n, "old" if not a else "new"); continue
    if a[2] != b[2]: print("DIFFERENT OUTPUT", n)
    rows.append((b[0] / a[0], b[1] / a[1], n))
mean = lambda xs: math.exp(sum(map(math.log, xs)) / len(xs))
print(f"{len(rows)} programs: instructions {mean([r[0] for r in rows]):.4f}, memory {mean([r[1] for r in rows]):.4f}")
for i, m, n in sorted(rows):
    if abs(i - 1) > .005 or abs(m - 1) > .03: print(f"  {n:22} instructions {i:.3f}  memory {m:.2f}")
