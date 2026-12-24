"""counts.py OUT NAME... : what each compiler takes to build each program, in user instructions, with the image's size and digest."""
import concurrent.futures as cf, hashlib, json, subprocess, sys, tempfile, os
from pathlib import Path
S = Path(__file__).resolve().parent
P = Path("/vault/repos/.worktrees/benchmarks/timing/programs")
NEW = {"merge", "again", "2a2eb3ea4", "fa2855083"}
def one(job):
    name, program = job
    source = P / program / ("main.fn" if name in NEW or "-" in name else "main_std.fn")
    with tempfile.TemporaryDirectory() as d:
        done = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "-o", f"{d}/p", str(S/"bin"/f"faun-{name}"), "build", str(source), "-o", f"{d}/x"], capture_output=True, text=True)
        if done.returncode: return name, program, None
        count = next(int(l.split(",")[0]) for l in Path(f"{d}/p").read_text().splitlines() if "instructions" in l)
        image = Path(f"{d}/x").read_bytes()
        return name, program, [count, len(image), hashlib.sha256(image).hexdigest()[:16]]
out = Path(sys.argv[1]); found = json.loads(out.read_text()) if out.exists() else {}
programs = sorted(p.parent.name for p in P.glob("*/program.toml"))
jobs = [(n, p) for n in sys.argv[2:] if n not in found for p in programs]
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 8))) as pool:
    for n, p, r in pool.map(one, jobs):
        found.setdefault(n, {})[p] = r
        if r is None: print("FAILED", n, p)
out.write_text(json.dumps(found))
