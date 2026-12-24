#!/usr/bin/env python3
"""fb.py time|count|compile FAUN[,FAUN2] [PROGRAM...]   (no programs: all)

time     full size, this machine: each compiler's time over gcc 16's C (least of N, user+sys)
count    quick size, instructions by valgrind: exact, safe while others are busy
compile  instructions and wall time the compiler itself takes per program
Every program built is also checked against expected.out at its check size.
Timing takes a machine-wide lock; keep runs to the programs you need."""
import sys, os, fcntl, subprocess, resource, time, math, tempfile, re, shutil
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
S = Path(os.environ.get("FB_WORK", HERE))  # builds and inputs go here, and `heavy`'s slots are read from here
os.environ["BENCH_BUILD"] = str(S / "bench-build")
sys.path.insert(0, os.environ.get("FAUN_BENCHMARKS", "/home/user/benchmarks"))
import bench
# The benchmarks dropped their middle size, which is what counting needs: quick.json keeps it.
for name, size in __import__("json").loads((HERE / "quick.json").read_text()).items():
    if name in bench.PROGRAMS: bench.PROGRAMS[name].setdefault("quick", size)
GCC = "/nix/store/2kc8y3acq22x2s36q52haxkagvvkj8ag-gcc-wrapper-16.2.0/bin/gcc"
ROUNDS = int(os.environ.get("ROUNDS", 5))
OUT = S / "bench-build"; (OUT / "c").mkdir(parents=True, exist_ok=True)

def c_binary(p):
    out = OUT / "c" / p
    if not out.exists():
        part = f"{out}.{os.getpid()}"
        subprocess.run([GCC, "-O3", "-march=x86-64-v3", "-ffp-contract=off", "-s", "main.c", "-o", part, "-lm"],
                       cwd=bench.folder_of(p), env={**os.environ, "NIX_HARDENING_ENABLE": ""}, check=True)
        os.rename(part, out)
    return out

def faun_binary(faun, p, work):
    out = work / f"{p}-{abs(hash(faun))}"
    t = time.perf_counter()
    done = subprocess.run([faun, "build", "main.fn", "-o", out], cwd=bench.folder_of(p), capture_output=True, text=True)
    if done.returncode: print(f"BUILD FAILED {p} {faun}\n{done.stderr[:2000]}"); return None, 0
    return out, time.perf_counter() - t

def command(p, exe, which):
    cmd, stdin = bench.invocation(p, "c", which)
    return [str(exe), *cmd[1:]], stdin or "/dev/null"

def run(cmd, stdin):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with open(stdin, "rb") as i:
        subprocess.run(cmd, cwd=OUT, stdin=i, stdout=subprocess.DEVNULL, check=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime

def checked(p, exe):
    cmd, stdin = command(p, exe, "check")
    with open(stdin, "rb") as i:
        got = subprocess.run(cmd, cwd=OUT, stdin=i, capture_output=True)
    ok = got.returncode == 0 and got.stdout == (bench.folder_of(p) / "expected.out").read_bytes()
    if not ok: print(f"WRONG OUTPUT {p} {exe}")
    return ok

def counted(cmd, stdin, cwd=OUT):
    with open(stdin, "rb") as i:
        done = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", *map(str, cmd)],
                              cwd=cwd, stdin=i, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    found = re.search(r"I\s+refs:\s+([\d,]+)", done.stderr)
    return int(found[1].replace(",", "")) if found and not done.returncode else None

def mean(xs): return math.exp(sum(map(math.log, xs)) / len(xs)) if xs else float("nan")

def main():
    kind, fauns, *names = sys.argv[1:]
    if kind == "time" and not os.environ.get("TIMING"):
        sys.exit("timing needs both build slots, so it stops everyone: count instead. The coordinator times what has landed, and sets TIMING=1 to allow a run.")
    fauns = [str(Path(f).resolve()) for f in fauns.split(",")]
    names = names or [p for p in bench.PROGRAMS if "full" in bench.PROGRAMS[p]]
    ratios = [[] for _ in fauns]
    with tempfile.TemporaryDirectory(dir=S) as d:
        for p in names:
            built = [faun_binary(f, p, Path(d)) for f in fauns]
            if kind == "compile":
                got = [counted([f, "build", "main.fn", "-o", f"{d}/x"], "/dev/null", bench.folder_of(p)) for f in fauns]
                print(f"{p:20}", " ".join(f"{g/1e6:9.1f}M {t*1e3:6.0f}ms" for g, (_, t) in zip(got, built)),
                      f"{got[-1]/got[0]:.3f}" if len(got) > 1 else "", flush=True)
                for r, g in zip(ratios, got): r.append(g / got[0])
                continue
            if not all(e and checked(p, e) for e, _ in built): continue
            exes = [c_binary(p), *(e for e, _ in built)]
            which = "full" if kind == "time" else "quick"
            jobs = [command(p, e, which) for e in exes]
            if kind == "time":
                with open(S / "timing.lock", "w") as lock, open(S / "slots/1", "w") as a, open(S / "slots/2", "w") as b:
                    # Timing is alone: no other timing, and no build or test under `heavy`.
                    for held in (lock, a, b): fcntl.flock(held, fcntl.LOCK_EX)
                    best = [math.inf] * len(jobs)
                    for _ in range(ROUNDS):
                        for i, j in enumerate(jobs): best[i] = min(best[i], run(*j))
                show = lambda v: f"{v*1e3:8.0f}ms"
            else:
                best = [counted(*j) for j in jobs]
                show = lambda v: f"{(v or 0)/1e6:8.1f}M"
            if not all(best): print(p, "uncountable", best); continue
            print(f"{p:20} C {show(best[0])}  faun", " ".join(f"{show(b)} {b/best[0]:5.2f}x" for b in best[1:]),
                  f"  new/old {best[-1]/best[1]:.3f}" if len(fauns) > 1 else "", flush=True)
            # The compiler works binary-trees out ahead of time, which would flatter every mean.
            if p != "binary-trees":
                for r, b in zip(ratios, best[1:]): r.append(b / best[0])
    print("geomean", " ".join(f"{mean(r):.3f}" for r in ratios), f"over {len(ratios[0])}, without binary-trees")
main()
