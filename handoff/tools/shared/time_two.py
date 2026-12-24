import sys, math, pathlib, runpy, re, resource
S = pathlib.Path("/tmp/claude-0/s/021592350813/scratchpad")
src = (S/"fb.py").read_text()
src = re.sub(r"\nmain\(\)\s*$", "\n", src)
g = {"__file__": str(S/"fb.py"), "__name__": "fb"}
exec(compile(src, "fb.py", "exec"), g)
work = S/"hang/rows"
for p in sys.argv[3:]:
    exes = [g["c_binary"](p)] + [g["faun_binary"](f, p, work)[0] for f in sys.argv[1:3]]
    exes = [e if not isinstance(e, tuple) else e[0] for e in exes]
    if not all(exes) or not all(g["checked"](p, e) for e in exes): print(p, "bad"); continue
    jobs = [g["command"](p, e, "full") for e in exes]
    best = [math.inf]*3
    for _ in range(8):
        for i, j in enumerate(jobs): best[i] = min(best[i], g["run"](*j))
    print(p, "C %.0fms  old %.0fms %.2fx  rows %.0fms %.2fx  rows/old %.3f" % (best[0]*1e3, best[1]*1e3, best[1]/best[0], best[2]*1e3, best[2]/best[0], best[2]/best[1]), flush=True)
