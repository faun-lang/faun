"""Differential checks and cold builds for tiny-core. See CORE.md."""
import argparse
import csv
import os
from pathlib import Path
from statistics import median
from resource import RUSAGE_CHILDREN, getrusage
from subprocess import run, PIPE, DEVNULL
from tempfile import TemporaryDirectory
from time import perf_counter_ns

CASES = Path(__file__).parent / "cases"
MODES = ["full", "ssa"]


def build(mode, sources, out, jobs=1, reject=False):
    cmd = [args.full, "build"] if mode == "full" else [args.tiny, mode]
    cmd.extend([*sources, "-o", out])
    env = dict(os.environ, FAUN_CACHE=str(out.parent / "cache"), TINY_JOBS=str(jobs))
    start = perf_counter_ns()
    p = run(cmd, stdout=DEVNULL, stderr=PIPE, env=env)
    wall = perf_counter_ns() - start
    if reject:
        assert p.returncode > 0 and not out.exists(), (sources, mode, p)
        return
    assert p.returncode == 0, (sources, mode, p.stderr)
    return wall, list(map(int, p.stderr.split())) if mode != "full" else []


def execute(image, count, timeout=5):
    p = run([image, *(["a"] * count)], capture_output=True, timeout=timeout)
    assert p.returncode >= 0 and not p.stdout and not p.stderr, p
    return p.returncode


def check(root):
    for src in sorted(CASES.glob("*.fn")):
        images = [root / (src.stem + m) for m in MODES]
        for m, image in zip(MODES, images):
            build(m, [src], image)
        for n in (0, 1, 2, 6, 10):
            values = [execute(image, n) for image in images]
            assert len(set(values)) == 1, (src, n, values)
    chain = root / "chain.fn"
    chain.write_text(f"main!(h) -> h.exit!(U8.wrap({'1+' * 200}0))")
    for mode in ("full", "ssa", "demand"):
        image = root / ("chain-" + mode)
        build(mode, [chain], image)
        assert execute(image, 0) == 200
    bad = root / "bad.fn"
    for s in [
        "f() -> 7 main!(h) -> h.exit!(U8.wrap(f()))",
        "bad(x) -> x + main!(h) -> h.exit!(1)",
        "f (x) -> x main!(h) -> h.exit!(U8.wrap(f(1)))",
        "f(x) -> x<x<x main!(h) -> h.exit!(U8.wrap(f(1)))",
        "f(x) -> f (x) main!(h) -> h.exit!(U8.wrap(f(1)))",
        "Tree : [E, N(Tree)] main!(h) -> h.exit!(U8.wrap(if mk(1) == mk(1) then 1 else 0)) mk(n) -> E",
        f"main!(h) -> h.exit!(U8.wrap({'1+' * 1100}0))",
        "main!(h) -> h.exit!(256)", "main!(h) -> other.exit!(1)",
        "main!(h) -> h.exit!(U8.wrap(True))", "f(x) -> 1",
        "main!(h) -> h.exit!(U8.wrap(if 1 then 2 else 3))",
        "main!(h) -> h.exit!(U8.wrap(if True then 2 else False))",
        "main!(h) -> h.exit!(U8.wrap(1 + False))",
        "main!(h) -> h.exit!(U8.wrap(missing(0)))",
        "main!(h) -> h.exit!(U8.wrap(f(0)))\nf(x,x) -> x",
        "main!(h) -> h.exit!(U8.wrap(f(0)))\nf(x) -> f(False)",
        "main!(h) -> h.exit!(U8.wrap(f(0)))\nf(x) -> if x == 0 then 1 else f(x-1) == 1",
        "main!(h) -> h.exit!(U8.wrap(f(0)))\nf(x) -> x\nf(y) -> 2",
        "main!(h) -> h.exit!(U8.wrap(f(0, 1)))\nf(x) -> x",
    ]:
        bad.write_text(s)
        build("ssa", [bad], root / "error", reject=True)
    bad.write_text("unused(x) -> unknown(x) + False\n")
    out = root / "ssa"
    _, stages = build("ssa", [bad, CASES / "fib.fn"], out, jobs=2)
    assert stages[-1] == 2 and out.read_bytes() == (root / "fibssa").read_bytes()
    # Two clauses, repeated computed children and operator precedence.
    tree = root / "tree.fn"
    tree.write_text("""Tree : [E, N(Tree, Nat, Tree)]
root(N(_, x, _)) -> x
root(E) -> 0
build(n) -> if n == 0 then E else N(build(n-1), n, build(n - 1))
main!(h) -> ((h.exit!(U8.wrap(root(build(18)) + 2 * 12))))
""")
    for mode in ("ssa", "demand"):
        image = root / ("tree" + mode)
        build(mode, [tree], image)
        assert execute(image, 0) == 42
    print("Stock results, matching code, type errors, unused syntax and shared children checked")


def cold(root, runs):
    os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
    with (root / "cold.csv").open("w") as stream:
        writer = csv.writer(stream)
        writer.writerow("case,mode,trial,wall_ns,bytes,read_ns,parse_ns,check_ns,lower_ns,elf_ns,close_ns,reachable".split(","))
        for case in sorted(CASES.glob("*.fn")):
            samples = {m: [] for m in MODES}
            for trial in range(runs + 1):
                status = []
                for mode in (MODES if trial % 2 else reversed(MODES)):
                    with TemporaryDirectory() as folder:
                        d = Path(folder)
                        src, out = d / "program.fn", d / "run"
                        src.write_bytes(case.read_bytes() + f"\n# {d.name}\n".encode())
                        wall, stages = build(mode, [src], out)
                        status.append(execute(out, trial % 5))
                        if trial:
                            writer.writerow([case.stem, mode, trial, wall, out.stat().st_size, *(stages or [""]*7)])
                            samples[mode].append(wall)
                assert len(set(status)) == 1, (case, status)
            print(case.stem, *(f"{m} {median(v)/1e6:.3f} ms" for m, v in samples.items()))


def child_time():
    usage = getrusage(RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1e9)


def runtime(root, directory, runs):
    with (root / "runtime.csv").open("w") as stream:
        writer = csv.writer(stream)
        writer.writerow(["case", "mode", "trial", "wall_ns", "status", "cpu_ns"])
        for name, extra in [("fib", 19), ("tail", 999)]:
            images = {}
            for mode in MODES:
                image = directory / f"{name}-{mode}"
                build(mode, [CASES / f"{name}.fn"], image)
                images[mode] = image
            for trial in range(runs + 1):
                results = []
                for mode in (MODES if trial % 2 else reversed(MODES)):
                    # Check termination once. Python polls waitpid with timed
                    # sleeps if a timeout is set, which distorts short runs.
                    before = child_time()
                    start = perf_counter_ns()
                    result = execute(images[mode], extra, None if trial else 5)
                    elapsed = perf_counter_ns() - start
                    used = child_time() - before
                    results.append(result)
                    if trial:
                        writer.writerow([name, mode, trial, elapsed, result, used])
                assert results[0] == results[1]


def scale(root, directory, runs):
    # 64 files, 8,192 reachable functions, one namespace and a bounded result.
    files = []
    for part in range(64):
        path = directory / f"part{part}.fn"
        files.append(path)
        with path.open("w") as stream:
            for i in range(128 * part, 128 * part + 128):
                call = f"f{i-1}(x + 1)" if i else "x + 1"
                print(f"f{i}(x) -> if x < 0 then 0 else {call}", file=stream)
            if not part:
                print("main!(h) -> h.exit!(U8.wrap(f8191(h.args!().size())))", file=stream)
    print("source bytes", sum(p.stat().st_size for p in files))
    single = directory / "combined.fn"
    single.write_bytes(b"".join(p.read_bytes() for p in files))
    with (root / "single.csv").open("wb") as stream:
        for jobs in (1, 2, 4):
            run([args.tiny, "parse", single], env=dict(os.environ, TINY_JOBS=str(jobs)),
                stdout=stream, check=True)
    with (root / "parse.csv").open("wb") as stream:
        for jobs in (1, 2, 4):
            run([args.tiny,"parse",*files], env=dict(os.environ,TINY_JOBS=str(jobs)),stdout=stream,check=True)
    with (root / "scale.csv").open("w") as stream:
        writer = csv.writer(stream)
        writer.writerow("mode,jobs,trial,wall_ns,read_ns,parse_ns,check_ns,lower_ns,elf_ns,close_ns,reachable".split(","))
        combined = directory / "combined"
        build("ssa", [single], combined, jobs=4)
        expected = combined.read_bytes()
        for trial in range(runs+1):
            files[0].write_text(files[0].read_text().split("#")[0] + f"# {trial}\n")
            for jobs in ((1, 4) if trial % 2 else (4, 1)):
                out = directory / f"run{trial}-{jobs}"
                wall, stages = build("ssa", files, out, jobs)
                assert stages[-1]==8193 and execute(out,2)==3
                assert out.read_bytes()==expected
                out.unlink()
                if trial:
                    writer.writerow(["ssa", jobs, trial, wall, *stages])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full",type=Path)
    parser.add_argument("tiny",type=Path)
    parser.add_argument("results",type=Path)
    parser.add_argument("--runs",type=int,default=0)
    args=parser.parse_args()
    args.full, args.tiny = args.full.resolve(), args.tiny.resolve()
    args.results.mkdir(exist_ok=True)
    for key in ("FAUN_BUILD_CACHE","FAUN_LIBRARY","FAUN_SKIP","FAUN_TRACE"):
        os.environ.pop(key,None)
    os.environ["TINY_TIME"]="1"
    with TemporaryDirectory() as d:
        check(Path(d))
        if args.runs:
            scale(args.results,Path(d),min(20,args.runs))
            cold(args.results,args.runs)
            runtime(args.results, Path(d), max(args.runs, 50))
