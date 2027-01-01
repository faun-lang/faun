"""Time the new compiler and the programs it builds.

programs  Check the programs of a faun-lang/benchmarks checkout, and compare their
          build time, run time and memory with another build of the compiler.
          python3 tiny/bench.py programs target/release/tiny-core ../benchmarks --full --baseline old/tiny-core
scale     Compare the build time of large generated programs.
          python3 tiny/bench.py scale target/release/tiny-core --baseline old/tiny-core

The baseline can also be the full compiler, target/release/faun.

Every build is a new process with a new source file. The compilers take turns
in a random order, and the times are medians.
"""
import argparse
import csv
import io
import os
import re
import runpy
import tomllib
from pathlib import Path
from random import Random
from statistics import geometric_mean, median
from subprocess import PIPE, TimeoutExpired, run
from tempfile import TemporaryDirectory

# A small parent, so that peak memory doesn't include the Python interpreter.
TIMER = r"""
#include <stdio.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

static long long now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}
int main(int argc, char **argv) {
    int status;
    struct rusage usage;
    long long start = now();
    pid_t child = fork();
    if (child == 0) {
        alarm(360);
        execvp(argv[1], argv + 1);
        _exit(127);
    }
    if (child < 0 || wait4(child, &status, 0, &usage) < 0 || !WIFEXITED(status)) return 1;
    long long ns = now() - start;
    long long us = (usage.ru_utime.tv_sec + usage.ru_stime.tv_sec) * 1000000LL
                 + usage.ru_utime.tv_usec + usage.ru_stime.tv_usec;
#ifdef __APPLE__
    usage.ru_maxrss /= 1024;
#endif
    fprintf(stderr, "%lld %lld %ld %d\n", ns, us * 1000, usage.ru_maxrss, WEXITSTATUS(status));
}
"""


class Bench:
    """Runs commands on one CPU and saves a row for each."""

    def __init__(self, work, cpu, rows):
        if hasattr(os, "sched_setaffinity"):
            os.sched_setaffinity(0, {cpu})
        self.work, self.rows = work, rows
        self.timer = work / "timer"
        run(["cc", "-O2", "-x", "c", "-", "-o", self.timer], input=TIMER, text=True, check=True)
        self.builds = 0

    def measure(self, command, status=0, data=b"", cwd=None):
        """Return the output and (wall ns, CPU ns, peak KiB)."""
        result = run([self.timer, *command], input=data, stdout=PIPE, stderr=PIPE, cwd=cwd)
        *errors, last = result.stderr.splitlines() or [b""]
        if result.returncode or int(last.split()[3]) != status:
            raise SystemExit(f"{command} failed: {errors or result}")
        return result.stdout, tuple(map(int, last.split()[:3]))

    def build(self, compiler, text):
        """Return the program and the times to build it."""
        self.builds += 1
        folder = self.work / str(self.builds)
        folder.mkdir()
        source, image = folder / "main.fn", folder / "program"
        source.write_text(text)
        os.environ["FAUN_CACHE"] = str(folder / "cache")
        _, times = self.measure([compiler, "build", source, "-o", image])
        return image, times

    def save(self, *row):
        if self.rows:
            self.rows.writerow(row)


def milliseconds(samples):
    return median(s[0] for s in samples) / 1e6


# The programs of faun-lang/benchmarks


def compiles(compiler, source, image):
    """Return the error of a program that doesn't compile."""
    image.unlink(missing_ok=True)
    result = run([compiler, "build", source, "-o", image], stdout=PIPE, stderr=PIPE, timeout=30)
    error = result.stderr.decode().strip()
    if result.returncode not in (0, 1) or "panicked" in error:
        raise SystemExit(f"{source}: {error}")
    return error if result.returncode else None


def invocation(folder, settings, size, work):
    """The arguments and input for a size."""
    if "file" in settings:
        return [str(size)], (folder / settings["file"]).read_bytes()
    if "input" not in settings:
        return [str(size)], b""
    if settings["input"] == "fasta":
        source = folder.parent / "fasta" / "main.c"
        with TemporaryDirectory() as build:
            maker = Path(build) / "fasta"
            run(["cc", "-O2", source, "-o", maker, "-lm"], check=True)
            return [], run([maker, str(size)], stdout=PIPE, check=True).stdout
    generate = runpy.run_path(str(folder.parents[1] / "inputs.py"))["GENERATORS"][settings["input"]]
    if settings.get("by_name"):
        path = work / "input"
        with path.open("wb") as out:
            generate(int(size), out)
        return [path.name], b""
    out = io.BytesIO()
    generate(int(size), out)
    return [], out.getvalue()


def programs(args, bench):
    sources = sorted((args.benchmarks / "programs").glob("*/main.fn"))
    if args.only:
        sources = [s for s in sources if s.parent.name in args.only]
    if args.runs:
        print("Timing full inputs" if args.full else "Timing check inputs (use --full for full inputs)")
    count, ratios = 0, []
    for source in sources:
        folder = source.parent
        if error := compiles(args.tiny, source, bench.work / "new"):
            print(f"{folder.name}\n{error}\n")
            continue
        count += 1
        compilers = {"new": args.tiny}
        if args.baseline and not compiles(args.baseline, source, bench.work / "old"):
            compilers["old"] = args.baseline
        settings = tomllib.loads((folder / "program.toml").read_text())
        check_outputs(args, bench, compilers, source, settings)
        if args.runs:
            ratios += time_program(args, bench, compilers, source, settings)
        else:
            print(f"{folder.name:20} ok")
    print(f"\n{count} of {len(sources)} programs compile")
    if ratios:
        report = [f"{name} {geometric_mean(column):.3f} ({min(column):.2f} to {max(column):.2f})"
                  for name, column in zip(("build", "run", "memory"), zip(*ratios))]
        inputs = "full" if args.full else "check"
        print(f"new / old, {inputs} inputs, geometric mean of {len(ratios)}: {', '.join(report)}")


def check_outputs(args, bench, compilers, source, settings):
    folder = source.parent
    images = [bench.build(path, source.read_text())[0] for path in compilers.values()]
    # Small sizes reach the edge cases. These grow too fast for more.
    steep = folder.name in ("deriv", "fannkuch-redux", "nqueens")
    sizes = [*range(9 if steep else 16)] if len(images) > 1 else []
    for size in [*sizes, settings["check"]]:
        try:
            command, data = invocation(folder, settings, size, bench.work)
        except ValueError as error:
            if size == settings["check"]:
                raise
            print(f"{folder.name} {size}: input generator refused this size ({error})", flush=True)
            continue
        # A small input can be outside the program's domain. Compare its
        # exit status too. The published check size must always succeed.
        outputs = set()
        for image in images:
            try:
                result = run([image, *command], input=data, cwd=bench.work,
                             capture_output=True, timeout=5 if size == 0 and settings["check"] else 360)
            except TimeoutExpired:
                outputs.add(None)
                continue
            if result.returncode not in (0, 1):
                raise SystemExit(f"{folder.name} {size}: exited with {result.returncode}")
            outputs.add((result.returncode, result.stdout, result.stderr))
        if size == settings["check"]:
            outputs.add((0, (folder / "expected.out").read_bytes(), b""))
        if len(outputs) != 1:
            raise SystemExit(f"{folder.name} {size}: the outputs differ")
        if None in outputs:
            print(f"{folder.name} {size}: no comparison, both programs timed out", flush=True)


def time_program(args, bench, compilers, source, settings):
    """Return the ratios of build time, run time and memory, if there is a baseline."""
    size = settings["full" if args.full else "check"]
    command, data = invocation(source.parent, settings, size, bench.work)
    builds, runs = {c: [] for c in compilers}, {c: [] for c in compilers}
    names = list(compilers)
    for trial in range(args.runs):
        expected = None
        bench_order.shuffle(names)
        for name in names:
            image, build = bench.build(compilers[name], source.read_text() + f"\n# {trial}\n")
            output, ran = bench.measure([image, *command], data=data, cwd=bench.work)
            if expected is not None and output != expected:
                raise SystemExit(f"{source.parent.name} {size}: the outputs differ")
            expected = output
            builds[name].append(build)
            runs[name].append(ran)
            bench.save(source.parent.name, size, name, trial, *build, *ran, image.stat().st_size)
    line = ", ".join(f"{c}: build {milliseconds(builds[c]):8.3f} ms, run {milliseconds(runs[c]):9.3f} ms"
                     for c in compilers)
    print(f"{source.parent.name:20} {line}", flush=True)
    if "old" not in compilers:
        return []
    memory = [median(r[2] for r in runs[c]) for c in compilers]
    times = ([milliseconds(s[c]) for c in compilers] for s in (builds, runs))
    # Some kernels report zero peak RSS for small programs. Leave memory
    # out of the summary unless every pair has two measurements.
    ratios = [new / old for new, old in times]
    if all(memory):
        ratios.append(memory[0] / memory[1])
    return [ratios]


bench_order = Random(174)

# Generated programs. Each returns its text and exit status. Every function is
# a node of a balanced binary tree of calls, so main! reaches them all.


def calls(levels, leaf, params="x", before=()):
    """Functions whose inner nodes add up two others. `leaf` gives the rest."""
    leaves = 1 << (levels - 1)
    extra = "1, " * params.count(",")
    lines = list(before)
    for i in reversed(range(1, 2 * leaves)):
        body = leaf(i) if i >= leaves else f"p{2*i}({extra}x + 1) + p{2*i+1}({extra}x - 1)"
        lines.append(f"p{i}({params}) -> {body}")
    lines.append(f"main!(h) -> h.exit!(U8.wrap(p1({extra}Int.of_nat(h.args!().size()))))")
    return "\n".join(lines) + "\n"


def leaf_inputs(levels):
    """Each leaf's number and its argument when the program gets no arguments."""
    nodes = [(1, 1)]
    for _ in range(levels - 1):
        nodes = [child for i, x in nodes for child in ((2 * i, x + 1), (2 * i + 1, x - 1))]
    return nodes


def scalar(levels, params="x"):
    text = calls(levels, lambda i: f"if x < {i % 9} then x + {i} else x - {i}", params)
    return text, sum(x + i if x < i % 9 else x - i for i, x in leaf_inputs(levels))


def bindings(levels):
    def leaf(i):
        return f"(y = x + 1 z = y - 1 if z < {i % 9} then z + {i} else z - {i})"
    return calls(levels, leaf), scalar(levels)[1]


def lambdas(levels):
    text = calls(levels, lambda i: f"apply(|y| x + y + {i}, 1)", before=["apply(f, x) -> f(x)"])
    return text, sum(x + 1 + i for i, x in leaf_inputs(levels))


def callbacks(levels):
    """Two calls for each specialization of `apply`."""
    steps = [f"step{i}(x) -> x + {i}" for i in range(1 << (levels - 1), 1 << levels)]
    text = calls(levels, lambda i: f"apply(step{i}, x) + apply(step{i}, x + 1)",
                 before=["apply(f, x) -> f(x)", *steps])
    return text, sum(2 * (x + i) + 1 for i, x in leaf_inputs(levels))


def folds(levels):
    """The same function at every leaf, which the compiler knows as `fold`."""
    before = ["reduce([], s, _) -> s", "reduce([x, *xs], s, f) -> reduce(xs, f(s, x), f)",
              "step(s, x) -> s - x"]
    return calls(levels, lambda i: f"reduce([x], x + {i}, step)", before=before), sum(
        i for i, _ in leaf_inputs(levels))


def pipelines(levels):
    text = calls(levels, lambda i: f"List.range(9).keep_if(|y| y > {i % 5}).map(|y| y * 2).sum()")
    return text, sum(2 * sum(range(i % 5 + 1, 9)) for i, _ in leaf_inputs(levels))


def records(levels):
    """Each leaf updates a local record and reads both fields."""
    def leaf(i):
        return f"(p = {{left: x, right: x + {i}}} q = {{left: p.left + 1, *p}} q.left + q.right)"
    text = calls(levels, leaf, before=["Point = {left: Int, right: Int}"])
    return text, sum(2 * x + 1 + i for i, x in leaf_inputs(levels))


def trees(levels):
    """A match on a tree in every function."""
    leaves = 1 << (levels - 1)
    lines = ["Tree : [Empty, Node(Nat, Tree, Tree)]",
             "tree(n) -> if n == 0 then Empty else Node(n, tree(n - 1), tree(n - 1))"]
    for i in range(1, 2 * leaves):
        lines.append(f"p{i}(Empty) -> 0")
        rest = f"x + p{2*i}(l) + p{2*i+1}(r)" if i < leaves else f"x + {i}"
        lines.append(f"p{i}(Node(x, {'l, r' if i < leaves else '_, _'})) -> {rest}")
    lines.append(f"main!(h) -> h.exit!(U8.wrap(p1(tree(h.args!().size() + {levels - 1}))))\n")
    labels = sum((levels - k) << k for k in range(levels))
    return "\n".join(lines), labels + sum(range(leaves, 2 * leaves))


def unused(levels):
    """As many functions again that nothing calls."""
    text, status = scalar(levels)
    return text + "".join(f"q{i}(x) -> x + {i}\n" for i in range(1 << levels)), status


def declared(levels):
    """A signature on every function."""
    text, status = scalar(levels)
    return re.sub(r"^(p\d+)\(x\)", r"\1 : Int -> Int\n\1(x)", text, flags=re.M), status


SCALE = {
    "scalar": scalar, "declared": declared, "unused": unused, "bindings": bindings,
    "arguments": lambda levels: scalar(levels, "a, b, c, x"), "lambdas": lambdas,
    "callbacks": callbacks, "folds": folds, "pipelines": pipelines, "trees": trees,
    "records": records,
}


def scale(args, bench):
    compilers = {"tiny": args.tiny} | {f"baseline {i}": p for i, p in enumerate(args.baseline, 1)}
    for case in args.only or SCALE:
        text, status = SCALE[case](args.levels)
        samples = {name: [] for name in compilers}
        names = list(compilers)
        for trial in range(args.runs + 1):
            bench_order.shuffle(names)
            for name in names:
                image, times = bench.build(compilers[name], f"{text}# {trial}\n")
                if trial == 0:  # Load the compiler into memory and check its result.
                    bench.measure([image], status % 256)
                    continue
                samples[name].append(times)
                bench.save(case, name, trial, *times, image.stat().st_size)
        first = milliseconds(samples["tiny"])
        lines = text.count("\n")
        report = [f"{case:10} {lines:6} lines {first:8.3f} ms {lines / first / 1e3:6.2f} M lines/s"]
        for name in list(compilers)[1:]:
            old = milliseconds(samples[name])
            report.append(f"{name} {old:.3f} ms ({(first / old - 1) * 100:+.1f}%)")
        print(", ".join(report), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--csv", type=Path, help="save every sample")
    parser.add_argument("--cpu", type=int, help="the CPU to run on, on Linux",
                        default=max(getattr(os, "sched_getaffinity", lambda _: {0})(0)))
    commands = parser.add_subparsers(required=True)
    command = commands.add_parser("programs")
    command.add_argument("tiny", type=Path)
    command.add_argument("benchmarks", type=Path)
    command.add_argument("--baseline", type=Path, help="compare with this compiler")
    command.add_argument("--only", nargs="+")
    command.add_argument("--runs", type=int, default=9,
                         help="time this many builds and runs, or 0 to only check the output")
    command.add_argument("--full", action="store_true", help="time the full size instead of the check size")
    command.set_defaults(action=programs, header="program size compiler trial build_ns build_cpu_ns "
                         "build_kib run_ns run_cpu_ns run_kib bytes")
    command = commands.add_parser("scale")
    command.add_argument("tiny", type=Path)
    command.add_argument("--baseline", type=Path, action="append", default=[])
    command.add_argument("--only", nargs="+", choices=SCALE)
    command.add_argument("--runs", type=int, default=9)
    command.add_argument("--levels", type=int, default=12, help="2^levels functions")
    command.set_defaults(action=scale, header="case compiler trial wall_ns cpu_ns kib bytes")
    args = parser.parse_args()
    for name in ("FAUN_BUILD_CACHE", "FAUN_LIBRARY", "FAUN_SKIP", "FAUN_TRACE"):
        os.environ.pop(name, None)
    with TemporaryDirectory() as work, open(args.csv or os.devnull, "w", newline="") as file:
        rows = csv.writer(file) if args.csv else None
        bench = Bench(Path(work), args.cpu, rows)
        bench.save(*args.header.split())
        args.action(args, bench)


if __name__ == "__main__":
    main()
