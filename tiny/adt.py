"""Check recursive values, then time fresh Linux builds and complete processes.

python3 tiny/adt.py target/release/faun target/release/tiny-core /tmp/adt --runs 9
Use --runs 0 for verification alone. Argument counts include the executable.
"""
import argparse
import csv
import os
import subprocess
from functools import cache
from pathlib import Path
from unittest.mock import patch
from statistics import median
from tempfile import TemporaryDirectory

CASES = Path(__file__).with_name("adt")
MODES = ("stock", "demand")


def scaled(levels):
    """Build a balanced call tree with a separate match for every node."""
    leaves = 1 << (levels - 1)
    lines = ["Tree : [Empty, Node(Nat, Tree, Tree)]",
             "tree(n) -> if n == 0 then Empty else Node(n, tree(n - 1), tree(n - 1))"]
    for i in range(1, 2 * leaves):
        lines.append(f"p{i}(Empty) -> 0")
        if i < leaves:
            lines.append(f"p{i}(Node(x, l, r)) -> x + p{2*i}(l) + p{2*i+1}(r)")
        else:
            lines.append(f"p{i}(Node(x, _, _)) -> x + {i}")
    lines.append(f"main!(h) -> h.exit!(U8.wrap(p1(tree(h.args!().size() + {levels - 1}))))")
    expected = sum((levels - k) << k for k in range(levels)) + sum(range(leaves, 2 * leaves))
    return "\n".join(lines), expected % 256


@cache
def digest(depth, seed):
    # Evaluate one copy of each distinct subtree, independently of its ownership.
    if depth <= 0:
        return 0
    a = digest(depth - 1, seed + 7)
    b = digest(depth - 2, seed + 2)
    return seed + a + b + (b if a - b < 1000 else 2 * a)


def expected(name, count):
    if name == "irregular":
        # Right-spine labels are consecutive odd numbers.
        return (digest(count, 1) + 7 * ((count + 1) // 2) ** 2) % 256
    nodes = (1 << count) - 1
    labels = sum((count - k) << k for k in range(count))
    length = count * 10007
    return {
        "tree": nodes, "wild": count, "step": count - 1,
        "choice": nodes if count < 3 else 2 * nodes + 1,
        "update": labels * 2 + count + count // 2,
        "shared": nodes * 2, "rebuild": labels * 2 + nodes * 3,
        "tail": length * (length + 1) // 2,
        "drop": 3 * length,
    }[name] % 256


# A small parent avoids counting the Python interpreter in every child's peak RSS.
MEASURE = r"""
#include <stdio.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

#ifndef TIMEOUT
#define TIMEOUT 60
#endif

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
        alarm(TIMEOUT);
        execvp(argv[1], argv + 1);
        _exit(127);
    }
    if (child < 0 || wait4(child, &status, 0, &usage) < 0 || !WIFEXITED(status)) return 1;
    long long ns = now() - start;
    long long us = (usage.ru_utime.tv_sec + usage.ru_stime.tv_sec) * 1000000LL
                 + usage.ru_utime.tv_usec + usage.ru_stime.tv_usec;
    fprintf(stderr, "%lld %lld %ld %d\n", ns, us * 1000, usage.ru_maxrss, WEXITSTATUS(status));
}
"""


def measure(args, command, status, building=False, stdout=b"", data=None):
    result = subprocess.run([args.timer, *command], input=data, capture_output=True)
    lines = result.stderr.splitlines()
    if result.returncode or not lines or (not building and (len(lines) != 1 or result.stdout != stdout)):
        raise ValueError(command, result)
    ns, cpu, rss, code = map(int, lines[-1].split())
    if code != status:
        raise ValueError(command, status, code, result)
    return ns, cpu, rss


def compile_one(args, mode, text, folder):
    folder.mkdir()
    source = folder / "program.fn"
    source.write_text(f"{text}\n# {folder.parent.name}\n")
    image = str(folder / "run")
    os.environ["FAUN_CACHE"] = str(folder / "cache")
    cmd = [args.stock, "build"] if mode == "stock" else [args.tiny, mode]
    times = measure(args, [*cmd, str(source), "-o", image], 0, building=True)
    return image, times


def order(modes, trial):
    start = trial % len(modes)
    return modes[start:] + modes[:start]


def report(args, writer, stage, name, trials):
    samples = {m: [] for m in args.modes}
    for trial, mode, times, image, status in trials:
        if trial:
            row = [*times, os.path.getsize(image)]
            writer.writerow([stage, name, mode, args.cpu, trial, *row, status])
            samples[mode].append(row)
    if args.runs:
        for mode, rows in samples.items():
            wall, cpu, rss, size = map(median, zip(*rows))
            print(f"{stage:6} {name:8} {mode:18} {wall/1e6:9.3f} {cpu/1e6:9.3f}"
                  f" {rss:9.0f} {size:9.0f}", flush=True)


def cold(args, text, status):
    for trial in range(args.runs + 1):
        for mode in order(args.modes, trial):
            with TemporaryDirectory() as work:
                image, times = compile_one(args, mode, text, Path(work) / mode)
                measure(args, [image], status)
                yield trial, mode, times, image, status


def runtime(args, images, count, status):
    for trial in range(args.runs + 1):
        for mode in order(args.modes, trial):
            image = images[mode]
            times = measure(args, [image] + ["x"] * (count - 1), status)
            yield trial, mode, times, image, status


def reject(args):
    source = (CASES / "tree.fn").read_text()
    mutations = [
        ("Tree, Tree", "Tree, Bool"),
        ("left, right", "left, left"),
        ("size(Empty) -> 0", "size(Empty) -> Empty"),
        ("size(Empty) -> 0", ""),
        ("size(Empty)", "size(Node(a, b))"),
        ("size(left)", "left"),
        ("size(left)", "size(0)"),
        ("Node(left, right)", "Node(left)"),
        ("Node(tree(depth - 1), tree(depth - 1))", "Node(Empty)"),
        ("size(left)", "List.range(4).map(|x| size(left)).sum()"),
    ]
    with TemporaryDirectory() as work:
        path, image = Path(work) / "test.fn", Path(work) / "run"
        for before, after in mutations:
            assert before in source
            path.write_text(source.replace(before, after))
            for mode in MODES[1:]:
                result = subprocess.run([args.tiny, mode, path, "-o", image], capture_output=True)
                if result.returncode != 1 or image.exists() or b"panicked" in result.stderr:
                    raise ValueError(before, after, mode, result)
    print("invalid programs rejected by demand")


def check(args, writer):
    reject(args)
    heavy = {"tree": 18, "shared": 22, "rebuild": 17, "irregular": 26,
             "tail": 47, "drop": 47, "wild": 18, "choice": 17, "update": 17}
    for source in sorted(CASES.glob("*.fn")):
        name, text = source.stem, source.read_text()
        with TemporaryDirectory() as work:
            images = {m: compile_one(args, m, text, Path(work) / m)[0] for m in args.modes}
            with patch.dict(os.environ, TINY_MATERIALIZE="1"):
                plain = compile_one(args, "demand", text, Path(work) / "plain")[0]
            for count in (1, 2, 3, 4, 7, 9):
                for image in (*images.values(), plain):
                    measure(args, [image] + ["x"] * (count - 1), expected(name, count))
            print(name, "ok", flush=True)
            if name in heavy:
                count = heavy[name]
                trials = runtime(args, images, count, expected(name, count))
                report(args, writer, "run", name, trials)
    text = (CASES / "rebuild.fn").read_text()
    if args.runs:
        report(args, writer, "build", "rebuild", cold(args, text, expected("rebuild", 1)))
    text, status = scaled(args.levels)
    report(args, writer, "build", "scale", cold(args, text, status))
    print((1 << args.levels) - 1, "reachable matching functions ok")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock")
    parser.add_argument("tiny")
    parser.add_argument("out", type=Path)
    parser.add_argument("--cpu", type=int, default=max(os.sched_getaffinity(0)))
    parser.add_argument("--runs", type=int, default=9)
    parser.add_argument("--levels", type=int, default=11)
    parser.add_argument("--tiny-only", action="store_true", help="skip the stock compiler")
    args = parser.parse_args()
    args.modes = MODES[1:] if args.tiny_only else MODES
    if args.runs < 0 or not 1 <= args.levels <= 16:
        parser.error("runs must be nonnegative and levels must be in 1..16")
    os.sched_setaffinity(0, {args.cpu})
    for key in ("FAUN_BUILD_CACHE", "FAUN_LIBRARY", "FAUN_TRACE", "FAUN_SKIP", "TINY_TIME"):
        os.environ.pop(key, None)
    os.environ["TINY_JOBS"] = "1"
    with TemporaryDirectory() as work:
        args.timer = Path(work) / "measure"
        subprocess.run(["cc", "-O2", "-x", "c", "-", "-o", args.timer],
                       input=MEASURE, text=True, check=True)
        collect(args)


def collect(args):
    if args.runs == 0:
        check(args, None)
        return
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "adt.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow("stage,case,mode,cpu,trial,wall_ns,cpu_ns,rss_kib,bytes,status".split(","))
        print("stage  case     compiler             wall ms    CPU ms   RSS KiB     bytes")
        check(args, writer)


if __name__ == "__main__":
    main()
