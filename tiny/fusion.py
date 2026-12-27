"""Check fused list and range pipelines and measure fresh builds and complete processes.

python3 tiny/fusion.py target/release/faun target/release/tiny-core ../fusion-data --runs 9
Use --runs 0 for verification alone. The argument count includes the executable.
"""
import argparse
import csv
import os
import resource
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter_ns

CASES = Path(__file__).with_name("fusion")
MODES = ("stock", "front-ssa", "front-barb")
LARGE = ("double", "captured", "chain")
ARGC = 80


def triangle(n):
    return n * (n - 1) // 2


def expected(case, count):
    # Independent sums for the large cases avoid constructing millions of elements.
    n = count * 100003
    totals = {
        "double": n * (n - 1),
        "captured": 7 * (triangle(n) - triangle(count + 3)),
        "chain": 3 * triangle(n) + 4 * n - (4 + 7 + 10 + 22),
        "choice": sum(x if x < 3 else 5 * x for x in range(count * 11)
                      if (x != 1 if x < count + 3 else x == 9)),
        "all": sum(x * x + 1 for x in range(count)),
        "none": sum(x + 7 for x in range(count) if x > 50),
        "empty": triangle(count),
        "keep": triangle(count * 5) - triangle(4),
        "map": 3 * triangle(count * 41) + 7 * count * 41,
        "call": 3 * triangle(count * 19),
        "direct": triangle(min(count * 5 + 2, 12)) - 1,
        "named": 2 * (triangle(count * 17) - triangle(3)),
        "flag": triangle(count * 7) - triangle(3) if count != 2 else 1,
        "sum": triangle(count),
        "literal": 2 * (7 + 2 + 7),
        "literal_empty": 0,
        "literal_pair": 7 + sum(x + 1 for x in (0, 7, 7, 5) if x < count),
        "literal_wide": 2 * 4294967303,
        "mixed": 2 * (triangle(count * 5) + 7 + 3 + 7),
        "two_loops": 8 + sum(2 * x + count for x in (1, 9, 4, 9, 0) if x > count),
        "signed": 3 * (-12 - 12 - 1),
    }
    return totals[case] % 256


def cpu_ns():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e9 * (usage.ru_utime + usage.ru_stime))


def timed(command, env=None, timeout=None):
    before = cpu_ns()
    start = perf_counter_ns()
    result = run(command, env=env, capture_output=True, timeout=timeout)
    return result, perf_counter_ns() - start, cpu_ns() - before


def build(args, mode, case, text, folder, reject=False):
    source, image = folder / "program.fn", folder / "run"
    source.write_text(f"{text}\n# {folder.name}\n")
    prefix = [args.stock, "build"] if mode == "stock" else [args.tiny, mode]
    env = dict(os.environ, FAUN_CACHE=str(folder / "cache"))
    if mode != "stock":
        env["TINY_TIME"] = "1"
    result, wall, cpu = timed([*prefix, source, "-o", image], env)
    if reject:
        if result.returncode != 1 or image.exists() or b"panicked" in result.stderr:
            raise ValueError((mode, text, result))
        return
    if result.returncode or not image.exists():
        raise ValueError((case, mode, result))
    stages = [""] * 7 if mode == "stock" else list(map(int, result.stderr.split()))
    return image, [wall, cpu, image.stat().st_size, *stages]


def execute(image, case, count, timeout=5):
    result, wall, cpu = timed([image] + ["x"] * (count - 1), timeout=timeout)
    status = expected(case, count)
    if (result.returncode, result.stdout, result.stderr) != (status, b"", b""):
        raise ValueError((case, count, status, result))
    return wall, cpu, status


def verify(args):
    checked = 0
    same, different = [], []
    for path in sorted(CASES.glob("*.fn")):
        text = path.read_text()
        sources = [(path.stem, text, MODES)]
        if ".keep_if(" in text:
            sources.append((path.stem + "/filter", text.replace(".keep_if(", ".filter("), MODES[1:]))
        for label, source, modes in sources:
            images = []
            for mode in (*modes, "front-stream", "front-stream-barb"):
                with TemporaryDirectory() as work:
                    image, _ = build(args, mode, label, source, Path(work))
                    if mode != "stock":
                        images.append(image.read_bytes())
                    for count in (1, 2, 3, 7, 17):
                        execute(image, path.stem, count)
                        checked += 1
            identical = images[0] == images[1] and images[2] == images[3]
            (same if identical else different).append(label)
    print(f"{checked} exit codes and empty output streams verified, including tiny's filter alias")
    print(f"Tiny images identical within each schedule for {len(same)} cases, different for {len(different)}", *different)
    if different:
        raise ValueError("the paths emitted different code")
    for invalid in ("xs.keep_if(|x| x + 1).sum()", "xs.map(|x| x > 0).sum()",
                    "xs.map(|x| x + missing).sum()", "[True].sum()", "[1] + 2",
                    "xs.map(|x| [x]).sum()", "xs.keep_if(|x, y| True).sum()",
                    "List.range(False).sum()", "xs.map(|x| x + 1)"):
        text = f"result(xs) -> {invalid}\nmain!(h) -> h.exit!(U8.wrap(result(List.range(5))))\n"
        for mode in (*MODES[1:], "front-stream", "front-stream-barb"):
            with TemporaryDirectory() as work:
                build(args, mode, invalid, text, Path(work), reject=True)


def benchmark(args, writer):
    writer.writerow("case,mode,trial,cpu,elements,build_ns,build_cpu_ns,bytes,read_ns,parse_ns,"
                    "check_ns,lower_ns,elf_ns,close_ns,functions,run_ns,run_cpu_ns,status".split(","))
    print(f"CPU {args.cpu}, {args.runs} measured runs, {ARGC * 100003:,} elements")
    print("case       compiler     build ms    run ms     bytes")
    for case in LARGE:
        text = (CASES / f"{case}.fn").read_text()
        samples = {mode: [] for mode in MODES}
        for trial in range(args.runs + 1):
            start = trial % len(MODES)
            for mode in MODES[start:] + MODES[:start]:
                with TemporaryDirectory() as work:
                    image, built = build(args, mode, case, text, Path(work))
                    # The warm-up catches nontermination. Timed waits avoid timeout polling.
                    elapsed, cpu, status = execute(image, case, ARGC, None if trial else 5)
                    if trial:
                        writer.writerow([case, mode, trial, args.cpu, ARGC * 100003,
                                         *built, elapsed, cpu, status])
                        samples[mode].append((built[0], elapsed, built[2]))
        for mode, rows in samples.items():
            build_ns, run_ns, size = map(median, zip(*rows))
            print(f"{case:10} {mode:11} {build_ns / 1e6:9.3f} {run_ns / 1e6:9.3f} {size:9.0f}")


def scale(args):
    # A balanced call tree keeps all the leaves reachable at modest checking depth.
    # Use an odd number so that wrapping the result to a byte still tests the sum.
    leaves = 4093
    lines = ["main!(h) -> h.exit!(U8.wrap(p1(List.range(h.args!().size() * 23), 3)))"]
    for i in range(1, 2 * leaves):
        expr = (f"p{2*i}(xs, k) + p{2*i+1}(xs, k)" if i < leaves else
                "xs.keep_if(|x| x > k).map(|x| x * 2).sum()")
        lines.append(f"p{i}(xs, k) -> {expr}")
    source = "\n".join(lines)
    samples = {mode: [] for mode in MODES[1:]}
    with (args.out / "scale.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow("mode,trial,cpu,build_ns,build_cpu_ns,bytes,read_ns,parse_ns,"
                        "check_ns,lower_ns,elf_ns,close_ns,functions".split(","))
        for trial in range(args.runs + 1):
            images = []
            for mode in (MODES[1:] if trial % 2 else MODES[:0:-1]):
                with TemporaryDirectory() as work:
                    image, data = build(args, mode, "scale", source, Path(work))
                    images.append(image.read_bytes())
                    result = run([image], capture_output=True, timeout=5)
                    if (result.returncode != leaves * (23 * 22 - 12) % 256
                            or result.stdout or result.stderr or data[-1] != len(lines)):
                        raise ValueError((mode, data, result))
                    if trial:
                        writer.writerow([mode, trial, args.cpu, *data])
                        samples[mode].append((data[0], data[6] - data[5]))
            if images[0] != images[1]:
                raise ValueError("different scale images")
    for mode, rows in samples.items():
        build_ns, lower_ns = map(median, zip(*rows))
        print(f"{len(lines)} functions {mode} build {build_ns/1e6:.3f} ms, lower {lower_ns/1e6:.3f} ms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock")
    parser.add_argument("tiny")
    parser.add_argument("out", type=Path)
    parser.add_argument("--runs", type=int, default=9)
    parser.add_argument("--cpu", type=int, default=max(os.sched_getaffinity(0)))
    args = parser.parse_args()
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    os.sched_setaffinity(0, {args.cpu})
    for key in ("FAUN_BUILD_CACHE", "FAUN_LIBRARY", "FAUN_TRACE", "FAUN_SKIP", "TINY_TIME"):
        os.environ.pop(key, None)
    os.environ["TINY_JOBS"] = "1"
    verify(args)
    if args.runs:
        args.out.mkdir(parents=True, exist_ok=True)
        with (args.out / "fusion.csv").open("w", newline="") as file:
            benchmark(args, csv.writer(file))
        scale(args)


if __name__ == "__main__":
    main()
