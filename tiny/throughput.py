"""Fresh process comparison of demand builds on Linux x86-64."""
import argparse
import csv
import os
from pathlib import Path
from random import Random
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory

from adt import MEASURE, compile_one, measure, scaled


def scalar(levels, case="scalar", arity=1):
    params = "".join(f"arg{i}, " for i in range(arity - 1))
    args = "1, " * (arity - 1)
    leaves = 1 << (levels - 1)
    lines = ["apply(f, x) -> f(x)"] if case == "lambdas" else []
    for i in reversed(range(1, 2 * leaves)):
        expr = (f"if x < {i % 9} then x + {i} else x - {i}" if i >= leaves else
                f"p{2*i}({args}x + 1) + p{2*i+1}({args}x - 1)")
        if case == "bindings":
            lines.append(f"p{i}({params}v) -> (y = v + 1 x = y - 1 {expr})")
            continue
        if case == "lambdas" and i >= leaves:
            expr = f"apply(|y| x + y + {i}, 1)"
        lines.append(f"p{i}({params}x) -> {expr}")
    lines.append(f"main!(h) -> h.exit!(U8.wrap(p1({args}Int.of_nat(h.args!().size()))))")

    def value(i, x):
        if i >= leaves:
            if case == "lambdas":
                return x + 1 + i
            return x + i if x < i % 9 else x - i
        return value(2*i, x + 1) + value(2*i+1, x - 1)

    return "\n".join(lines), value(1, 1) % 256


def traversals(levels):
    fold = """reduce([], start, _) -> start
reduce([x, *xs], s, f) -> reduce(xs, f(s, x), f)
"""
    text, status = scalar(levels)
    yield "scalar", (text, status)
    yield "unused-fold", (fold + text, status)

    # The same callee at every leaf. Reversing the callback arguments
    # keeps the token counts and changes the answer.
    leaves = 1 << (levels - 1)
    lines = ["step(s, x) -> s - x"]
    for i in reversed(range(1, 2 * leaves)):
        expr = (f"reduce([x], x + {2 if i == leaves else 1}, step)" if i >= leaves
                else f"p{2*i}(x) + p{2*i+1}(x)")
        lines.append(f"p{i}(x) -> {expr}")
    lines.append("main!(h) -> h.exit!(U8.wrap(p1(Int.of_nat(h.args!().size()))))")
    body = "\n".join(lines)
    yield "fold", (fold + body, (leaves + 1) % 256)
    yield "reversed", (fold.replace("f(s, x)", "f(x, s)") + body, -(leaves + 1) % 256)


def callbacks(levels):
    count = (1 << levels) - 1
    lines = ["apply(f, x) -> f(x)"]
    for i in range(count, 0, -1):
        lines.append(f"step{i}(x) -> x + {i}")
        children = f" + p{2*i}(x) + p{2*i+1}(x)" if 2*i <= count else ""
        lines.append(f"p{i}(x) -> apply(step{i}, x) + apply(step{i}, x + 1){children}")
    lines.append("main!(h) -> h.exit!(U8.wrap(p1(Int.of_nat(h.args!().size()))))")
    return "\n".join(lines), sum(2*i + 3 for i in range(1, count + 1)) % 256


def annotate(text, parameter):
    result = "Nat" if parameter == "Tree" else "Int"
    lines = []
    for line in text.splitlines():
        if line.startswith("p") and "(Node" not in line:
            lines.append(f"{line.split('(')[0]} : {parameter} -> {result}")
        lines.append(line)
    return "\n".join(lines)


def compare(args, writer, name, workload, parameter):
    text, status = workload
    if args.mixed:
        name += "-mixed"
        rows = text.splitlines()
        at = len(rows) // 2
        if "(Node" in rows[at] or rows[at].startswith("reduce([x,"):
            at -= 1  # Keep both clauses together.
        rows.insert(at, "rich(x) -> (y = x + 1 y)")
        text = "\n".join(rows)
    if args.unused is not None:
        count = args.unused or text.count("\n")
        name += f"-unused{count}"
        params = "_, " * ((args.arity or 1) - 1) + "x"
        text += "".join(f"\np_unused{i}({params}) -> missing(x + {i})" for i in range(count))
    lines = len(text.splitlines())
    images = {}
    sizes = {}
    modes = [("demand", args)]
    for i, path in enumerate(args.baseline, 1):
        label = "base-demand" if i == 1 else f"base{i}-demand"
        modes.append((label, argparse.Namespace(timer=args.timer, tiny=path)))
    rng = Random(174)
    for kind, source in (("inferred", text), ("declared", annotate(text, parameter))):
        samples = {mode: [] for mode, _ in modes}
        size = len(source.splitlines())
        for trial in range(args.runs + 1):
            rng.shuffle(modes)
            for mode, compiler in modes:
                with TemporaryDirectory() as work:
                    image, timing = compile_one(compiler, "demand", source, Path(work) / mode)
                    measure(args, [image], status)
                    # An unresolved return type can delay emission of a caller.
                    # Check size across signatures and bytes within each source.
                    group = (compiler.tiny, kind)
                    data = Path(image).read_bytes()
                    if (len(data) != sizes.setdefault(compiler.tiny, len(data))
                            or data != images.setdefault(group, data)):
                        raise ValueError("unexpected change in generated code", name, kind, mode)
                    if trial:
                        samples[mode].append(timing[0])
                        writer.writerow([name, kind, mode, trial, size, *timing])
        for mode, times in samples.items():
            ns = median(times)
            print(f"{name:7} {kind:8} {mode:12} {size:6} lines {ns/1e6:7.3f} ms "
                  f"{size*1e9/ns:9.0f} LOC/s ({lines*1e9/ns:.0f} excluding signatures)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiny", type=Path)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--baseline", type=Path, action="append", default=[],
                        help="compare demand with this older tiny-core (repeat for more revisions)")
    parser.add_argument("--mixed", action="store_true", help="insert one unused function with a local binding")
    parser.add_argument("--unused", type=int, nargs="?", const=0, metavar="COUNT",
                        help="append unused definitions, by default one per body line before main!")
    parser.add_argument("--cpu", type=int, default=max(os.sched_getaffinity(0)))
    parser.add_argument("--levels", type=int, choices=range(1, 17), default=13)
    cases = parser.add_mutually_exclusive_group()
    cases.add_argument("--arity", type=int, choices=range(2, 9), help="add scalar parameters to every function")
    cases.add_argument("--traversals", action="store_true", help="compare unused, repeated and nearly matching folds")
    cases.add_argument("--bindings", action="store_true", help="bind two locals in every body")
    cases.add_argument("--lambdas", action="store_true", help="pass a capturing lambda at every leaf")
    cases.add_argument("--callbacks", action="store_true", help="exercise two calls per specialization of apply")
    parser.add_argument("--runs", type=int, default=27)
    args = parser.parse_args()
    if args.unused is not None and args.unused < 0:
        parser.error("--unused requires a nonnegative count")
    if args.runs < 1:
        parser.error("--runs must be positive")
    os.sched_setaffinity(0, {args.cpu})
    with TemporaryDirectory() as work, args.csv.open("w", newline="") as stream:
        args.timer = Path(work) / "timer"
        run(["cc", "-O2", "-x", "c", "-", "-o", args.timer], input=MEASURE, text=True, check=True)
        writer = csv.writer(stream)
        writer.writerow("case,types,mode,trial,lines,wall_ns,cpu_ns,rss_kib".split(","))
        if args.arity:
            params = "(" + ", ".join(["Int"] * args.arity) + ")"
            for case in ("scalar", "bindings"):
                compare(args, writer, f"{case}{args.arity}", scalar(args.levels, case, args.arity), params)
            return
        if args.traversals:
            for name, workload in traversals(args.levels):
                compare(args, writer, name, workload, "Int")
            return
        if args.callbacks:
            compare(args, writer, "apply", callbacks(args.levels), "Int")
            return
        if args.bindings or args.lambdas:
            case = "bindings" if args.bindings else "lambdas"
            compare(args, writer, case, scalar(args.levels, case), "Int")
            return
        compare(args, writer, "scalar", scalar(args.levels), "Int")
        compare(args, writer, "tree", scaled(args.levels), "Tree")


if __name__ == "__main__":
    main()
