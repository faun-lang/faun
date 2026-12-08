"""Add up what `faun emit residue` counts over the ratchet suite, the probes
and any further folders of programs, and print a table for each group: a
row for each pass, a column for each kind of leftover.

    python3 tools/residue/audit.py [--target NAME] [--passes] [--worst KIND] [FOLDER ...]

A FOLDER is searched for `main.fn` files, such as a checkout of
faun-lang/examples' `benchmarks`."""

import argparse
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GROUPS = {
    "suite": ["crates/frontend/examples/benchmarks-game", "eval/workloads"],
    "probes": ["probes"],
}
# The stages the task of a pass ends at: lowering, the first schedule, what
# legalization wrote, the second schedule, and what a target is given.
MILESTONES = ["lower", "accumulate", "legalize", "final-prune", "rotate"]


def counted(faun, target, source):
    """A program's rows: each pass's name and its counts by kind."""
    command = [faun, "emit", "residue", source]
    if target:
        command += ["--target", target]
    ran = subprocess.run(command, capture_output=True, text=True)
    if ran.returncode != 0:
        return source, None, ran.stderr.strip().splitlines()[:1]
    header, *rows = [line.split("\t") for line in ran.stdout.splitlines()]
    return source, header[1:], {row[0]: [int(n) for n in row[1:]] for row in rows}


def table(kinds, passes, totals):
    """Kinds down the side and passes across, since the kinds are many."""
    width = max(len(kind) for kind in kinds)
    lines = [" " * width + "".join(f" {name:>14}" for name in passes)]
    for at, kind in enumerate(kinds):
        cells = "".join(f" {totals[name][at]:>14}" for name in passes)
        lines.append(f"{kind:<{width}}{cells}")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("folders", nargs="*", type=Path)
    parser.add_argument("--faun", default=ROOT / "target/release/faun")
    parser.add_argument("--target")
    parser.add_argument("--passes", action="store_true", help="every pass")
    parser.add_argument("--worst", metavar="KIND", help="list programs by a kind")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()

    groups = {
        name: [ROOT / folder for folder in folders] for name, folders in GROUPS.items()
    }
    for folder in args.folders:
        groups[folder.name] = [folder]
    pool = ThreadPoolExecutor(args.jobs)
    for group, folders in groups.items():
        sources = sorted(s for folder in folders for s in folder.glob("*/main.fn"))
        results = list(pool.map(lambda s: counted(args.faun, args.target, s), sources))
        failed = [(source, rows) for source, kinds, rows in results if kinds is None]
        built = [(source, kinds, rows) for source, kinds, rows in results if kinds]
        if not built:
            sys.exit(f"{group}: no program compiled: {failed[:1]}")
        kinds = built[0][1]
        passes = list(built[0][2]) if args.passes else MILESTONES
        totals = {
            name: [
                sum(rows[name][at] for _, _, rows in built) for at in range(len(kinds))
            ]
            for name in passes
        }
        print(f"## {group}: {len(built)} programs\n")
        print(table(kinds, passes, totals))
        for source, why in failed:
            print(f"not compiled: {source.parent.name}: {' '.join(why)}")
        if args.worst:
            at = kinds.index(args.worst)
            ranked = sorted(built, key=lambda b: -b[2][passes[-1]][at])
            print(f"\nmost {args.worst} after {passes[-1]}:")
            for source, _, rows in ranked[:10]:
                print(f"  {rows[passes[-1]][at]:>6}  {source.parent.name}")
        print()


if __name__ == "__main__":
    main()
