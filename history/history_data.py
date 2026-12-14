"""What the history page shows, from the compilers history.py has counted."""

from datetime import datetime
from itertools import pairwise
from statistics import geometric_mean

from bench import SIZE, Column
from history import MEASURES, entries

COUNT = [("", 1), ("thousand", 1e3), ("million", 1e6), ("billion", 1e9)]

# Each measure's name on the page, what it is, and the units it can be in.
NAMES = {
    "instructions": ("Instructions run", "What the programs do when they run.", COUNT),
    "memory": ("Memory", "The most the programs hold at once.", SIZE),
    "binary": ("Binary size", "How large the programs are.", SIZE),
    "compile_instructions": (
        "Instructions to compile",
        "What the compiler does to build them.",
        COUNT,
    ),
    "compile_memory": (
        "Memory to compile",
        "The most the compiler holds at once.",
        SIZE,
    ),
}

WIDTH, HEIGHT = 1000, 100


# What depends on the kind of machine as well as on the compiler.
BY_MACHINE = {"memory", "compile_memory"}


def comparable(before, after, program, measure):
    """Whether a compiler's count of a program can be set against the last's:
    both have it, of the same program at the same size, and, where it matters,
    from the same kind of machine."""
    if measure in BY_MACHINE and before["machine"] != after["machine"]:
        return False
    old, new = before["programs"].get(program), after["programs"].get(program)
    return bool(old and new) and old["fingerprint"] == new["fingerprint"]


def index(compilers, measure):
    """How the counts of every program together have changed, as a multiple of
    the first compiler's. Each step is the geometric mean of the programs that
    both its compilers were counted on, so that a program added, rewritten or
    taken out does not move it, and nor does a change of machine."""
    found = [1.0]
    for before, after in pairwise(compilers):
        ratios = [
            after["programs"][program][measure] / before["programs"][program][measure]
            for program in after["programs"]
            if comparable(before, after, program, measure)
        ]
        found.append(found[-1] * (geometric_mean(ratios) if ratios else 1))
    return found


def change(ratio):
    """A ratio as how much less or more it is."""
    if abs(ratio - 1) < 0.0005:
        return "no change"
    return f"{abs(ratio - 1):.1%} {'less' if ratio < 1 else 'more'}"


def line(compilers, values, write):
    """A line's points, placed by date across and from zero up. A value of None
    breaks the line."""
    times = [datetime.fromisoformat(entry["date"]).timestamp() for entry in compilers]
    first, span = times[0], (times[-1] - times[0]) or 1
    most = max(value for value in values if value is not None)
    points = [
        {
            "x": round(WIDTH * (time - first) / span, 1),
            "y": round(HEIGHT * (1 - value / most), 2),
            "value": write(value),
            "commit": entry["commit"],
            "date": entry["date"][:10],
        }
        if value is not None
        else None
        for time, value, entry in zip(times, values, compilers)
    ]
    runs, run = [], []
    for point in [*points, None]:
        if point:
            run.append(point)
        elif run:
            runs.append(" ".join(f"{p['x']},{p['y']}" for p in run))
            run = []
    return {"lines": runs, "points": [point for point in points if point]}


def program_line(compilers, program, measure, units):
    """One program's counts, from when it or the machine last changed."""
    start = len(compilers) - 1
    while start > 0 and comparable(
        compilers[start - 1], compilers[start], program, measure
    ):
        start -= 1
    values = [None] * start + [
        entry["programs"][program][measure] for entry in compilers[start:]
    ]
    column = Column(units, values)
    ratio = values[-1] / values[start]
    return {
        **line(compilers, values, column.write),
        "unit": column.unit,
        "now": column.write(values[-1]),
        "change": change(ratio),
        "ratio": ratio,
        "since": compilers[start]["date"][:10],
    }


def history(titles):
    """The history page: every measure over time, for all the programs together
    and for each. None until there are two compilers to compare."""
    compilers = entries()
    if len(compilers) < 2:
        return None
    measures = []
    for measure in MEASURES:
        label, meaning, units = NAMES[measure]
        overall = index(compilers, measure)
        programs = [
            {"program": program, "title": title, **found}
            for program, title in titles.items()
            if program in compilers[-1]["programs"]
            for found in [program_line(compilers, program, measure, units)]
        ]
        measures.append(
            {
                "id": measure.replace("_", "-"),
                "label": label,
                "meaning": meaning,
                "change": change(overall[-1]),
                "overall": line(compilers, overall, lambda value: f"{value:.3f}"),
                # The largest changes first, whichever way they went.
                "programs": sorted(
                    programs, key=lambda found: -max(found["ratio"], 1 / found["ratio"])
                ),
            }
        )
    return {
        "first": compilers[0]["date"][:10],
        "last": compilers[-1]["date"][:10],
        "compilers": len(compilers),
        "measures": measures,
        "failed": [
            {"title": titles[program], "why": why}
            for program, why in compilers[-1]["failed"].items()
            if program in titles
        ],
    }
