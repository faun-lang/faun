#!/usr/bin/env python3
"""Give Zola the data its generated pages show.

    build.py

Writes site/data.json, which is not committed: the examples, from the
everyday suite of faun-lang/benchmarks; the home page's samples, from this
repository's examples; and the history, from the counts in target/counts.
The pages themselves are in site/content, and the standard library's are
`faun docs`' own, which the justfile writes beside them.

The benchmarks are a checkout named in FAUN_BENCHMARKS, or beside this one
at ../benchmarks, whose scripts also colour the source and read the counts.
The Site workflow clones one only to publish: without one, as in a pull
request's check, the examples and the history are left empty and the
samples plain."""

import html
import json
import os
import re
import sys
import tomllib
from pathlib import Path

FAUN = Path(__file__).resolve().parent.parent
BENCHMARKS = Path(os.environ.get("FAUN_BENCHMARKS", FAUN.parent / "benchmarks"))
FOUND = (BENCHMARKS / "bench.py").exists()
sys.path.insert(0, str(FAUN / "history"))

if FOUND:
    from history import PROGRAMS, folder_of  # noqa: E402
    from history_data import history  # noqa: E402
    from bench import LANGUAGES, lines_of_code  # noqa: E402
    from highlight import highlighted  # noqa: E402

SITE = FAUN / "site"
REPOSITORY = "https://github.com/faun-lang/faun"
BENCHMARKS_SITE = "https://faun-lang.github.io/benchmarks"
BENCHMARKS_REPOSITORY = "https://github.com/faun-lang/benchmarks"
SUITE = "everyday"
# The examples the home page shows, whole and in this order.
SAMPLES = ("greeting", "fizzbuzz")
LINK = re.compile(r"(\]\()(?!https?:|#|mailto:)([^)\s]+)(\))")


def title_and_body(text):
    """A README's title, and the rest."""
    heading, _, body = text.partition("\n")
    return heading.removeprefix("# ").strip(), body.lstrip("\n")


def examples():
    """The everyday programs, by topic: each one's README and Faun source."""
    suite = tomllib.loads((BENCHMARKS / "suites" / SUITE / "suite.toml").read_text())
    faun = LANGUAGES["faun"]
    topics = {}
    for name, spec in suite["programs"].items():
        folder = folder_of(f"{SUITE}/{name}")
        title, readme = title_and_body((folder / "README.md").read_text())
        source = (folder / faun["source"]).read_text()
        # The header comment says what the README has said already.
        shown = source.splitlines(keepends=True)
        while shown and shown[0].startswith(faun["comment"]):
            shown.pop(0)
        shown = "".join(shown).lstrip("\n")
        # Links in a README lead to the benchmarks' repository.
        at = folder.relative_to(BENCHMARKS).as_posix()
        readme = LINK.sub(
            lambda m: f"{m[1]}{BENCHMARKS_REPOSITORY}/blob/main/{at}/{m[2]}{m[3]}",
            readme,
        )
        topics.setdefault(spec["topic"], []).append(
            {
                "id": name,
                "title": title,
                "readme": readme,
                "lines": lines_of_code(source, faun["comment"]),
                "html": highlighted(shown, "faun"),
                "source": f"{BENCHMARKS_REPOSITORY}/blob/main/{at}/{faun['source']}",
                "compare": f"{BENCHMARKS_SITE}/{SUITE}/{name}/",
            }
        )
    return [
        {
            "id": re.sub(r"[^a-z0-9]+", "-", topic.lower()),
            "name": topic,
            "programs": found,
        }
        for topic, found in topics.items()
    ]


def samples():
    """The home page's programs, from examples/."""
    colour = highlighted if FOUND else lambda source, _: html.escape(source)
    return [
        {
            "name": f"{name}.fn",
            "html": colour((FAUN / "examples" / f"{name}.fn").read_text(), "faun"),
            "source": f"{REPOSITORY}/blob/main/examples/{name}.fn",
        }
        for name in SAMPLES
    ]


def main():
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    data = {
        "repository": REPOSITORY,
        "benchmarks": BENCHMARKS_SITE,
        "examples": [],
        "samples": samples(),
        "history": None,
    }
    if FOUND:
        programs = {
            program: title_and_body((folder_of(program) / "README.md").read_text())[0]
            for program in PROGRAMS
            if program.partition("/")[0] in ("everyday", "benchmarks-game")
        }
        data["examples"] = examples()
        data["history"] = history(programs)
    else:
        print(f"no benchmarks at {BENCHMARKS}: the examples and history are empty")
    (SITE / "data.json").write_text(json.dumps(data, indent=1) + "\n")


if __name__ == "__main__":
    main()
