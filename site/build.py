#!/usr/bin/env python3
"""Give Zola the data its generated pages show.

    build.py

Writes site/data.json, which is not committed: the examples, from the
everyday suite of faun-lang/benchmarks, the flake's `benchmarks` input,
named in FAUN_BENCHMARKS; the home page's samples, from this repository's
examples; and the history, from the counts in target/counts. The pages
themselves are in site/content, and the standard library's are `faun
docs`' own, which the justfile writes beside them."""

import json
import re
import sys
import tomllib
from pathlib import Path

FAUN = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(FAUN / "history"))

from history import PROGRAMS, ROOT as BENCHMARKS, folder_of  # noqa: E402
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
    return [
        {
            "name": f"{name}.fn",
            "html": highlighted((FAUN / "examples" / f"{name}.fn").read_text(), "faun"),
            "source": f"{REPOSITORY}/blob/main/examples/{name}.fn",
        }
        for name in SAMPLES
    ]


def main():
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    programs = {
        program: title_and_body((folder_of(program) / "README.md").read_text())[0]
        for program in PROGRAMS
        if program.partition("/")[0] in ("everyday", "benchmarks-game")
    }
    data = {
        "repository": REPOSITORY,
        "benchmarks": BENCHMARKS_SITE,
        "examples": examples(),
        "samples": samples(),
        "history": history(programs),
    }
    (SITE / "data.json").write_text(json.dumps(data, indent=1) + "\n")


if __name__ == "__main__":
    main()
