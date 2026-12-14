#!/usr/bin/env python3
"""Give Zola the site's pages, from the files that already hold them.

    build.py COMMIT     the site of this checkout, its source links at COMMIT

Writes site/content and site/data.json, none of it committed:

- the overview, from README.md;
- the guide, from the language notes in docs/language, in the order of the
  reading map in docs/README.md;
- the examples, from the everyday suite of faun-lang/benchmarks, the flake's
  `benchmarks` input, named in FAUN_BENCHMARKS;
- the history, from the counts in target/counts.

The standard library's pages are `faun docs`' own, which the justfile writes
beside Zola's."""

import json
import re
import shutil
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
CONTENT = SITE / "content"
REPOSITORY = "https://github.com/faun-lang/faun"
BENCHMARKS_SITE = "https://faun-lang.github.io/benchmarks"
BENCHMARKS_REPOSITORY = "https://github.com/faun-lang/benchmarks"
SUITE = "everyday"
# A fenced block of Faun, which the notes mark as Ruby for GitHub to colour.
FAUN_BLOCK = re.compile(r"^```ruby[^\n]*\n(.*?)^```\n", re.M | re.S)
LINK = re.compile(r"(\]\()(?!https?:|#|mailto:)([^)\s]+)(\))")


def front(**fields):
    lines = []
    extra = fields.pop("extra", {})
    for key, value in fields.items():
        lines.append(f"{key} = {json.dumps(value)}")
    if extra:
        lines.append("[extra]")
        lines += [f"{key} = {json.dumps(value)}" for key, value in extra.items()]
    return "+++\n" + "\n".join(lines) + "\n+++\n"


def split_heading(text):
    """A note's title, and the rest."""
    heading, _, body = text.partition("\n")
    return heading.removeprefix("# ").strip(), body.lstrip("\n")


def coloured(match):
    """A block of Faun as coloured HTML, which Zola passes through."""
    code = highlighted(match[1], "faun")
    return f'<pre class="faun"><code>{code}</code></pre>\n'


def anchored(body):
    """Each heading with the anchor GitHub gives it, which the notes' links
    name, where Zola would give another."""
    seen = {}
    lines, fenced = [], False
    for line in body.split("\n"):
        if line.startswith("```"):
            fenced = not fenced
        heading = re.match(r"(#{1,6} )(.*)", line)
        if heading and not fenced:
            slug = re.sub(r"[^\w\- ]", "", heading[2].lower()).replace(" ", "-")
            count = seen.get(slug, 0)
            seen[slug] = count + 1
            line += " {#" + (f"{slug}-{count}" if count else slug) + "}"
        lines.append(line)
    return "\n".join(lines)


class Pages:
    """Where each Markdown file of this repository is shown on the site, so
    that a link to one leads to its page, and a link to any other file to
    the file on GitHub at the commit built."""

    def __init__(self, commit):
        self.commit = commit
        self.shown = {}

    def show(self, source, page):
        self.shown[source.resolve()] = page

    def link(self, source, target):
        path, _, anchor = target.partition("#")
        found = (source.parent / path).resolve() if path else source.resolve()
        if found in self.shown:
            return f"@/{self.shown[found]}" + (f"#{anchor}" if anchor else "")
        if found == (FAUN / "std/README.md").resolve():
            return "/std/"
        at = found.relative_to(FAUN).as_posix()
        kind = "tree" if found.is_dir() else "blob"
        return f"{REPOSITORY}/{kind}/{self.commit}/{at}" + (
            f"#{anchor}" if anchor else ""
        )

    def rewrite(self, source, body):
        body = anchored(FAUN_BLOCK.sub(coloured, body))
        return LINK.sub(lambda m: m[1] + self.link(source, m[2]) + m[3], body)


def reading_map():
    """The guide's sections, each a heading of the reading map and the
    language notes it links to, in its order."""
    text = (FAUN / "docs/README.md").read_text()
    text = text.partition("## Reading map")[2].partition("\n## ")[0]
    sections = []
    for part in re.split(r"^### ", text, flags=re.M)[1:]:
        heading, _, rest = part.partition("\n")
        # "`language/values/`: what exists" is shown as "What exists".
        heading = re.sub(r"^`[^`]*`:\s*", "", heading).strip()
        notes = [path for path in re.findall(r"\]\((language/[^)#]+\.md)", rest)]
        if notes:
            sections.append((heading[0].upper() + heading[1:], notes))
    return sections


def guide(pages):
    """A page for each language note, and the guide's own page listing them."""
    sections = reading_map()
    for _, notes in sections:
        for note in notes:
            page = "guide/" + note.removeprefix("language/")
            # A folder's README is the folder's page.
            if page.endswith("/README.md"):
                page = page.removesuffix("/README.md") + ".md"
            pages.show(FAUN / "docs" / note, page)
    listed = []
    weight = 0
    for heading, notes in sections:
        entries = []
        for note in notes:
            source = FAUN / "docs" / note
            title, body = split_heading(source.read_text())
            weight += 1
            page = CONTENT / pages.shown[source.resolve()]
            page.parent.mkdir(parents=True, exist_ok=True)
            page.write_text(
                front(
                    title=title,
                    weight=weight,
                    template="page.html",
                    extra={"source": f"docs/{note}"},
                )
                + pages.rewrite(source, body)
            )
            entries.append({"title": title, "page": pages.shown[source.resolve()]})
        listed.append({"heading": heading, "notes": entries})
    # Folders Zola needs as sections, which show nothing of their own.
    for folder in {p.parent for p in (CONTENT / "guide").rglob("*.md")}:
        index = folder / "_index.md"
        if folder != CONTENT / "guide" and not index.exists():
            index.write_text(front(render=False))
    intro = (FAUN / "docs/README.md").read_text().partition("\n## ")[0]
    _, intro = split_heading(intro)
    (CONTENT / "guide/_index.md").write_text(
        front(title="Guide", template="guide.html", sort_by="weight")
        + pages.rewrite(FAUN / "docs/README.md", intro)
    )
    return listed


def examples():
    """The everyday programs, by topic: each one's README and Faun source."""
    suite = tomllib.loads((BENCHMARKS / "suites" / SUITE / "suite.toml").read_text())
    faun = LANGUAGES["faun"]
    topics = {}
    for name, spec in suite["programs"].items():
        folder = folder_of(f"{SUITE}/{name}")
        title, readme = split_heading((folder / "README.md").read_text())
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


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    pages = Pages(sys.argv[1])
    shutil.rmtree(CONTENT, ignore_errors=True)
    CONTENT.mkdir()
    pages.show(FAUN / "README.md", "overview.md")
    pages.show(FAUN / "docs/README.md", "guide/_index.md")
    sections = guide(pages)
    readme = (FAUN / "README.md").read_text()
    _, body = split_heading(readme)
    (CONTENT / "overview.md").write_text(
        front(title="Overview", template="page.html", extra={"source": "README.md"})
        + pages.rewrite(FAUN / "README.md", body)
    )
    (CONTENT / "_index.md").write_text(front(template="index.html"))
    (CONTENT / "examples.md").write_text(
        front(title="Examples", template="examples.html")
    )
    (CONTENT / "history.md").write_text(front(title="History", template="history.html"))
    programs = {
        program: split_heading((folder_of(program) / "README.md").read_text())[0]
        for program in PROGRAMS
        if program.partition("/")[0] in ("everyday", "benchmarks-game")
    }
    data = {
        "repository": REPOSITORY,
        "benchmarks": BENCHMARKS_SITE,
        "summary": body.partition("\n\n")[0].replace("\n", " "),
        "guide": sections,
        "examples": examples(),
        "history": history(programs),
    }
    (SITE / "data.json").write_text(json.dumps(data, indent=1) + "\n")


if __name__ == "__main__":
    main()
