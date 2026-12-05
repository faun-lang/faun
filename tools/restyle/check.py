"""Check that a rewrite of a Rust file's comments changed nothing else.

Usage: check.py ORIGINAL EDITED

Prints one line per check. Exits with status 1 if the code changed.
"""

import re
import sys

from code_only import strip

WORDS = re.compile(
    r"\banswer(s|ed|ing)?\b|\bhand(s|ed|ing)?\b|\bstands?\b|\bgo(es)? on\b|\bwent on\b"
    r"|\bwork(ed|s|ing)? out\b|\bus(e|es|ed|ing) up\b"
    r"|\b(take|takes|taken|took|taking)\b.{0,30}\bapart\b|\bowe[sd]?\b|\bnought\b"
    r"|\bhas no say\b",
    re.IGNORECASE,
)
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_!?]*")


def comments(text):
    return [
        (n, line)
        for n, line in enumerate(text.splitlines(), 1)
        if line.lstrip().startswith("//")
    ]


def main():
    original = open(sys.argv[1]).read()
    edited = open(sys.argv[2]).read()
    same = strip(original) == strip(edited)
    print(
        "code: unchanged"
        if same
        else "code: CHANGED (undo whatever changed outside a comment)"
    )

    known = set(NAME.findall(original))
    invented = []
    for number, line in comments(edited):
        for quoted in re.findall(r"`([^`]+)`", line):
            for word in NAME.findall(quoted):
                if word not in known:
                    invented.append(
                        f"  {number}: `{quoted}` names `{word}`, which the original never mentions"
                    )
    print(f"names in backticks that the original never mentions: {len(invented)}")
    print("\n".join(invented[:20]), end="\n" if invented else "")

    left = [(n, line) for n, line in comments(edited) if WORDS.search(line)]
    print(f"comment lines still using a listed word: {len(left)}")
    for number, line in left[:60]:
        print(f"  {number}: {line.strip()}")

    wide = [n for n, line in comments(edited) if len(line) > 80]
    print(
        f"comment lines over 80 columns: {len(wide)}"
        + (f" (lines {wide[:20]})" if wide else "")
    )
    sys.exit(0 if same else 1)


if __name__ == "__main__":
    main()
