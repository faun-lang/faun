"""Regex-redux with Python's `re`, the reference the Faun program must agree with."""

import re
import sys

VARIANTS = [
    "agggtaaa|tttaccct",
    "[cgt]gggtaaa|tttaccc[acg]",
    "a[act]ggtaaa|tttacc[agt]t",
    "ag[act]gtaaa|tttac[agt]ct",
    "agg[act]taaa|ttta[agt]cct",
    "aggg[acg]aaa|ttt[cgt]ccct",
    "agggt[cgt]aa|tt[acg]accct",
    "agggta[cgt]a|t[acg]taccct",
    "agggtaa[cgt]|[acg]ttaccct",
]

SUBSTITUTIONS = [
    ("tHa[Nt]", "<4>"),
    ("aND|caN|Ha[DS]|WaS", "<3>"),
    ("a[NSt]|BY", "<2>"),
    ("<[^>]*>", "|"),
    ("\\|[^|][^|]*\\|", "-"),
]


def main():
    data = sys.stdin.buffer.read()
    sequence = re.sub(b">.*\n|\n", b"", data)
    for pattern in VARIANTS:
        print(f"{pattern} {len(re.findall(pattern.encode(), sequence))}")
    rewritten = sequence
    for pattern, replacement in SUBSTITUTIONS:
        rewritten = re.sub(pattern.encode(), replacement.encode(), rewritten)
    print(f"\n{len(data)}\n{len(sequence)}\n{len(rewritten)}")


if __name__ == "__main__":
    main()
