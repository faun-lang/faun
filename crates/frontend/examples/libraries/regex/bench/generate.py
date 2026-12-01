#!/usr/bin/env python3
"""Write what the benchmarks game's `fasta` writes for `n`, byte for byte, as
regex-redux reads it: the C program's generator, its floats single
precision as there, so the same `n` gives the same text without building
it.

    python3 generate.py 1000000 > fasta.txt"""

import struct
import sys

ALU = (
    "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGG"
    "GAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGA"
    "CCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAAT"
    "ACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCA"
    "GCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGG"
    "AGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCC"
    "AGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA"
)
IUB = ("acgtBDHKMNRSVWY", [0.27, 0.12, 0.12, 0.27] + [0.02] * 11)
HOMO_SAPIENS = (
    "acgt",
    [0.3029549426680, 0.1979883004921, 0.1975473066391, 0.3015094502008],
)
LINE = 60


def single(value):
    """`value` rounded to the nearest single-precision float."""
    return struct.unpack("f", struct.pack("f", value))[0]


def lines(text):
    """`text` broken every sixty characters."""
    return "".join(text[at : at + LINE] + "\n" for at in range(0, len(text), LINE))


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = 42
    out = [">ONE Homo sapiens alu\n"]
    out.append(lines("".join(ALU[i % len(ALU)] for i in range(n * 2))))
    for header, (symbols, probabilities), count in [
        (">TWO IUB ambiguity codes\n", IUB, n * 3),
        (">THREE Homo sapiens frequency\n", HOMO_SAPIENS, n * 5),
    ]:
        chosen = []
        for _ in range(count):
            seed = (seed * 3877 + 29573) % 139968
            value = single(single(float(seed)) / 139968)
            j = 0
            while j < len(symbols) - 1:
                value -= probabilities[j]
                if value < 0:
                    break
                j += 1
            chosen.append(symbols[j])
        out.append(header)
        out.append(lines("".join(chosen)))
    sys.stdout.write("".join(out))


if __name__ == "__main__":
    main()
