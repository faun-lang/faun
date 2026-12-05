"""Print a Rust file with every comment removed, to prove an edit touched comments only.

Usage: code_only.py FILE
"""

import sys


def strip(src: str) -> str:
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        two = src[i : i + 2]
        if two == "//":
            while i < n and src[i] != "\n":
                i += 1
        elif two == "/*":
            depth, i = 1, i + 2
            while i < n and depth:
                if src[i : i + 2] == "/*":
                    depth, i = depth + 1, i + 2
                elif src[i : i + 2] == "*/":
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i : j + 1])
            i = j + 1
        elif (
            c == "r"
            and i + 1 < n
            and src[i + 1] in '#"'
            and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_"))
        ):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes, j = hashes + 1, j + 1
            if j < n and src[j] == '"':
                end = src.find('"' + "#" * hashes, j + 1)
                end = n if end < 0 else end + 1 + hashes
                out.append(src[i:end])
                i = end
            else:
                out.append(c)
                i += 1
        elif c == "'":
            # A character literal closes within a few characters; a lifetime does not close.
            j = i + 1
            if j < n and src[j] == "\\":
                k = src.find("'", j + 2)
                if 0 < k <= i + 12:
                    out.append(src[i : k + 1])
                    i = k + 1
                    continue
            elif j + 1 < n and src[j + 1] == "'":
                out.append(src[i : j + 2])
                i = j + 2
                continue
            out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    # Whitespace left where comments were is not code.
    return "\n".join(
        line.rstrip() for line in "".join(out).splitlines() if line.strip()
    )


if __name__ == "__main__":
    sys.stdout.write(strip(open(sys.argv[1]).read()) + "\n")
