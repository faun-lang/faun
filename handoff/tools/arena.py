#!/usr/bin/env python3
"""arena.py COMMIT[:LABEL]... : write languages.toml of the timing worktree: C, then each compiler as a language g00, g01, ..."""
import re, subprocess, sys
from pathlib import Path
S = Path(__file__).resolve().parent
W = Path("/vault/repos/.worktrees/benchmarks/timing")
text = subprocess.run(["git", "show", "HEAD:languages.toml"], cwd=W, capture_output=True, text=True, check=True).stdout
head = text[:text.index("[languages.cpp]")]
out = [head]
for at, name in enumerate(sys.argv[1:]):
    new = "-" in name or name in ("merge", "again", "2a2eb3ea4", "fa2855083")
    source = "main.fn" if new else "main_std.fn"
    binary = S / "bin" / f"faun-{name}"
    assert binary.exists(), binary
    out.append(f'''[languages.g{at:02}]
name = "{name}"
source = "{source}"
comment = "#"
checks = "expect"
build = ["{binary}", "build", "{source}", "-o", "{{output}}"]
version = ["echo", "{name}"]

''')
(W / "languages.toml").write_text("".join(out))
print(" ".join(["c", *(f"g{at:02}" for at in range(len(sys.argv) - 1))]))
