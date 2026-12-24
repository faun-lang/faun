"""List names bound again in the Faun inside Rust strings and Markdown blocks. Output: file:line-of-chunk: ..."""
import re, sys, os, subprocess
from pathlib import Path
import names
out = Path("chunks"); out.mkdir(exist_ok=True)
for f in out.iterdir(): f.unlink()
where = {}
def add(path, line, text):
    n = f"c{len(where):05}.fn"; (out / n).write_text(text); where[n] = (path, line)
root = Path(sys.argv[1])
files = subprocess.run(["git", "-C", root, "ls-files"], capture_output=True, text=True).stdout.split("\n")
for f in files:
    if f.endswith((".md", ".html", ".toml", ".py", ".txt")):
        t = (root / f).read_text(errors="replace")
        for m in re.finditer(r"^( *)```(ruby|faun)?[^\n]*\n(.*?)^ *```", t, re.S | re.M):
            add(f, t.count("\n", 0, m.start(3)) + 1, re.sub("^" + m[1], "", m[3], flags=re.M))
    if f.endswith(".rs"):
        t = (root / f).read_text()
        for m in re.finditer(r'r(#*)"(.*?)"\1|b?"((?:[^"\\]|\\.)*)"|\'(?:[^\'\\]|\\.)\'|//[^\n]*', t, re.S):
            s = m[2] if m[2] is not None else m[3]
            if s is None: continue
            if m[3] is not None:
                s = re.sub(r"\\\n\s*", "", s)
                s = s.replace("\\n", "\n").replace('\\"', '"').replace("\\t", " ").replace("\\\\", "\\")
            if "=" in s or "->" in s or "|" in s:
                if len(s) > 8: add(f, t.count("\n", 0, m.start()) + 1, s.replace("{{","{").replace("}}","}") if "format!(" in t[max(0,m.start()-60):m.start()] else s)
paths = sorted(out.iterdir()); hits = bad = 0
for name, tree in names.parse(paths):
    if any(x.tag == "ERROR" for x in tree.iter()): bad += 1
    f, line = where[Path(name).name]; rows = Path(name).read_text().split("\n")
    try: found = names.resolve(tree).bindings
    except AttributeError: print(f"{f}:{line}: ?? cannot resolve"); continue
    for b in found:
        if b.again is not None:
            (r, c), _ = b.defs[0]; hits += 1
            print(f"{f}:{line + r}: [{b.kind}] {b.name}\t{rows[r].strip()[:100]}")
print(hits, "hits;", len(paths), "chunks;", bad, "with errors", file=sys.stderr)
