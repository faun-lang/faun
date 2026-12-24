"""carry.py OLD NEW THEIRS FILE... [--write]: give the locals of THEIRS/FILE the names that NEW/FILE gave those of OLD/FILE.
THEIRS may be laid out or partly written differently: its locals are found by aligning its words with those of OLD.
FAUN_GRAMMAR names the tree-sitter grammar to parse with, if THEIRS needs a newer one. Prints what needs a hand."""
import re, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent)); import names, inner
write = "--write" in sys.argv
old, new, theirs, *files = [a for a in sys.argv[1:] if a != "--write"]

def load(root, file):
    [(_, tree)] = names.parse([Path(root) / file]); r = names.resolve(tree)
    if any(x.tag == "ERROR" for x in tree.iter()): return None
    at = {}
    for b in r.bindings:
        for p, pun in b.defs + b.refs: at[p] = b
    words = []
    def walk(e):
        if e.tag == "comment": return
        if not list(e) and names.text(e): words.append((names.text(e), names.pos(e)))
        for c in e: walk(c)
    walk(tree); words.sort(key=lambda w: w[1])
    return r, at, words

def pairs(a, b):
    "bindings of a to bindings of b, by the words that define them"
    (ra, aa, wa), (rb, ab, wb) = a, b; votes = {}
    with tempfile.TemporaryDirectory() as d:
        for side, side_words in (("a", wa), ("b", wb)): Path(d, side).write_text("".join(" ".join(w[0].split()) + "\n" for w in side_words))
        marks = subprocess.run(["diff", "--unchanged-line-format==", "--old-line-format=-", "--new-line-format=+", d + "/a", d + "/b"], capture_output=True, text=True).stdout
    i = j = 0
    for mark in marks:
        if mark == "=":
            x, y = aa.get(wa[i][1]), ab.get(wb[j][1])
            if x and y: votes.setdefault(y, {}).setdefault(x, 0); votes[y][x] += 1
        i += mark != "+"; j += mark != "-"
    return {y: max(v, key=v.get) for y, v in votes.items()}

total = 0
for f in files:
    o, n, t = load(old, f), load(new, f), load(theirs, f)
    if not (o and n and t): print("DOES NOT PARSE", f); continue
    if [b.kind for b in o[0].bindings] == [b.kind for b in n[0].bindings]:
        renamed = {x: y.name for x, y in zip(o[0].bindings, n[0].bindings)}
    else: print("REWRITTEN, NOT ONLY RENAMED; left as it is:", f); continue
    match = pairs(o, t); edits = {}; rows = (Path(theirs) / f).read_bytes().split(b"\n")
    for b in t[0].bindings:
        x = match.get(b); line = b.defs[0][0][0] + 1
        if x is None or x not in renamed: print(f"UNMATCHED {f}:{line} {b.name}"); continue
        to = renamed[x]
        if to == b.name: continue
        if x.name != b.name: print(f"NAMED DIFFERENTLY {f}:{line} {b.name}, was {x.name}, ours {to}"); continue
        for p, pun in b.defs + b.refs: edits[p] = (b.name, f"{b.name}: {to}" if pun else to)
    touched = set()
    for (r, c), (a, z) in sorted(edits.items(), reverse=True):
        l = rows[r]; a = a.encode(); assert l[c:c+len(a)] == a, (f, r, l, a)
        rows[r] = l[:c] + z.encode() + l[c+len(a):]; touched.add(r)
    for r in touched: rows[r] = re.sub(rb"(?<=[{ ])(\w+): \1(?=[,}]|$)", rb"\1", rows[r])
    total += len(edits)
    if not write or not edits: continue
    was = Path(theirs) / (f + ".was"); target = Path(theirs) / f
    was.write_bytes(target.read_bytes()); target.write_bytes(b"\n".join(rows))
    plain = lambda p: [re.sub(r"^identifier (?=%)", "", w) for w in names.normal(p)]
    if plain(was) != plain(target): print("NOT THE SAME PROGRAM", f)
    was.unlink()
if write: print(inner.check([Path(theirs) / f for f in files], str))
print(total, "words changed" if write else "words would change")
