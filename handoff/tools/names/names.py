#!/usr/bin/env python3
"""names.py list FILES...            places that bind a name again (and locals named as a top-level definition)
names.py rename FILE LINE NAME NEW   rename the binding of NAME made on LINE (1-based), and each use of it
names.py batch FILE < lines "LINE NAME NEW [NTH|KIND]"  the same, many at once, by lines of the file as it is
names.py same OLD NEW                whether two files are one program but for the names of locals"""
import subprocess, sys, re, os
import xml.etree.ElementTree as ET
from pathlib import Path
# tree-sitter's command and the folder of Faun's grammar for it; a C compiler must be on the PATH, to build the grammar once
GRAMMAR = os.environ.get("FAUN_GRAMMAR", "/home/user/faun/editors/tree-sitter-faun")
TS = os.environ.get("TREE_SITTER", "tree-sitter")

def parse(paths):
    env = dict(os.environ)
    out = []
    for i in range(0, len(paths), 100):
        r = subprocess.run([TS, "parse", "-p", GRAMMAR, "-x", *map(str, paths[i:i+100])], capture_output=True, env=env)
        text = r.stdout.decode("utf8", "replace")
        text = re.sub("[\x00-\x08\x0b\x0c\x0e-\x1f]", "?", text)
        for m in re.finditer(r'<source name="([^"]*)">(.*?)</source>', text, re.S):
            body = m[2].strip()
            out.append((m[1], ET.fromstring(body)))
    return out

class Binding:
    def __init__(self, name, kind): self.name, self.kind, self.defs, self.refs, self.again = name, kind, [], [], None
def pos(e): return int(e.get("srow")), int(e.get("scol"))
def text(e): return (e.text or "").strip()
def kids(e): return [c for c in e if c.tag != "comment"]
def field(e, name): return next((c for c in e if c.get("field") == name), None)

class Resolver:
    def __init__(self): self.bindings, self.order = [], []
    def bind(self, e, scope, kind, pun=False, alt=None):
        name = text(e)
        if alt and name in alt and name not in scope: b = alt[name]
        else:
            b = Binding(name, kind); b.again = scope.get(name); self.bindings.append(b)
        b.defs.append((pos(e), pun)); self.order.append((pos(e), b))
        return {**scope, name: b}
    def ref(self, e, scope, pun=False):
        b = scope.get(text(e))
        if b: b.refs.append((pos(e), pun)); self.order.append((pos(e), b))
    def pattern(self, e, scope, kind, alt=None):
        t = e.tag
        if t in ("identifier", "effect_identifier"): return self.bind(e, scope, kind, alt=alt)
        if t == "equal_pattern": self.ref(field(e, "name"), scope); return scope
        if t == "is_expression":
            scope = self.pattern(field(e, "value"), scope, kind, alt)
            return self.pattern(field(e, "pattern"), scope, kind, alt)
        if t == "binary_expression":
            left = self.pattern(field(e, "left"), scope, kind, alt)
            new = {n: b for n, b in left.items() if scope.get(n) is not b}
            self.pattern(field(e, "right"), scope, kind, {**(alt or {}), **new})
            return left
        if t == "call_expression":
            for c in kids(field(e, "arguments")): scope = self.pattern(c, scope, kind, alt)
            return scope
        if t == "field":
            v = field(e, "value")
            if v is not None: return self.pattern(v, scope, kind, alt)
            return self.bind(field(e, "name"), scope, kind, pun=True, alt=alt)
        if t in ("tuple", "list", "record", "rest", "block"):
            for c in kids(e): scope = self.pattern(c, scope, kind, alt)
        return scope
    def condition(self, e, scope):
        t = e.tag
        if t == "tuple" and len(kids(e)) == 1: return self.condition(kids(e)[0], scope)
        if t == "is_expression":
            self.expr(field(e, "value"), scope); p = field(e, "pattern")
            if p.tag == "arms": self.arms(p, scope); return scope
            return self.pattern(p, scope, "is")
        if t == "binary_expression":
            op = "".join((c.tail or "") for c in e).strip()
            left = self.condition(field(e, "left"), scope)
            if op == "&": return self.condition(field(e, "right"), left)
            if op == "|":
                new = {n: b for n, b in left.items() if scope.get(n) is not b}
                self.alt = new
                right = self.or_right(field(e, "right"), scope, new)
                return {**scope, **{n: b for n, b in new.items() if right.get(n) is b}}
            self.expr(field(e, "right"), scope); return scope
        self.expr(e, scope); return scope
    def or_right(self, e, scope, alt):
        # what both sides bind is one binding
        n = len(self.bindings); right = self.condition(e, scope)
        for name, b in list(right.items()):
            if scope.get(name) is not b and name in alt:
                a = alt[name]; a.defs += b.defs; a.refs += b.refs; self.bindings.remove(b)
                self.order = [(p, a if x is b else x) for p, x in self.order]; right[name] = a
        return right
    def choice(self, e, scope):
        for c in kids(e):
            if c.tag == "guard": self.expr(field(c, "value"), self.condition(field(c, "condition"), scope))
            elif c.tag == "otherwise": self.expr(field(c, "value"), scope)
    def arms(self, e, scope):
        for arm in kids(e):
            s = self.pattern(field(arm, "pattern"), scope, "arm")
            for n in ("value", "leave"):
                if field(arm, n) is not None: self.expr(field(arm, n), s)
            self.choice(arm, s)
    def expr(self, e, scope):
        t = e.tag
        if t in ("identifier", "effect_identifier"): self.ref(e, scope)
        elif t in ("is_expression", "binary_expression"): self.condition(e, scope)
        elif t == "if_expression": self.choice(e, scope)
        elif t == "lambda":
            s = scope
            for p in kids(field(e, "parameters")): s = self.pattern(p, s, "lambda")
            self.expr(field(e, "body"), s)
        elif t == "field_expression": self.expr(field(e, "value"), scope)
        elif t == "section_receiver": pass
        elif t == "field":
            v = field(e, "value")
            if v is not None: self.expr(v, scope)
            else: self.ref(field(e, "name"), scope, pun=True)
        elif t == "block":
            for line in kids(e):
                if line.tag == "binding":
                    self.expr(field(line, "value"), scope)
                    scope = self.pattern(field(line, "pattern"), scope, "=")
                elif line.tag == "else_line":
                    s = self.condition(field(line, "condition"), scope)
                    self.expr(field(line, "otherwise"), scope); scope = s
                elif line.tag == "if_line":
                    self.expr(field(line, "leave"), self.condition(field(line, "condition"), scope))
                else: self.expr(line, scope)
        elif t in ("constraints",): pass
        else:
            for c in kids(e): self.expr(c, scope)
    def lines(self, e):
        for line in kids(e):
            if line.tag == "clause":
                scope = {}; head = field(line, "head")
                if head.tag == "call_expression":
                    for p in kids(field(head, "arguments")): scope = self.pattern(p, scope, "head")
                if field(line, "body") is not None: self.expr(field(line, "body"), scope)
                self.choice(line, scope)
            elif line.tag == "value": self.expr(field(line, "value"), {})
            elif line.tag == "expect": self.expr(kids(line)[0], {})
            elif line.tag == "signature":
                for c in line:
                    if c.tag == "methods": self.lines(c)
def tops(e):
    names, members = set(), set()
    for line in e.iter():
        if line.tag in ("clause", "value", "signature"):
            h = field(line, "head") if line.tag == "clause" else field(line, "name")
            if h.tag == "call_expression": h = field(h, "function")
            (names if line in list(e) else members).add(text(h))
        if line.tag == "import":
            for x in line.iter("exposure"):
                names.add(text(field(x, "alias") if field(x, "alias") is not None else field(x, "name")))
    return names, members
def resolve(tree): r = Resolver(); r.lines(tree); return r

def listing(paths):
    count = {}
    for name, tree in parse(paths):
        src = Path(name).read_bytes().decode().split("\n")
        errors = sum(1 for x in tree.iter() if x.tag in ("ERROR",))
        if errors: print(f"{name}: does not parse")
        names, members = tops(tree)
        for b in resolve(tree).bindings:
            (row, col), _ = b.defs[0]
            if b.again is not None:
                count[b.kind] = count.get(b.kind, 0) + 1
                print(f"{name}:{row+1}: [{b.kind}] {b.name}  (from {b.again.defs[0][0][0]+1})\t{src[row].strip()[:110]}")
            elif b.name in names or b.name in members:
                k = ("top " if b.name in names else "member ") + b.kind
                count[k] = count.get(k, 0) + 1
                if "-t" in sys.argv: print(f"{name}:{row+1}: [{k}] {b.name}\t{src[row].strip()[:110]}")
    print(count, file=sys.stderr)

def rename(path, jobs):
    path = Path(path); [(_, tree)] = parse([path]); r = resolve(tree); edits = {}
    for job in jobs:
        line, old, new = int(job[0]), job[1], job[2]; pick = job[3] if len(job) > 3 else '1'
        found = [b for b in r.bindings if b.name == old and any(p[0] == line - 1 for p, _ in b.defs)]
        nth = 1
        if pick.isdigit(): nth = int(pick)
        else: found = [b for b in found if b.kind[0] == pick[0]]
        if len(found) < nth or (len(found) > 1 and (len(job) < 4 or not pick.isdigit())): sys.exit(f"{path}:{line}: {len(found)} bindings of {old}")
        b = found[nth - 1]
        for (row, col), pun in b.defs + b.refs: edits[row, col] = (old, f"{old}: {new}" if pun else new)
    rows = path.read_bytes().split(b"\n")
    for (row, col), (old, new) in sorted(edits.items(), reverse=True):
        l = rows[row]; o = old.encode(); assert l[col:col+len(o)] == o, (row, col, l)
        rows[row] = l[:col] + new.encode() + l[col+len(o):]
    path.write_bytes(b"\n".join(rows))

def normal(path):
    """The program's tokens, each local as its number, puns written out."""
    [(_, tree)] = parse([path]); r = resolve(tree); ids, at = {}, {}
    for p, b in sorted(r.order, key=lambda x: x[0]): at[p] = ids.setdefault(b, len(ids))
    out = []
    def walk(e):
        if e.tag == "comment": return
        t = text(e)
        if e.tag in ("identifier", "effect_identifier") and pos(e) in at and not list(e): t = f"%{at[pos(e)]}"
        if e.tag == "field" and field(e, "value") is None:
            n = field(e, "name"); out.append(text(n) + ":"); out.append("identifier " + (f"%{at[pos(n)]}" if pos(n) in at else text(n))); return
        if e.tag == "field":
            out.append(".".join(text(c) for c in e if c.get("field") == "name") + ":"); walk(field(e, "value")); return
        out.append(e.tag + " " + " ".join(t.split()) if not list(e) else " ".join(t.split()))
        for c in e: walk(c); out.append(" ".join((c.tail or "").split()).replace(",", ""))
    walk(tree); return [o for o in out if o]
if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if x != "-t"]
    if a[0] == "list": listing(a[1:])
    elif a[0] == "rename": rename(a[1], [a[2:]])
    elif a[0] == "batch": rename(a[1], [l.split() for l in sys.stdin if l.strip()])
    elif a[0] == "same":
        x, y = normal(a[1]), normal(a[2]); print("same" if x == y else "DIFFERENT"); sys.exit(x != y)
