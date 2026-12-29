"""Compare random programs with stock Faun and shrink any that differ.

python3 tiny/fuzz.py target/release/faun target/release/tiny-core --count 1000
Add --target aarch64-linux --runner qemu-aarch64 to test another target.
Pass --save DIR to keep every program, then set CASES=DIR to check its SSA.
"""
import argparse
import random
import re
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import TimeoutExpired, run
from tempfile import TemporaryDirectory
from time import monotonic

INPUTS = (0, 1, 2, 7, 33)
# Every expression has a bound on its magnitude. A loop can then square its
# state without filling memory. SMALL bounds counts, positions and recursion.
SMALL, LARGE, HUGE = 1000, 10**40, 10**400
# tiny-core stores numbers from -2**61 up to 2**61 in a word.
EDGES = [2**61 - 1, 2**61, 2**61 + 1, 2**62, 2**63, 2**64 - 1, 2**64, 10**25]
LENGTH = 40
SCALARS = ["Nat", "Int", "Bool", "U64", "U32", "U8", "F64"]
ITEMS = ["Nat", "Int", "U64", "U8", "F64"]
LISTS = [f"List({t})" for t in ITEMS]
PAIRS = [("Nat", "Int"), ("F64", "Nat"), ("Nat", "List(Nat)"), ("U64", "F64")]
FIELDS = {"count": "Nat", "delta": "Int", "scale": "F64", "items": "List(Nat)"}


class Node:
    """An expression as text and nested expressions."""

    def __init__(self, ty, *parts, bound=0, size=0):
        self.ty, self.parts = ty, list(parts)
        self.bound, self.size = bound, size

    def __str__(self):
        return "".join(map(str, self.parts))

    def fits(self, old):
        return (self.ty == old.ty and self.bound <= old.bound
                and self.size <= old.size)


def show(ty):
    return f"({show(ty[0])}, {show(ty[1])})" if isinstance(ty, tuple) else ty


def signature(name, types, result):
    inputs = ", ".join(map(show, types))
    if len(types) > 1 or isinstance(types[0], tuple):
        inputs = f"({inputs})"
    return f"{name} : {inputs} -> {show(result)}\n"


class Generator:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.names = 0
        self.functions = []  # name, parameter types, result type
        self.items = []
        self.trees = self.rng.random() < 0.2

    def pick(self, options):
        return self.rng.choice(options)

    def name(self):
        self.names += 1
        return f"v{self.names}"

    def variable(self, ty, bound=LARGE, size=LENGTH):
        return Node(ty, self.name(), bound=bound,
                    size=size if str(ty).startswith("List") else 0)

    def type(self):
        if self.trees:
            return self.pick(["Int", "Int", "Bool", "Tree", "Tree", ("Int", "Tree")])
        return self.pick(SCALARS * 2 + LISTS + PAIRS + ["Str", "Shape"])

    def limit(self, x, bound, size=LENGTH):
        """Reduce a value to a bound that its next use can rely on."""
        if x.ty in ("Nat", "Int") and x.bound > bound:
            return Node(x.ty, "(", x, f" % {bound})", bound=bound)
        if str(x.ty).startswith("List"):
            if x.size > size:
                x = Node(x.ty, x, f".keep({size})", bound=x.bound, size=size)
            if x.ty in ("List(Nat)", "List(Int)") and x.bound > bound:
                v = self.name()
                return Node(x.ty, x, f".map(|{v}| {v} % {bound})", bound=bound, size=x.size)
        return x

    def small(self, ty, depth, scope, bound=LARGE):
        return self.limit(self.expr(ty, depth, scope), bound)

    def expr(self, ty, depth, scope):
        known = [v for v in scope if v.ty == ty]
        if known and self.rng.random() < (0.35 if depth > 0 else 0.8):
            return self.pick(known)
        if depth <= 0:
            return self.leaf(ty)
        shared = [self.conditional, self.block, self.project]
        if any(f[2] == ty for f in self.functions):
            shared += [self.call] * 3
        if not isinstance(ty, tuple) or not self.trees:
            shared.append(self.fold)
        if isinstance(ty, tuple):
            own = [self.pair]
        elif ty.startswith("List"):
            own = [self.list] * 6
        else:
            own = [getattr(self, ty.lower())] * 6
        for _ in range(9):
            if x := self.pick(shared + own)(ty, depth - 1, scope):
                return x
        return self.leaf(ty)

    def leaf(self, ty):
        if isinstance(ty, tuple):
            a, b = map(self.leaf, ty)
            return Node(ty, "(", a, ", ", b, ")", bound=LARGE, size=LENGTH)
        if ty == "Nat":
            n = self.pick([0, 1, 2, 3, 7, 8, 255, 999] * 2 + EDGES)
            return Node(ty, str(n), bound=n)
        if ty == "Int":
            n = self.pick([-999, -8, -1, 0, 1, 5, 64] * 2 + EDGES + [-n for n in EDGES])
            return Node(ty, f"({n})" if n < 0 else str(n), bound=abs(n))
        if ty == "Bool":
            return Node(ty, self.pick(["True", "False"]))
        if ty == "U64":
            return Node(ty, f"U64.wrap({self.pick([0, 1, 9, 4294967296, 9223372036854775807])})")
        if ty == "U32":
            return Node(ty, f"U32.wrap({self.pick([0, 1, 31, 65536, 4294967295])})")
        if ty == "U8":
            return Node(ty, f"U8.wrap({self.pick([0, 1, 7, 128, 255])})")
        if ty == "F64":
            return Node(ty, self.pick(["0.0", "1.0", "0.5", "2.25", "(-3.75)", "1000.125"]))
        if ty == "Str":
            return Node(ty, self.pick(['""', '"a"', '"é, ok"', '"0123456789abcdef"']))
        if ty == "Tree":
            return Node(ty, "Empty")
        if ty == "Shape":
            parts = [Node(ty, "{")]
            for field, t in FIELDS.items():
                parts += [f"{field}: ", self.leaf(t), ", "]
            return Node(ty, *parts[:-1], "}", bound=LARGE)
        item = ty[5:-1]
        parts = [self.leaf(item) for _ in range(self.rng.randrange(1, 5))]
        return self.literal(ty, parts)

    def pair(self, ty, depth, scope):
        a, b = (self.expr(t, depth, scope) for t in ty)
        return Node(ty, "(", a, ", ", b, ")", bound=max(a.bound, b.bound),
                    size=max(a.size, b.size))

    def literal(self, ty, items):
        text = [y for x in items for y in (x, ", ")][:-1]
        return Node(ty, "[", *text, "]", bound=max(x.bound for x in items), size=len(items))

    def join(self, ty, a, b, *parts):
        return Node(ty, *parts, bound=max(a.bound, b.bound), size=max(a.size, b.size))

    def conditional(self, ty, depth, scope):
        test = self.expr("Bool", depth, scope)
        a, b = self.expr(ty, depth, scope), self.expr(ty, depth, scope)
        return self.join(ty, a, b, "(if ", test, " then ", a, " else ", b, ")")

    def block(self, ty, depth, scope):
        t = self.type()
        if t == "Tree":
            return None  # tiny-core has no locals of this type.
        x = self.expr(t, depth, scope)
        if isinstance(t, tuple):
            v = [self.variable(u, x.bound) for u in t]
            pattern = f"({v[0]}, {v[1]})"
        else:
            v = [self.variable(t, x.bound, x.size)]
            pattern = str(v[0])
        body = self.expr(ty, depth, scope + v)
        return Node(ty, f"(\n{pattern} = ", x, "\n", body, "\n)", bound=body.bound,
                    size=body.size)

    def project(self, ty, depth, scope):
        for field, t in FIELDS.items():
            if t == ty and not self.trees:
                record = self.expr("Shape", depth, scope)
                return Node(ty, record, f".{field}", bound=LARGE, size=LENGTH)

    def call(self, ty, depth, scope):
        name, params, _ = self.pick([f for f in self.functions if f[2] == ty])
        parts = [f"{name}("]
        for i, t in enumerate(params):
            # The first one can count the steps of a recursion.
            count = i == 0 and t in ("Nat", "Int")
            x = self.small(t, depth, scope, SMALL) if count else self.argument(t, depth, scope)
            parts += [x, ", "]
        return Node(ty, *parts[:-1], ")", bound=LARGE, size=LENGTH)

    def argument(self, ty, depth, scope):
        if isinstance(ty, tuple):
            a, b = (self.argument(t, depth, scope) for t in ty)
            return Node(ty, "(", a, ", ", b, ")", bound=LARGE, size=LENGTH)
        return self.small(ty, depth, scope)

    def fold(self, ty, depth, scope):
        if ty in ("Bool", "Str") or isinstance(ty, tuple) and "List(Nat)" in ty:
            return None
        if self.trees:
            # A step can use a tree twice, so its size grows with each one.
            state, i = self.variable(ty), self.variable("Nat")
            init, count = self.expr(ty, depth, scope), self.rng.randrange(3)
            body = self.small(ty, min(depth, 1), [*scope, state, i])
            return Node(ty, f"List.range({count}).fold(", init, f", |{state}, {i}| ", body, ")",
                        bound=max(init.bound, body.bound))
        init = self.argument(ty, depth, scope)
        if isinstance(ty, tuple):
            state = [self.variable(t) for t in ty]
            pattern = f"({state[0]}, {state[1]})"
        else:
            state = [self.variable(ty)]
            pattern = str(state[0])
        if self.rng.random() < 0.3:
            n = self.small("Nat", depth, scope, LENGTH)
            body = self.argument(ty, depth, scope + state)
            return Node(ty, n, ".times(", init, f", |{pattern}| ", body, ")",
                        bound=LARGE, size=LENGTH)
        item = self.pick(ITEMS)
        xs = self.small(f"List({item})", depth, scope)
        x = self.variable(item)
        method = self.pick(["fold", "fold", "fold_right"])
        body = self.argument(ty, depth, scope + state + [x])
        binders = f"{pattern}, {x}" if method == "fold" else f"{x}, {pattern}"
        return Node(ty, xs, f".{method}(", init, f", |{binders}| ", body, ")",
                    bound=LARGE, size=LENGTH)

    def index(self, depth, scope):
        """Return a position, sometimes from a product that can be large."""
        if self.rng.random() < 0.5:
            return self.small("Nat", depth, scope)
        a, b, c = (self.limit(self.expr("Nat", depth - 1, scope), HUGE) for _ in range(3))
        return Node("Nat", a, " * ", b, " + ", c, bound=a.bound * b.bound + c.bound)

    def reduce(self, ty, depth, scope):
        """Reduce a list to one of its items."""
        xs = self.small(f"List({ty})", depth, scope)
        if self.rng.random() < 0.3 and ty != "F64":
            return Node(ty, xs, ".sum()", bound=xs.bound * max(1, xs.size))
        other = self.expr(ty, depth, scope)
        if self.rng.random() < 0.5:
            at = [self.pick([".first()", ".last()"])]
        else:
            at = [".get(", self.index(depth, scope), ")"]
        return Node(ty, xs, *at, ".ok_or(", other, ")", bound=max(xs.bound, other.bound))

    def arithmetic(self, ty, depth, scope):
        a, b = self.expr(ty, depth, scope), self.expr(ty, depth, scope)
        op = self.pick("+-*/%")
        if ty == "Nat" and self.rng.random() < 0.2:
            op = self.pick(["&", "|", "^", "<<", ">>"])
        a = self.limit(a, HUGE)
        if op in ("<<", ">>"):
            n = self.pick([0, 1, 3, 31, 59, 60, 61, 63, 64, 65, 130])
            bound = a.bound << n if op == "<<" else a.bound
            return Node(ty, "(", a, f" {op} {n})", bound=bound)
        b = self.limit(b, HUGE)
        bound = a.bound * b.bound if op == "*" else 2 * max(a.bound, b.bound)
        return Node(ty, "(", a, f" {op} ", b, ")", bound=bound)

    def nat(self, ty, depth, scope):
        choice = self.rng.randrange(8)
        if choice < 3:
            return self.arithmetic(ty, depth, scope)
        if choice == 3:
            return Node(ty, self.expr("Bool", depth, scope), ".to_nat()", bound=1)
        if choice == 7:
            if self.trees or self.rng.random() < 0.5:
                x = self.expr("Int", depth, scope)
                return Node(ty, x, ".abs()", bound=x.bound)
            t = self.pick(["U8", "U32", "U64"])
            return Node(ty, self.expr(t, depth, scope), ".to_nat()", bound=2**64)
        if self.trees:
            return None
        if choice == 4:
            return self.reduce(ty, depth, scope)
        if choice == 5:
            t = self.pick(LISTS)
            xs = self.small(t, depth, scope)
            if self.rng.random() < 0.5:
                return Node(ty, xs, ".size()", bound=LENGTH)
            x = self.variable(t[5:-1])
            test = self.expr("Bool", depth, scope + [x])
            return Node(ty, xs, f".count(|{x}| ", test, ")", bound=LENGTH)
        a, b = self.expr(ty, depth, scope), self.expr(ty, depth, scope)
        method = self.pick(["min", "max"])
        return self.join(ty, a, b, a, f".{method}(", b, ")")

    def int(self, ty, depth, scope):
        choice = self.rng.randrange(6)
        if choice < 3:
            return self.arithmetic(ty, depth, scope)
        if self.trees:
            if choice == 3:
                return self.arithmetic(ty, depth, scope)
            return None
        if choice == 3:
            return self.reduce(ty, depth, scope)
        if choice == 4 and self.rng.random() < 0.5:
            t = self.pick(["U8", "U32", "U64"])
            return Node(ty, self.expr(t, depth, scope), ".to_int()", bound=2**64)
        x = self.expr("Nat", depth, scope)
        return Node(ty, "Int.of_nat(", x, ")", bound=x.bound)

    def bool(self, ty, depth, scope):
        choice = self.rng.randrange(6)
        if choice < 3:
            t = self.pick(["Int", "Bool"] if self.trees else SCALARS)
            op = self.pick(["==", "!="] if t == "Bool" else ["==", "!=", "<", "<=", ">", ">="])
            a, b = self.expr(t, depth, scope), self.expr(t, depth, scope)
            return Node(ty, "(", a, f" {op} ", b, ")")
        if choice == 3:
            return Node(ty, "(!", self.expr(ty, depth, scope), ")")
        if choice == 4 or self.trees:
            return Node(ty, "(", self.expr(ty, depth, scope), f" {self.pick('&|')} ",
                        self.expr(ty, depth, scope), ")")
        t = self.pick(LISTS)
        x = self.variable(t[5:-1])
        xs = self.small(t, depth, scope)
        return Node(ty, xs, f".{self.pick(['any', 'all'])}(|{x}| ",
                    self.expr("Bool", depth, scope + [x]), ")")

    def word(self, ty, depth, scope):
        if self.rng.random() < 0.2:
            return Node(ty, f"{ty}.wrap(", self.expr(self.pick(["Nat", "Int"]), depth, scope), ")")
        op = self.pick(["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"])
        right = (Node("Nat", str(self.rng.randrange(70)), bound=70) if op in ("<<", ">>")
                 else self.expr(ty, depth, scope))
        return Node(ty, "(", self.expr(ty, depth, scope), f" {op} ", right, ")")

    def u8(self, ty, depth, scope):
        return self.word(ty, depth, scope)

    def u32(self, ty, depth, scope):
        return self.word(ty, depth, scope)

    def u64(self, ty, depth, scope):
        if self.rng.random() < 0.2:
            return self.reduce(ty, depth, scope)
        return self.word(ty, depth, scope)

    def f64(self, ty, depth, scope):
        choice = self.rng.randrange(6)
        if choice == 0:
            return self.reduce(ty, depth, scope)
        if choice == 1:
            return Node(ty, "F64.round_of_nat(", self.expr("Nat", depth, scope), ")")
        return Node(ty, "(", self.expr(ty, depth, scope), f" {self.pick('+-*/')} ",
                    self.expr(ty, depth, scope), ")")

    def str(self, ty, depth, scope):
        t = self.pick(["Nat", "Int", "U64", "Str"])
        x = self.expr(t, depth, scope)
        if set('"{') & set(str(x)):
            return None  # An interpolation cannot contain a string or a record.
        return Node(ty, '"', self.pick(["", "<", "é "]), "${", x, "}", self.pick(["", ">"]), '"')

    def shape(self, ty, depth, scope):
        fields = self.rng.sample(list(FIELDS), self.rng.randrange(1, 5))
        parts = ["{"]
        for field in fields:
            parts += [f"{field}: ", self.small(FIELDS[field], depth, scope), ", "]
        if len(fields) < len(FIELDS):
            parts += ["*", self.expr(ty, depth, scope), ", "]
        return Node(ty, *parts[:-1], "}", bound=LARGE)

    def tree(self, ty, depth, scope):
        return Node("Tree", "Node(", self.small("Int", depth, scope), ", ",
                    self.expr("Tree", depth, scope), ", ", self.expr("Tree", depth, scope), ")")

    def list(self, ty, depth, scope):
        item = ty[5:-1]
        choice = self.rng.randrange(14)
        if choice == 0:
            count = self.rng.randrange(1, 4)
            return self.literal(ty, [self.expr(item, depth, scope) for _ in range(count)])
        if choice == 1:
            n = self.small("Nat", depth, scope, LENGTH)
            if item == "Nat" and self.rng.random() < 0.5:
                return Node(ty, "List.range(", n, ")", bound=LENGTH, size=LENGTH)
            x = self.expr(item, depth, scope)
            return Node(ty, "List.repeat(", x, ", ", n, ")", bound=x.bound, size=LENGTH)
        if choice in (2, 3):
            source = self.pick(ITEMS)
            xs = self.small(f"List({source})", depth, scope)
            x = self.variable(source)
            y = self.expr(item, depth, scope + [x])
            return Node(ty, xs, f".map(|{x}| ", y, ")", bound=y.bound, size=xs.size)
        if choice == 4:
            return self.traversal(ty, item, depth, scope)
        xs = self.expr(ty, depth, scope)
        if choice == 13:
            if item == "F64":
                return None
            if self.rng.random() < 0.5:
                return Node(ty, xs, ".sort()", bound=xs.bound, size=xs.size)
            x = self.variable(item, xs.bound)
            key = self.expr(self.pick(["Nat", "Int", "U64"]), depth, scope + [x])
            return Node(ty, xs, f".sort_on(|{x}| ", key, ")", bound=xs.bound, size=xs.size)
        if choice in (5, 6):
            xs = self.limit(xs, LARGE)
            x = self.variable(item)
            method = self.pick(["keep_if", "keep_while"])
            return Node(ty, xs, f".{method}(|{x}| ", self.expr("Bool", depth, scope + [x]), ")",
                        bound=xs.bound, size=xs.size)
        n = self.small("Nat", depth, scope, LENGTH)
        if choice == 7:
            cut = [".keep(", ".drop(", f".slice({self.rng.randrange(4)}, "]
            return Node(ty, xs, self.pick(cut), n, ")", bound=xs.bound, size=xs.size)
        if choice == 8:
            m = self.small("Nat", depth, scope, LENGTH)
            return Node(ty, xs, ".swap(", n, ", ", m, ")", bound=xs.bound, size=xs.size)
        if choice == 9:
            ys = self.expr(ty, depth, scope)
            return Node(ty, xs, ".concat(", ys, ")", bound=max(xs.bound, ys.bound),
                        size=xs.size + ys.size)
        if choice == 10:
            x = self.variable(item, xs.bound)
            y = self.expr(item, depth, scope + [x])
            return Node(ty, xs, ".update(", n, f", |{x}| ", y, ")",
                        bound=max(xs.bound, y.bound), size=xs.size)
        y = self.expr(item, depth, scope)
        if choice == 11:
            return Node(ty, xs, ".append(", y, ")", bound=max(xs.bound, y.bound),
                        size=xs.size + 1)
        return Node(ty, xs, ".set(", n, ", ", y, ")", bound=max(xs.bound, y.bound),
                    size=xs.size)

    def traversal(self, ty, item, depth, scope):
        source = self.pick(ITEMS)
        xs = self.small(f"List({source})", depth, scope)
        x, y = self.variable(source), self.variable(item)
        method = self.pick(["map2", "with_index", "running_fold", "flat_map"])
        if method == "map2":
            ys = self.small(ty, depth, scope)
            z = self.expr(item, depth, scope + [x, y])
            return Node(ty, xs, ".map2(", ys, f", |{x}, {y}| ", z, ")", bound=z.bound,
                        size=min(xs.size, ys.size))
        if method == "with_index":
            i = self.variable("Nat", LENGTH)
            z = self.expr(item, depth, scope + [x, i])
            return Node(ty, xs, f".with_index().map(|({i}, {x})| ", z, ")", bound=z.bound,
                        size=xs.size)
        if method == "running_fold":
            init = self.small(item, depth, scope)
            z = self.small(item, depth, scope + [x, y])
            return Node(ty, xs, ".running_fold(", init, f", |{y}, {x}| ", z, ")", bound=LARGE,
                        size=xs.size)
        xs = self.limit(xs, LARGE, 5)
        zs = self.limit(self.expr(ty, depth, scope + [x]), HUGE, 5)
        return Node(ty, xs, f".flat_map(|{x}| ", zs, ")", bound=zs.bound, size=25)

    def definition(self):
        """A function, half of them recursive on a small first argument."""
        name = f"f{len(self.functions)}"
        result = self.type()
        types = [self.type() for _ in range(self.pick([1, 2, 2, 3, 3, 7]))]
        depth = self.pick([2, 3, 4])
        if self.trees and self.rng.random() < 0.7:
            return self.match(name, result, types, depth)
        loops = self.rng.random() < 0.5
        if loops:
            types[0] = "Int" if self.trees else "Nat"
        params, heads = [], []
        for t in types:
            if isinstance(t, tuple):
                parts = [self.variable(u) for u in t]
                heads.append(f"({parts[0]}, {parts[1]})")
                params += parts
            else:
                params.append(self.variable(t))
                heads.append(str(params[-1]))
        head = f"{name}({', '.join(heads)}) -> "
        base = self.limit(self.expr(result, depth, params), LARGE)
        if loops:
            first = params[0]
            args = [f"{first} - 1"]
            for t in types[1:]:
                # A node with the same child twice would double the work each time.
                depth = 0 if t == "Tree" else 1
                args += [", ", self.argument(t, depth, params)]
            again = Node(result, f"{name}(", *args, ")", bound=LARGE, size=LENGTH)
            if self.rng.random() < 0.4 and result in ("Nat", "Int", "U64", "F64"):
                step = Node(result, "(", again, " + ", self.expr(result, 1, params), ")",
                            bound=HUGE)
                again = self.limit(step, LARGE)
            base = Node(result, f"if {first} <= 0 then ", base, " else ", again)
        self.functions.append((name, types, result))
        # Without a signature the uses of a numeral decide its type.
        declared = signature(name, types, result) if self.rng.random() < 0.8 else ""
        self.items.append(Node("item", declared, head, base, "\n"))

    def match(self, name, result, types, depth):
        # A clause on a Tree binds no pair.
        rest = ["Int" if isinstance(t, tuple) else t for t in types[1:]]
        params = [self.variable(t) for t in rest]
        tail = "".join(f", {p}" for p in params)
        empty = self.limit(self.expr(result, depth, params), LARGE)
        fields = [self.variable(t) for t in ("Int", "Tree", "Tree")]
        other = [self.variable(t) for t in rest]
        # Each recursive call takes a child, so the function ends.
        local, parts = [], []
        for child in fields[1:]:
            args = [y for p in other for y in (", ", p)]
            again = Node(result, f"{name}({child}", *args, ")", bound=LARGE)
            local.append(self.variable(result, LARGE))
            parts += [f"{local[-1]} = ", again, "\n"]
        body = self.limit(self.expr(result, depth, fields + other + local), LARGE)
        types = ["Tree", *rest]
        self.functions.append((name, types, result))
        node = ", ".join(map(str, fields))
        self.items.append(Node(
            "item", signature(name, types, result), f"{name}(Empty{tail}) -> ", empty,
            f"\n{name}(Node({node})",
            "".join(f", {p}" for p in other), ") -> (\n", *parts, body, "\n)\n"))

    def shown(self, x):
        """The parts of a string that shows a value."""
        t = x.ty
        if t in ("Nat", "Int", "U64", "Str"):
            return ["${", x, "}"]
        if t == "F64":
            return ["${", x, ".to_fixed(3)}"]
        if t in ("Bool", "U32", "U8"):
            return ["${", x, ".to_nat()}"]
        if t == "Shape":
            return [y for f, u in FIELDS.items()
                    for y in self.shown(Node(u, x, f".{f}"))]
        item = t[5:-1]
        last = Node(item, x, ".last().ok_or(", self.leaf(item), ")")
        return ["${", x, ".size()}:", *self.shown(last), " "]

    def program(self):
        for _ in range(self.rng.randrange(1, 5)):
            self.definition()
        head = "Shape = {" + ", ".join(f"{f}: {t}" for f, t in FIELDS.items()) + "}\n"
        n = Node("Nat", "n", bound=33)
        if self.trees:
            head = "Tree : [Empty, Node(Int, Tree, Tree)]\n"
            n = Node("Int", "n", bound=34)
        body, scope = [], [n]
        for _ in range(self.rng.randrange(1, 5)):
            t = self.type()
            x = self.expr(t, self.pick([2, 3, 5]), scope)
            v = ([self.variable(u, x.bound) for u in t] if isinstance(t, tuple)
                 else [self.variable(t, x.bound, x.size)])
            pattern = f"({v[0]}, {v[1]})" if len(v) == 2 else str(v[0])
            body += [f"  {pattern} = ", x, "\n"]
            scope += v
        if self.trees:
            # Reading each tree keeps stock Faun from skipping the work.
            head += ("total : Tree -> Int\ntotal(Empty) -> 0\n"
                     "total(Node(x, a, b)) -> x + total(a) + total(b)\n")
            shown = {"Int": "{}", "Bool": "{}.select(1, 0)", "Tree": "total({})"}
            total = " + ".join(shown[v.ty].format(v) for v in scope[1:])
            main = Node("item", "main!(h) -> (\n  n = h.args!().size().to_int()\n", *body,
                        f"  h.exit!(U8.wrap({total}))\n)\n")
        else:
            text = [y for v in scope[1:] for y in (*self.shown(v), "|")]
            main = Node("item", "main!(host) -> host.run!(|{args}| (\n",
                        "  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)\n",
                        *body, '  "', *text, '"\n))\n')
        return Node("program", Node("item", head), *self.items, main)


def render(program):
    """Stock Faun rejects a binding that nothing reads."""
    text = str(program)
    uses = Counter(re.findall(r"\bv\d+\b", text))
    return re.sub(r"\bv\d+\b", lambda m: "_" if uses[m[0]] == 1 else m[0], text)


def outcome(command, n, timeout):
    # A program reads the first argument or counts them.
    p = run([*command, *[str(n)] * max(1, n)], capture_output=True, timeout=timeout, check=False)
    return p.returncode, p.stdout, p.stderr


def check(args, text):
    """Return why a program can't be compared, or a difference."""
    with TemporaryDirectory() as folder:
        root = Path(folder)
        source = root / "main.fn"
        source.write_text(text)
        images = root / "stock", root / "tiny"
        try:
            target = [f"--target={args.target}"] if args.target else []
            built = run([args.tiny, "build", source, "-o", images[1], *target],
                        capture_output=True, timeout=10, check=False)
        except TimeoutExpired:
            return "crash", "the build doesn't finish"
        if built.returncode != 0:
            error = built.stderr.decode()
            if built.returncode != 1 or "panicked" in error:
                return "crash", error
            return "unsupported", error
        stock = run([args.stock, "build", source, "-o", images[0]], capture_output=True,
                    check=False)
        if stock.returncode != 0:
            return "invalid", stock.stderr.decode()
        for n in INPUTS:
            try:
                expected = outcome([images[0]], n, 2)
            except TimeoutExpired:
                return "slow", ""
            try:
                got = outcome([*args.runner, images[1]], n, 10)
            except TimeoutExpired:
                # A tree can double at each step. Stock Faun skips the work on one
                # that nothing uses, but tiny-core does it.
                kind = "timeout" if "Tree :" in text else "different"
                return kind, f"input {n}: timeout"
            if got != expected:
                return "different", f"input {n}: {got}, expected {expected}"
    return "same", ""


def nodes(node):
    for i, part in enumerate(node.parts):
        if isinstance(part, Node):
            yield node, i
            yield from nodes(part)


def shrink(args, program, kind):
    """Replace expressions by smaller ones while the failure stays."""
    generator = Generator(0)
    end = monotonic() + 15
    again = True
    while again:
        again = False
        for parent, i in list(nodes(program)):
            old = parent.parts[i]
            smaller = [Node("item")] if old.ty == "item" else []
            if old.ty not in ("item", "program"):
                smaller = [generator.leaf(old.ty)]
            smaller += [p.parts[j] for p, j in nodes(old)]
            size = len(str(old))
            for new in smaller:
                if monotonic() > end:
                    return render(program)
                if new.fits(old) and len(str(new)) < size:
                    parent.parts[i] = new
                    if check(args, render(program))[0] == kind:
                        again = True
                        break
                    parent.parts[i] = old
    return render(program)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stock", type=Path)
    parser.add_argument("tiny", type=Path)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--target", help="compile for another machine")
    parser.add_argument("--runner", nargs="+", default=[], help="an emulator for its programs")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--show", action="append", default=[], help="print this kind of result")
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)

    def one(seed):
        program = Generator(seed).program()
        text = render(program)
        if args.save:
            (args.save / f"{seed}.fn").write_text(text)
        kind, detail = check(args, text)
        if kind in ("crash", "different"):
            text = shrink(args, program, kind)
            detail = text + check(args, text)[1]
        return seed, kind, detail

    results = Counter()
    with ThreadPoolExecutor() as pool:
        for seed, kind, detail in pool.map(one, range(args.seed, args.seed + args.count)):
            results[kind] += 1
            if kind in ("crash", "different", *args.show):
                print(f"seed {seed}: {kind}\n{detail}\n", flush=True)
    print(dict(results))
    if results["crash"] or results["different"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
