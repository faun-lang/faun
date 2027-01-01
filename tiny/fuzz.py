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
ITEMS = [*SCALARS, "Str"]
LISTS = [f"List({t})" for t in ITEMS]
PAIRS = [("Nat", "Int"), ("F64", "Nat"), ("Nat", "List(Nat)"), ("U64", "F64"), ("Str", "Nat")]
FIELDS = {"count": "Nat", "delta": "Int", "scale": "F64", "items": "List(Nat)", "label": "Str"}
WORDS = {"U8": 8, "U32": 32, "U64": 64}
# Dividing by a constant multiplies by a reciprocal, and the ways to do so differ.
DIVISORS = [2, 3, 5, 6, 7, 10, 11, 13, 100, 641, 1000, 65537, 2**32 - 1, 2**32 + 1, 2**61,
            2**63 - 1, 2**63, 2**64 - 1]
TEXTS = ["", "a", "é, ok", "0123456789abcdef", " a, b ", "k = v;w =  x", "  é ", ",,", "a b\\nc "]
MARKS = [",", ";", "=", " ", ", ", "a", "é"]
CASES = {"Named": ("Str", "Nat"), "Raw": ("List(U8)",), "Wide": ("U64", "Int"), "Nothing": ()}
# How a program shows each item of a list, and a tagged value.
TEXT_OF = {
    f"{t.lower()}_texts": (
        f"{t.lower()}_texts : List({t}) -> Str\n"
        f"{t.lower()}_texts(items) -> items.map(|x| {text}).join(\"/\")\n")
    for t, text in {"Nat": '"${x}"', "Int": '"${x}"', "Bool": '"${x.to_nat()}"', "U64": '"${x}"',
                    "U32": '"${x.to_nat()}"', "U8": '"${x.to_nat()}"',
                    "F64": '"${x.to_fixed(3)}"', "Str": "x"}.items()
}
TEXT_OF["case_text"] = (
    "case_text : Case -> Str\ncase_text(x) -> x is (\n"
    '  Named(a, b) then "${a}:${b}"\n  Raw(a) then "${a.size()}:${a.sum()}"\n'
    '  Wide(a, b) then "${a}:${b}"\n  Nothing then "-"\n)\n')


class Node:
    """An expression as text and nested expressions."""

    def __init__(self, ty, *parts, bound=0, size=0):
        self.ty, self.parts = ty, list(parts)
        # The bound of a text is its length.
        if ty in ("Str", "List(Str)") and bound == LARGE:
            bound = LENGTH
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
        self.readers = []  # functions that return parts of a text
        kind = self.rng.random()
        self.trees = kind < 0.15
        # Ordinary functions over lists, with few constants and little nesting.
        self.plain = kind > 0.5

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
        return self.pick(SCALARS * 2 + LISTS + PAIRS + ["Str", "Str", "Shape", "Case", "Case"])

    def limit(self, x, bound, size=LENGTH):
        """Reduce a value to a bound that its next use can rely on."""
        if x.ty in ("Nat", "Int") and x.bound > bound:
            return Node(x.ty, "(", x, f" % {bound})", bound=bound)
        if x.ty == "Str" and x.bound > LENGTH:
            return Node(x.ty, "Str.from_utf8(", x, f".to_utf8().keep({LENGTH})).ok_or(\"\")",
                        bound=LENGTH)
        if str(x.ty).startswith("List"):
            if x.size > size:
                x = Node(x.ty, x, f".keep({size})", bound=x.bound, size=size)
            if x.ty == "List(Str)" and x.bound > LENGTH:
                v = self.variable("Str")
                v.bound = HUGE
                return Node(x.ty, x, f".map(|{v}| ", self.limit(v, LENGTH), ")", bound=LENGTH,
                            size=x.size)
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
            return self.converted(ty, scope) or self.leaf(ty)
        shared = [self.conditional, self.block, self.project]
        if not self.trees:
            shared.append(self.match_case)
            if ty in SCALARS and ty != "Bool":
                shared += [self.compared] * 2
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

    def converted(self, ty, scope, constant=0.3):
        """A value from a variable of another type. A constant would be known when compiling."""
        known = [v for v in scope if v.ty in ("Nat", "U64", "U8", "Str")]
        if self.trees or not known or self.rng.random() < constant:
            return None
        v = self.pick(known)
        number = v if v.ty == "Nat" else Node("Nat", v, ".size()" if v.ty == "Str" else ".to_nat()")
        bound = v.bound if v.ty == "Nat" else 2**64
        if ty == "Nat":
            if self.rng.random() < 0.3:
                return Node(ty, "(", number, " * 3 + 1)", bound=bound * 3 + 1)
            return Node(ty, number, bound=bound)
        if ty == "Int":
            less = self.pick([0, 3, 2**61])
            return Node(ty, "(Int.of_nat(", number, f") - {less})", bound=bound + less)
        if ty in WORDS:
            factor = self.pick([1, 1, 7, 2**57 + 1, 2**63 + 1])
            return Node(ty, f"{ty}.wrap(", number, f" * {factor})")
        if ty == "F64":
            return Node(ty, "F64.round_of_nat(", number, ")")
        if ty == "Str":
            return Node(ty, '"${', number, f'}}{self.pick(["", " ", ", b", "= é"])}"',
                        bound=len(str(bound)) + 5)
        if ty == "Bool":
            return Node(ty, "(", number, f" % {self.pick([2, 3])} == 1)")
        if ty == "Case":
            return Node(ty, "Named(", self.converted("Str", [v]) or v if v.ty == "Str"
                        else self.leaf("Str"), ", ", number, f" % {LARGE})")
        return None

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
        if ty in WORDS:
            edges = [1 << k for k in (4, 7, 16, 31, 32, 60, 61, 62, 63, 64)]
            number = self.pick([0, 1, 7, 9, 31, *edges, *[n - 1 for n in edges]])
            return Node(ty, f"{ty}.wrap({number % 2**WORDS[ty]})")
        if ty == "F64":
            return Node(ty, self.pick(["0.0", "1.0", "0.5", "2.25", "(-3.75)", "1000.125"]))
        if ty == "Str":
            text = self.pick(TEXTS)
            return Node(ty, f'"{text}"', bound=len(text.encode()))
        if ty in ("Case", "Piece"):
            return Node(ty, "Nothing" if ty == "Case" else "Missing")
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

    def bare(self, x):
        """A constant word as a numeral, where something else gives its type."""
        number = re.fullmatch(r"U\d+\.wrap\((\d+)\)", str(x))
        if number and int(number[1]) < 2**WORDS[x.ty] and self.rng.random() < 0.7:
            return Node(x.ty, number[1])
        return x

    def literal(self, ty, items):
        items = [items[0], *map(self.bare, items[1:])]
        text = [y for x in items for y in (x, ", ")][:-1]
        return Node(ty, "[", *text, "]", bound=max(x.bound for x in items), size=len(items))

    def join(self, ty, a, b, *parts):
        return Node(ty, *parts, bound=max(a.bound, b.bound), size=max(a.size, b.size))

    def conditional(self, ty, depth, scope):
        test = self.expr("Bool", depth, scope)
        a, b = self.expr(ty, depth, scope), self.expr(ty, depth, scope)
        return self.join(ty, a, b, "(if ", test, " then ", a, " else ", b, ")")

    def compared(self, ty, depth, scope):
        """Compare two values and compute with the same two, as `distance` does."""
        known = [v for v in scope if v.ty == ty]
        self.rng.shuffle(known)
        bind, operands = [], []
        for _ in range(2):
            if known and self.rng.random() < 0.8:
                operands.append(known.pop())
            else:
                x = self.limit(self.expr(ty, depth - 1, scope), LARGE)
                operands.append(self.variable(ty, x.bound))
                bind += [f"{operands[-1]} = ", x, "\n"]
        a, b = operands
        bound = max(a.bound, b.bound)
        methods = {"Nat": ["min", "max", "distance"], "U64": ["min", "max", "distance"],
                   "Int": ["min", "max"]}.get(ty)
        if methods and self.rng.random() < 0.3:
            body = Node(ty, a, f".{self.pick(methods)}(", b, ")", bound=bound)
        else:
            one = self.leaf(ty)
            if self.rng.random() < 0.6:
                n = self.pick([1, 2, 7])
                one = Node(ty, "1.5" if ty == "F64" else str(n), bound=n)
            arms = []
            for _ in range(2):
                x, y = self.pick([(a, b), (b, a), (a, a), (b, one), (a, one)])
                if self.rng.random() < 0.7:
                    bound = x.bound * y.bound * 2 + 2
                    x = Node(ty, x, f" {self.pick('+--*')} ", y, bound=bound)
                arms.append(x)
            test = self.pick(["<", "<=", ">", ">=", "==", "!="])
            body = Node(ty, "(if ", a, f" {test} ", b, " then ", arms[0], " else ", arms[1], ")",
                        bound=max(x.bound for x in arms))
        if not bind:
            return body
        return Node(ty, "(\n", *bind, body, "\n)", bound=body.bound)

    def match_case(self, ty, depth, scope):
        if isinstance(ty, tuple):
            return None
        x = self.expr("Case", depth, scope)
        names = self.rng.sample(list(CASES), self.rng.randrange(1, 5))
        arms = []
        for name in names:
            fields = [self.variable(t) for t in CASES[name]]
            head = f"{name}({', '.join(map(str, fields))})" if fields else name
            arms.append((head, self.expr(ty, depth, scope + fields)))
        if len(names) < len(CASES):
            arms.append(("_", self.expr(ty, depth, scope)))
        parts = [y for head, arm in arms for y in (f"{head} then ", arm, "\n")]
        return Node(ty, "(", x, " is (\n", *parts, "))", bound=max(a.bound for _, a in arms),
                    size=max(a.size for _, a in arms))

    def case(self, ty, depth, scope):
        name = self.pick(["Named", "Named", "Raw", "Wide"])
        parts = [y for t in CASES[name] for y in (self.small(t, depth, scope), ", ")]
        return Node(ty, f"{name}(", *parts[:-1], ")")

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
            parts += [self.bare(x), ", "]
        return Node(ty, *parts[:-1], ")", bound=LARGE, size=LENGTH)

    def argument(self, ty, depth, scope):
        if isinstance(ty, tuple):
            a, b = (self.argument(t, depth, scope) for t in ty)
            return Node(ty, "(", a, ", ", b, ")", bound=LARGE, size=LENGTH)
        return self.small(ty, depth, scope)

    def fold(self, ty, depth, scope):
        if ty == "Bool" or isinstance(ty, tuple) and "List(Nat)" in ty:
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
        if self.rng.random() < 0.3 and ty not in ("F64", "Str", "Bool"):
            return Node(ty, xs, ".sum()", bound=xs.bound * max(1, xs.size))
        other = self.expr(ty, depth, scope)
        if self.rng.random() < 0.3:
            x = self.variable(ty, xs.bound)
            at = [f".find(|{x}| ", self.expr("Bool", depth, scope + [x]), ")"]
        elif self.rng.random() < 0.2 and ty != "F64":
            at = [self.pick([".min()", ".max()"])]
        elif self.rng.random() < 0.5:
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
        choice = self.rng.randrange(9)
        if choice < 3:
            return self.arithmetic(ty, depth, scope)
        if choice == 8:
            if self.trees:
                return None
            return Node(ty, self.small("Str", depth, scope), ".size()", bound=LENGTH)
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
        if choice == 3 and not self.trees and self.rng.random() < 0.6:
            x = self.expr("Str", depth, scope)
            y = Node("Str", f'"{self.pick(TEXTS)}"')
            if self.rng.random() < 0.4:
                return Node(ty, "(", x, f" {self.pick(['==', '!='])} ", y, ")")
            return Node(ty, x, f".{self.pick(['starts_with', 'ends_with'])}(", y, ")")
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
        if op in ("<<", ">>"):
            right = Node("Nat", str(self.rng.randrange(70)), bound=70)
        elif op in "/%" and self.rng.random() < 0.7:
            most = 2**WORDS[ty]
            divisor = self.pick([d for d in DIVISORS if d < most] + [self.rng.randrange(1, most)])
            right = Node(ty, f"{ty}.wrap({divisor})")
        else:
            right = self.expr(ty, depth, scope)
        return Node(ty, "(", self.expr(ty, depth, scope), f" {op} ", self.bare(right), ")")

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
        choice = self.rng.randrange(8)
        mark = f'"{self.pick(MARKS)}"'
        if choice < 2:
            x = self.expr(self.pick(["Nat", "Int", "U64", "Str"]), depth, scope)
            if set('"{') & set(str(x)):
                return None  # An interpolation cannot contain a string or a record.
            bound = x.bound if x.ty == "Str" else len(str(x.bound)) + 20
            return Node(ty, '"', self.pick(["", "<", "é "]), "${", x, "}", self.pick(["", ">"]),
                        '"', bound=bound + 4)
        if choice == 2:
            return self.reduce(ty, depth, scope)
        if choice == 3:
            xs = self.small("List(Str)", depth, scope, LENGTH)
            return Node(ty, xs, f".join({mark})", bound=xs.size * (xs.bound + 2))
        x = self.expr(ty, depth, scope)
        if choice == 4:
            y = self.expr(ty, depth, scope)
            return Node(ty, x, ".concat(", y, ")", bound=x.bound + y.bound)
        if choice == 5:
            cut = [f".keep({self.rng.randrange(9)})", f".drop({self.rng.randrange(5)})",
                   f".drop_while(|byte| byte != {self.pick([32, 44, 97])})"]
            return Node(ty, "Str.from_utf8(", x, f".to_utf8(){self.pick(cut)}).ok_or({mark})",
                        bound=x.bound + 2)
        if choice == 6:
            before, after = self.variable(ty, x.bound), self.variable(ty, x.bound)
            some = self.expr(ty, depth, [*scope, before, after])
            none = self.expr(ty, depth, scope)
            return self.join(ty, some, none, "(", x, f".split_once({mark}) is (\n",
                             f"Ok({{before: {before}, after: {after}}}) then ", some,
                             "\nError(_) then ", none, "\n))")
        method = self.pick([".trim()"] * 3 + [f".drop_prefix({mark})", f".drop_suffix({mark})",
                                               f".pad_start({self.rng.randrange(12)})"])
        return Node(ty, x, method, bound=x.bound + 12)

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
        choice = self.rng.randrange(18)
        if choice >= 15:
            return self.pipeline(ty, depth, scope)
        if choice == 14:
            if item not in ("Str", "U8"):
                return None
            text = self.small("Str", depth, scope)
            method = (".to_utf8()" if item == "U8" else
                      self.pick([".lines()", ".words()"] + [f'.split("{m}")' for m in MARKS]))
            return Node(ty, text, method, bound=LENGTH, size=LENGTH + 1)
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

    def using(self, x, ty, make, scope):
        """An expression that reads `x`, so that the work before it matters."""
        for _ in range(6):
            y = make(ty, 1, scope)
            if re.search(rf"\b{x}\b", str(y)):
                return y
        return self.converted(ty, [x], 0) or y

    def combines(self, ty, chance):
        return ty in SCALARS and ty != "Bool" and self.rng.random() < chance

    def pipeline(self, ty, depth, scope):
        """Several steps in a row, with little work in each."""
        lists = [v for v in scope if str(v.ty).startswith("List")]
        if self.plain and lists:
            xs = self.limit(self.pick(lists), LARGE)
            item = xs.ty[5:-1]
        else:
            item = self.pick(ITEMS)
            xs = self.small(f"List({item})", depth - 1, scope)
            if item in WORDS and self.rng.random() < 0.3:
                # Passes over a short list are written out, each with its own constant.
                xs = self.literal(xs.ty, [self.expr(item, 0, scope) for _ in range(3)])
        target, steps = ty[5:-1], self.rng.randrange(1, 5)
        for k in range(steps):
            x = self.variable(item, xs.bound)
            n = self.pick([0, 1, 2, 3, 7, 40])
            to = target if k == steps - 1 else self.pick([item, item, self.pick(ITEMS)])
            if to != item or self.rng.random() < 0.3:
                xs = self.limit(xs, LARGE)
                x = self.variable(item, xs.bound)
                use = self.compared if self.combines(to, 0.4) else self.expr
                y = self.limit(self.using(x, to, use, scope + [x]), LARGE)
                xs = Node(f"List({to})", xs, f".map(|{x}| ", y, ")", bound=y.bound, size=xs.size)
                item = to
                continue
            kind = self.rng.randrange(6)
            if kind == 0:
                method = self.pick(["keep_if", "drop_if", "keep_while", "drop_while"])
                step = [f".{method}(|{x}| ", self.using(x, "Bool", self.expr, scope + [x]), ")"]
            elif kind == 1:
                step = [f".{self.pick(['keep', 'drop', 'rotate_left', 'rotate_right'])}({n})"]
            elif kind == 2:
                step = [self.pick([".reverse()", f".step_by({max(n, 1)})"])]
            elif kind == 3:
                # Each item with the one before it.
                xs = self.limit(xs, LARGE)
                all_, y = self.variable(xs.ty, xs.bound, xs.size), self.variable(item, xs.bound)
                x = self.variable(item, xs.bound)
                make = self.compared if self.combines(item, 0.7) else self.expr
                z = self.limit(self.using(x, item, make, [x, y]), LARGE)
                xs = Node(xs.ty, f"(\n{all_} = ", xs, f"\n{all_}.map2({all_}.drop({max(n % 4, 1)}),"
                          f" |{x}, {y}| ", z, ")\n)", bound=z.bound, size=xs.size)
                continue
            elif kind == 4:
                xs = self.limit(xs, LARGE)
                state = self.variable(item)
                init = self.small(item, 0, scope)
                x = self.variable(item, xs.bound)
                z = self.limit(self.using(state, item, self.expr, [state, x]), LARGE)
                xs = Node(xs.ty, xs, ".running_fold(", init, f", |{state}, {x}| ", z, ")",
                          bound=LARGE, size=xs.size)
                continue
            else:
                y = self.expr(item, 1, scope)
                step = [f".{self.pick(['append', 'prepend'])}(", y, ")"]
                xs = Node(xs.ty, xs, bound=max(xs.bound, y.bound), size=xs.size + 1)
            xs = Node(xs.ty, xs, *step, bound=xs.bound, size=xs.size)
        return xs if xs.ty == ty else None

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
        name = f"f{len(self.items)}"
        if self.plain and self.rng.random() < 0.8:
            return self.pick([self.simple, self.simple, self.steps, self.reader])(name)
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
                depth = 0 if "Tree" in t else 1
                same = [p for p in params if p.ty == t]
                keep = same and self.rng.random() < 0.3
                args += [", ", self.pick(same) if keep else self.argument(t, depth, params)]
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

    def steps(self, name):
        """A function that calls itself last with new numbers computed from the old ones."""
        kinds = self.pick([["U64"], ["U32", "U64"], ["U8", "U64"], ["U64", "Nat", "Int", "Str"]])
        types = ["Nat", *[self.pick(kinds) for _ in range(self.pick([1, 2, 3, 4, 6]))]]
        params = [self.variable(t, 2**70) for t in types]
        count, rest = params[0], params[1:]

        def again():
            parts = [f"{name}({count} - 1"]
            for p in rest:
                same = [q for q in rest if q.ty == p.ty]
                kind = self.rng.random()
                x = (self.pick(same) if kind < 0.3 else
                     self.scaled(self.pick(same)) if p.ty in WORDS and kind < 0.45 else
                     self.compared(p.ty, 1, rest) if p.ty != "Str" and kind < 0.6 else
                     self.using(p, p.ty, self.expr, rest))
                parts += [", ", self.limit(x, LARGE)]
            return Node(result, *parts, ")")

        result = "List(Str)"
        final = Node("List(Str)", "[", *[y for p in rest for y in (*self.text(p), ", ")][:-1], "]",
                     bound=LARGE, size=len(rest))
        other = again()
        if self.rng.random() < 0.5:
            other = Node(result, "if (", self.expr("Bool", 1, rest), ") return ", again(), "\n  ",
                         other)
        self.functions.append((name, types, result))
        head = f"{name}({', '.join(map(str, params))}) -> (\n  if {count} <= 0 return "
        self.items.append(Node("item", signature(name, types, result), head, final, "\n  ",
                               other, "\n)\n"))

    def scaled(self, x):
        """A word times one constant and divided by another."""
        divisor = self.pick([d for d in DIVISORS if d < 2**WORDS[x.ty]])
        return Node(x.ty, "(", x, f" * {self.pick([1, 3, 5, 9])}) / {divisor}")

    def reader(self, name):
        """A function that returns parts of a text in a union."""
        x = self.variable("Str", LENGTH)
        mark = self.pick([m for m in MARKS if m != "a"])

        def part(v):
            cut = self.pick([".trim()", ".trim()", "", ".drop_prefix(\"a\")", ".pad_start(4)"])
            return Node("Str", v, cut, bound=LENGTH)

        def made(parts):
            if not parts or self.rng.random() < 0.1:
                return "Missing"
            v = self.pick(parts)
            if self.rng.random() < 0.2:
                return Node("Piece", "Bytes(", part(v), ".to_utf8())")
            if self.rng.random() < 0.3:
                return Node("Piece", "Counted(", part(v), f", {self.pick([0, 5])})")
            return Node("Piece", "Text(", part(v), ")")

        clauses = []
        for count in self.rng.sample([1, 2, 3], self.pick([1, 2])):
            parts = [self.variable("Str", LENGTH) for _ in range(count)]
            clauses += [f"  [{', '.join(map(str, parts))}] then ", made(parts), "\n"]
        clauses += ["  _ then ", made([x]), "\n"]
        self.items.append(Node("item", signature(name, ["Str"], "Piece"), f"{name}({x}) -> ", x,
                               f'.split("{mark}") is (\n', *clauses, ")\n"))
        self.readers.append(name)

    def readings(self, scope):
        """A list of texts, each read by a function and shown."""
        x, piece = self.variable("Str", LENGTH), self.variable("Piece")
        pieces = self.variable("List(Piece)")
        a, b, c = self.variable("Str"), self.variable("List(U8)"), self.variable("Str")
        texts = self.literal("List(Str)", [self.leaf("Str") for _ in range(3)] + scope)
        arms = self.rng.sample([f"Text({a}) then {a}", f'Bytes({b}) then "${{{b}}}"',
                                f"Counted({c}, _) then {c}"], self.pick([1, 2, 3]))
        arms = "\n".join([*arms, '_ then "-"'])
        read = f".map(|{x}| {self.pick(self.readers)}({x}))\n"
        show = f"{pieces}.map(|{piece}| {piece} is (\n{arms}\n))\n)"
        return Node("List(Str)", f"(\n{pieces} = ", texts, read, show, bound=LENGTH * 6,
                    size=LENGTH)

    def text(self, x):
        return [x] if x.ty == "Str" else ['"${', x, '}"']

    def simple(self, name):
        """A function that takes lists and does a few things in a row."""
        types = [self.pick(LISTS) for _ in range(self.pick([1, 1, 2]))]
        types += [self.pick(SCALARS + ["Str"]) for _ in range(self.pick([0, 1, 1, 2]))]
        params = [self.variable(t, 2**70) for t in types]
        body, scope = [], list(params)
        for _ in range(self.pick([0, 0, 1, 2])):
            ty = self.pick(LISTS)
            x = self.limit(self.pipeline(ty, 1, scope) or self.leaf(ty), LARGE)
            scope.append(self.variable(ty, x.bound, x.size))
            body += [f"  {scope[-1]} = ", x, "\n"]
        result = self.pick(LISTS + SCALARS + ["Str"])
        if result.startswith("List"):
            x = self.pipeline(result, 1, scope)
        else:
            # An item, a count or a fold of a list.
            x = self.pick([self.reduce, self.fold, self.fold])(result, 1, scope)
        x = self.limit(x or self.expr(result, 2, scope), LARGE)
        self.functions.append((name, types, result))
        head = f"{name}({', '.join(map(str, params))}) -> (\n"
        self.items.append(Node("item", signature(name, types, result), head, *body, "  ", x,
                               "\n)\n"))

    def input(self, ty):
        """An argument that depends on the input."""
        n = Node("Nat", "n", bound=33)
        if not ty.startswith("List"):
            return self.converted(ty, [n]) or n if ty == "Nat" else (
                self.converted(ty, [n]) or self.leaf(ty))
        i, item = self.variable("Nat", 99), ty[5:-1]
        count = self.pick(["n", "n", "n + 1", "n + 5", "n * 2 % 41"])
        mixed = Node("Nat", "(", i, f" * {self.pick([1, 3, 7, 2**58 + 1])}",
                     f" % {self.pick([2, 5, 10, 2**61, 2**64])})", bound=2**64)
        v = self.variable("Nat", 2**64)
        item = self.converted(item, [v]) or self.leaf(item)
        return Node(ty, f"List.range({count}).map(|{i}| (\n{v} = ", mixed, "\n", item, "\n))",
                    bound=item.bound, size=LENGTH + 5)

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
        if t == "Case":
            return ["${case_text(", x, ")}"]
        if t in ("Bool", "U32", "U8"):
            return ["${", x, ".to_nat()}"]
        if t == "Shape":
            return [y for f, u in FIELDS.items()
                    for y in self.shown(Node(u, x, f".{f}"))]
        item = t[5:-1]
        if item == "Str" or self.rng.random() < 0.5:
            return [f"${{{item.lower()}_texts(", x, ")} "]
        last = Node(item, x, ".last().ok_or(", self.leaf(item), ")")
        return ["${", x, ".size()}:", *self.shown(last), " "]

    def program(self):
        for _ in range(self.rng.randrange(1, 5)):
            self.definition()
        head = "Shape = {" + ", ".join(f"{f}: {t}" for f, t in FIELDS.items()) + "}\n"
        cases = (f"{c}({', '.join(t)})" if t else c for c, t in CASES.items())
        head += f"Case : [{', '.join(cases)}]\n"
        if self.readers:
            head += "Piece : [Text(Str), Counted(Str, Nat), Bytes(List(U8)), Missing]\n"
        n = Node("Nat", "n", bound=33)
        if self.trees:
            head = "Tree : [Empty, Node(Int, Tree, Tree)]\n"
            n = Node("Int", "n", bound=34)
        body, scope = [], [n]
        if not self.trees:
            scope.append(self.variable("Str"))
            line = self.pick(["${n}, a ;b=${n} é ", "  ${n},x,,y= ", "${n}"])
            body = [f'  {scope[1]} = "{line}"\n']
        if self.plain:
            for name, params, t in self.functions:
                if any(isinstance(u, tuple) or u not in LISTS + SCALARS + ["Str"] for u in params):
                    continue
                args = [y for u in params for y in (self.limit(self.input(u), SMALL if
                        u in ("Nat", "Int") else LARGE), ", ")]
                x = Node(t, f"{name}(", *args[:-1], ")", bound=LARGE, size=LENGTH)
                if isinstance(t, tuple):
                    continue
                scope.append(self.variable(t))
                body += [f"  {scope[-1]} = ", x, "\n"]
        if self.readers:
            x = self.readings([scope[1]])
            scope.append(self.variable("List(Str)", x.bound, x.size))
            body += [f"  {scope[-1]} = ", x, "\n"]
        for _ in range(self.rng.randrange(1, 3 if self.plain else 5)):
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
            head += "".join(v for k, v in TEXT_OF.items() if any(k in str(t) for t in text))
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
            if expected[2] == b"stack overflow\n":
                return "slow", ""  # How deep a program can go differs.
            try:
                got = outcome([*args.runner, images[1]], n, 10)
            except TimeoutExpired:
                return "timeout", f"input {n}: timeout"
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
            if old.ty not in ("item", "program", "term", "tree", "record"):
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
    parser.add_argument("--data", action="store_true", help="make the programs of fuzz_data.py")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--show", action="append", default=[], help="print this kind of result")
    args = parser.parse_args()
    from fuzz_data import Data
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)

    def one(seed):
        program = Data(random.Random(seed)).program() if args.data else Generator(seed).program()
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
            if kind in ("crash", "different", "timeout", *args.show):
                print(f"seed {seed}: {kind}\n{detail}\n", flush=True)
    print(dict(results))
    if results["crash"] or results["different"] or results["timeout"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
