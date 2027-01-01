"""Random programs about data that fuzz.py's expressions rarely make.

Trees that helpers take apart and rebuild, records in lists, recurrences, maps with a
state, functions that call each other, and loops over lists long enough to do several items at once.
"""

import random
import re

from fuzz import Node, render

WORDS = {"U8": 8, "U16": 16, "U32": 32, "U64": 64}
NUMBERS = [*WORDS, "Nat", "Int"]
# Arithmetic in a loop stays below this, apart from words, which wrap.
LIMIT = [1000003, 2**61 - 1, 2**64]


class Data:
    def __init__(self, rng):
        self.rng = rng
        self.names = 0
        self.easy = False  # leave out operations that keep a loop from becoming vectors
        self.items, self.body, self.shown = [], [], []

    def pick(self, options):
        return self.rng.choice(options)

    def chance(self, p):
        return self.rng.random() < p

    def name(self, prefix="v"):
        self.names += 1
        return f"{prefix}{self.names}"

    def constant(self, ty):
        if ty == "F64":
            return self.pick(["0.5", "1.0", "2.25", "3.0"])
        if ty == "Bool":
            return self.pick(["True", "False"])
        bits = WORDS.get(ty, 61)
        return str(self.pick([0, 1, 1, 2, 3, 5, 7, 10, 100, 2**bits - 1, 2 ** (bits - 1)]))

    def number(self, ty, known, depth=2):
        """A number from the names in `known`, which maps each one to its type."""
        names = [v for v, t in known.items() if t == ty]
        if depth <= 0 or self.chance(0.2):
            if names and self.chance(0.8):
                return Node(ty, self.pick(names))
            others = [v for v, t in known.items() if t in NUMBERS and t != ty and not self.easy]
            if others and self.chance(0.6):
                v = self.pick(others)
                nat = v if known[v] == "Nat" else f"{v}.to_nat()"
                if known[v] == "Int":
                    nat = f"{v}.abs()"
                if ty in WORDS:
                    return Node(ty, f"{ty}.wrap({nat})")
                if ty in ("Nat", "Int"):
                    return Node(ty, nat if ty == "Nat" else f"Int.of_nat({nat})")
            return Node(ty, self.constant(ty))
        a, b = self.number(ty, known, depth - 1), self.number(ty, known, depth - 1)
        if ty == "Bool":
            other = self.pick([t for t in known.values() if t in NUMBERS] or ["Nat"])
            return Node(ty, "(", self.test(other, known, depth - 1), ")")
        if ty == "F64":
            return Node(
                ty, "(", a, f" {self.pick('+-+*')} ", Node(ty, self.pick(["0.5", "1.0"])), ")"
            )
        if str(a).isdigit() and str(b).isdigit():
            return a  # The compilers compute with two constants before they know the type.
        if str(a).isdigit() and ty in WORDS:
            a = Node(ty, f"{ty}.wrap({a})")
        if self.chance(0.05 if self.easy else 0.15):
            return Node(ty, "(if ", self.test(ty, known, 0), " then ", a, " else ", b, ")")
        op = self.pick(
            "++--*/%"
            if ty in ("Nat", "Int") and not self.easy
            else "++--**&|^"
            if self.easy
            else "++--**&|^/%"
        )
        if ty in WORDS and self.chance(0.1):
            op, b = self.pick(["<<", ">>"]), self.rng.randrange(WORDS[ty])
        return Node(ty, "(", a, f" {op} ", b, ")")

    def test(self, ty, known, depth=1):
        if ty == "Bool":
            return self.number(ty, known, 0)
        op = self.pick(["<", "<=", ">", ">=", "==", "!="])
        return Node("Bool", self.number(ty, known, depth), f" {op} ", self.number(ty, known, 0))

    def bounded(self, ty, x):
        """Keep a number that a loop feeds back from growing."""
        return x if ty not in ("Nat", "Int") else Node(ty, "(", x, f" % {self.pick(LIMIT)})")

    def made(self, ty, i):
        """An item that depends on the index `i`."""
        factor = self.pick([1, 1, 3, 37, 2**57 + 1])
        nat = f"{i} * {factor} % {self.pick([5, 256, 2**61 + 1])}"
        if ty == "F64":
            return f"F64.round_of_nat({nat}) * 0.5"
        if ty == "Bool":
            return f"{i} % 3 == 1"
        if ty in WORDS:
            return f"{ty}.wrap({nat})"
        return nat if ty == "Nat" else f"Int.of_nat({nat}) - 100"

    def define(self, *parts):
        self.items.append(Node("item", *parts, "\n"))

    def let(self, pattern, *parts):
        self.body.append((pattern, [f"  {pattern} = ", *parts, "\n"]))

    def recurrence(self):
        """Earlier terms at fixed distances."""
        f, n, k = self.name("f"), self.name(), self.name()
        # A loop can carry the earlier terms when everything is a U64.
        self.easy = self.chance(0.6)
        index = "U64" if self.easy else self.pick(["U64", "U32", "Nat", "Int"])
        ty = "U64" if self.easy else self.pick(["U64", "U32", "Nat"])
        extra = not self.easy and self.chance(0.4)
        known = {n: index, **({k: ty} if extra else {})}
        first = self.rng.randrange(1, 6)
        more = f", {k}" if extra else ""
        head = f"({index}, {ty})" if extra else index
        parts = [f"{f} : {head} -> {ty}\n"]
        if not extra and self.chance(0.4):
            parts += [f"{f}({i}) -> {self.constant(ty)}\n" for i in range(first)]
        else:
            parts += [f"{f}({n}{more}) if {n} < {first} then ", self.number(ty, known), "\n"]

        def term(depth):
            if depth == 0:
                return Node("term", f"{f}({n} - {self.rng.randrange(1, first + 1)}{more})")
            # Most sequences need two earlier terms.
            b = term(depth - 1) if self.chance(0.8) else self.number(ty, known, 1)
            a = term(0)
            op = self.pick("+-*" if ty == "Nat" else "+-*^")
            return Node("term", "(", a, f" {op} ", b, ")")

        if self.chance(0.3):
            parts += [
                f"{f}({n}{more}) if {n} < {first + self.rng.randrange(1, 9)} then ",
                self.bounded(ty, term(1)),
                "\n",
            ]
        if self.chance(0.3):
            parts += [
                f"{f}({n}{more}) if ",
                self.test(index, known, 1),
                " then ",
                self.bounded(ty, term(1)),
                "\n",
            ]
        parts += [f"{f}({n}{more}) -> ", self.bounded(ty, term(self.pick([1, 2])))]
        self.define(*parts)
        for count in ("n % 14", f"{self.rng.randrange(14)}"):
            at = {"Nat": count, "Int": f"Int.of_nat({count})"}.get(index, f"{index}.wrap({count})")
            self.shown.append(f"{f}({at}{', 3' if extra else ''})")
        self.easy = False

    def union(self):
        """A recursive union and functions that take its values apart and rebuild them."""
        tree, c = self.name("T"), self.name("C")
        key = self.pick(["U8", "U16", "U32", "U64", "Nat", "Int"])
        plain = [*NUMBERS, "Bool", key, key]
        kinds = {f"{c}a": [tree, key, tree]}
        if self.chance(0.3):
            kinds = {f"{c}a": [key, tree]}
        for letter in "bcd"[: self.rng.randrange(1, 4)]:
            same = self.pick(list(kinds.values()))
            fields = [self.pick(plain) for _ in range(self.rng.randrange(1, 4))]
            fields += [tree] * self.pick([0, 1, 2])
            self.rng.shuffle(fields)
            kinds[c + letter] = same if self.chance(0.6) else fields
        names = [f"{k}({', '.join(t)})" for k, t in kinds.items()]
        names.insert(self.rng.randrange(len(names) + 1), f"{c}z")
        self.define(f"{tree} : [{', '.join(names)}]")
        show = self.name("f")
        clauses = [f'{show} : {tree} -> Str\n{show}({c}z) -> "."']
        for kind, types in kinds.items():
            fields = [self.name() for _ in types]
            text = " ".join(
                f"${{{show}({v})}}" if t == tree else f"${{{v}}}" for v, t in zip(fields, types)
            )
            clauses.append(f'{show}({kind}({", ".join(fields)})) -> "{kind[-1]}({text})"')
        self.define("\n".join(clauses))

        def build(known, trees, kind=None):
            """Use each tree at most once, so that no step doubles the size."""
            if kind is None and (not trees or self.chance(0.1)):
                return (
                    Node("tree", trees.pop())
                    if trees and self.chance(0.8)
                    else Node("tree", f"{c}z")
                )
            kind = kind or self.pick(list(kinds))
            parts = [f"{kind}("]
            for t in kinds[kind]:
                if t != tree:
                    x = self.number(t, known, self.pick([0, 0, 1]))
                elif trees:
                    nested = len(trees) > 2 or self.chance(0.1)
                    x = (
                        build(known, trees)
                        if nested
                        else Node("tree", trees.pop(self.rng.randrange(len(trees))))
                    )
                else:
                    x = Node("tree", f"{c}z")
                parts += [x, ", "]
            return Node("tree", *parts[:-1], ")")

        def pattern(kind, known, trees, depth):
            fields = []
            for t in kinds[kind]:
                v = self.name()
                if t == tree and depth and self.chance(0.5):
                    fields.append(pattern(self.pick(list(kinds)), known, trees, depth - 1))
                    continue
                fields.append(v)
                if t == tree:
                    trees.append(v)
                else:
                    known[v] = t
            return f"{kind}({', '.join(fields)})"

        def result(known, trees):
            if self.chance(0.4) and known:
                t = self.pick([t for t in known.values()])
                return Node(
                    "tree",
                    "(if ",
                    self.test(t, known, 1),
                    " then ",
                    build(known, [*trees]),
                    " else ",
                    build(known, [*trees]),
                    ")",
                )
            return build(known, [*trees])

        # A helper that turns a few shapes and leaves the others.
        turn = self.name("f")
        separate = self.chance(0.5) and tree == kinds[f"{c}a"][0]
        kind = self.pick([k for k in kinds if kinds[k] == kinds[f"{c}a"]])
        types = kinds[kind]
        parts = [f"{turn} : " + (f"({', '.join(types)})" if separate else tree) + f" -> {tree}"]
        for _ in range(self.rng.randrange(1, 4)):
            known, trees = {}, []
            p = pattern(kind if separate else self.pick(list(kinds)), known, trees, 2)
            p = p[len(kind) + 1 : -1] if separate else p
            guard = []
            general = p.count("(") == (not separate)
            if general and not known:
                continue
            if known and (general or self.chance(0.3)):
                guard = [" if ", self.test(self.pick(list(known.values())), known), " then "]
            parts += [f"\n{turn}({p})", *(guard or [" -> "]), result(known, trees)]
        rest = [self.name() for _ in types]
        parts.append(
            f"\n{turn}({', '.join(rest)}) -> {kind}({', '.join(rest)})"
            if separate
            else f"\n{turn}({rest[0]}) -> {rest[0]}"
        )
        self.define(*parts)

        # Put in a key, and turn the nodes on the way back.
        put, k = self.name("f"), self.name()
        parts = [
            f"{put} : ({tree}, {key}) -> {tree}\n{put}({c}z, {k}) -> ",
            build({k: key}, [], f"{c}a"),
        ]
        for kind, types in kinds.items():
            fields = [self.name() for _ in types]
            known = {k: key, **{v: t for v, t in zip(fields, types) if t != tree}}
            trees = [v for v, t in zip(fields, types) if t == tree]
            args = {v: v for v in fields}

            def again(down, types=types, fields=fields, args=args):
                changed = {**args, down: f"{put}({down}, {k})"} if down else args
                inner = ", ".join(changed[v] for v in fields)
                if separate and types == kinds[f"{c}a"] and self.chance(0.7):
                    return f"{turn}({inner})"
                same = self.pick([x for x in kinds if kinds[x] == types])
                made = f"{same}({inner})"
                return f"{turn}({made})" if not separate and self.chance(0.5) else made

            parts.append(f"\n{put}({kind}({', '.join(fields)}), {k}) -> ")
            keys = [v for v in fields if known.get(v) == key and v != k]
            if trees and keys:
                parts.append(f"if {k} < {keys[0]} then {again(trees[0])} else {again(trees[-1])}")
            elif trees:
                parts.append(again(trees[0]))
            else:
                parts.append(build(known, []))
        self.define(*parts)

        # Visit every node once.
        walk, k = self.name("f"), self.name()
        parts = [f"{walk} : ({tree}, {key}) -> {tree}\n{walk}({c}z, _) -> {c}z"]
        for kind in kinds:
            known, trees = {k: key}, []
            p = pattern(kind, known, trees, 0)
            calls = [f"{walk}({v}, {k})" if self.chance(0.8) else v for v in trees]
            parts += [f"\n{walk}({p}, {k}) -> ", result(known, calls)]
        self.define(*parts)

        a, b, d, e, i, t = (self.name() for _ in range(6))
        self.let(
            a,
            f"List.range({self.pick(['n', 'n + 3', 'n * 2'])}).fold({c}z, |{t}, {i}| "
            f"{put}({t}, {self.made(key, i)}))",
        )
        self.let(b, f"{walk}({a}, {self.constant(key)})")
        self.let(d, f"{put}({self.pick([a, b])}, {self.made(key, 'n')})")
        self.let(
            e,
            self.pick(
                [
                    f"(n % 4).times({self.pick([a, d])}, |{t}| {walk}({t}, 1))",
                    f"[{a}, {d}].map(|{t}| {walk}({t}, 2)).last().ok_or({b})",
                ]
            ),
        )
        self.shown += [
            f"{show}({x})" for x in self.rng.sample([a, b, d], self.rng.randrange(4)) + [e]
        ]

    def record(self):
        """A list of records that each round maps again."""
        rec, f = self.name("R"), self.name("f")
        types = [
            self.pick([*NUMBERS, "U64", "U64", "Bool", "F64"])
            for _ in range(self.pick([1, 2, 2, 3, 4]))
        ]
        fields = {f"x{i}": t for i, t in enumerate(types)}
        self.define(f"{rec} = {{{', '.join(f'{k}: {t}' for k, t in fields.items())}}}")

        def step(p, known):
            known = {**known, **{f"{p}.{k}": t for k, t in fields.items()}}
            chosen = (
                list(fields)
                if self.chance(0.6)
                else self.rng.sample(list(fields), self.rng.randrange(1, len(fields) + 1))
            )
            parts = ["{"]
            for k in chosen:
                same = [v for v, t in known.items() if t == fields[k]]
                x = (
                    Node(fields[k], self.pick(same))
                    if self.chance(0.4)
                    else self.bounded(fields[k], self.number(fields[k], known, 1))
                )
                parts += [f"{k}: ", x, ", "]
            if len(chosen) < len(fields):
                parts += [f"*{p}", ", "]
            return Node("record", *parts[:-1], "}")

        p, i = self.name(), self.name()
        self.define(f"{f} : {rec} -> {rec}\n{f}({p}) -> ", step(p, {}))
        start = self.name()
        self.let(
            start,
            f"List.range({self.pick(['4', 'n', 'n + 1'])}).map(|{i}| "
            f"{{{', '.join(f'{k}: {self.made(t, i)}' for k, t in fields.items())}}})",
        )
        for _ in range(self.pick([1, 2, 3])):
            p, q, xs = self.name(), self.name(), self.name()
            guard = []
            if self.chance(0.4):
                t = self.pick(types)
                known = {f"{p}.{k}": u for k, u in fields.items()}
                guard = ["  ", self.test(t, known, 0), f" else return {p}\n"]
            if self.chance(0.5):
                lines = [
                    "(\n",
                    *guard,
                    f"  {q} = {start}.get(1).ok_or({p})\n  ",
                    step(p, {f"{q}.{k}": t for k, t in fields.items()}),
                    "\n  )",
                ]
            else:
                lines = ["(\n", *guard, "  ", step(p, {}), "\n  )"]
            mapped = self.pick([[f".map({f})"], [f".map(|{p}| ", *lines, ")"]])
            after = self.pick(["", "", ".reverse()", ".drop(1)", f".map({f})", ".rotate_left(1)"])
            made = self.pick(
                [
                    [f"n.times({start}, ", *mapped, after, ")"],
                    [f"n.times({start}, |{xs}| {xs}", *mapped, after, ")"],
                    [start, *mapped, after],
                ]
            )
            out = self.name()
            self.let(out, *made)
            self.shown.append(out)
        self.shown.append(start)

    def stateful(self):
        """Take a list apart and map what is left with a state."""
        f, ty, state = self.name("f"), self.pick([*NUMBERS, "F64"]), None
        state = self.pick([ty, ty, *NUMBERS])
        a, b, rest, s, x, last, out = (self.name() for _ in range(7))
        two = self.chance(0.3)
        known = {a: ty, **({b: ty} if two else {})}
        init = Node(ty, a) if state == ty else self.number(state, known, 1)
        if str(init).isdigit() and state in WORDS:
            init = Node(state, f"{state}.wrap({init})")
        inner = {s: state, x: ty}
        pair = [
            "(",
            self.pick(
                [
                    Node(state, x if state == ty else s),
                    self.bounded(state, self.number(state, inner, 1)),
                ]
            ),
            ", ",
            self.pick(
                [Node(ty, s if state == ty else x), self.bounded(ty, self.number(ty, inner, 1))]
            ),
            ")",
        ]
        end = self.number(ty, {last: state, **known}, 1)
        result = self.pick(
            [
                ["[", end, f", *{out}]"],
                [f"{out}.append(", end, ")"],
                [f"{out}.concat([", end, "])"],
                [out, ".reverse()"],
            ]
        )
        list_ = self.name()
        cut = self.pick(["", "", f".drop({self.rng.randrange(3)})"])
        self.define(
            f"{f} : List({ty}) -> List({ty})\n{f}([{a}, {f'{b}, ' if two else ''}*{rest}]) -> (\n"
            f"  ({last}, {out}) = {rest}{cut}.map_with_state(",
            init,
            f", |{s}, {x}| ",
            *pair,
            ")\n  ",
            *result,
            f"\n)\n{f}({list_}) -> {list_}",
        )
        xs, ys, zs, i = (self.name() for _ in range(4))
        self.let(xs, f"List.range({self.pick(['n', 'n + 2'])}).map(|{i}| {self.made(ty, i)})")
        self.let(ys, f"{f}({xs})")
        self.let(zs, self.pick([f"{f}({f}({ys}))", f"n.times({ys}, {f})"]))
        self.shown += self.rng.sample([xs, ys, zs], self.pick([1, 2, 3]))

    def turns(self):
        """A loop that compares its variables and then computes the next ones from them."""
        f, count, kind = self.name("f"), self.name(), self.pick(["U64", "Int", "Nat", "U32", "F64"])
        types = [
            kind,
            *[
                self.pick([kind, kind, "Int", "U64", "Nat", "Bool"])
                for _ in range(self.rng.randrange(1, 5))
            ],
        ]
        known = {self.name(): t for t in types}
        edges = ["2305843009213693951", "2305843009213693950", "4611686018427387904", "3", "0", "1"]

        def new(v, t):
            same = [u for u in known if known[u] == t]
            if t == "Bool" or self.chance(0.2):
                return Node(t, self.pick(same))
            # Each step can cross the largest number that fits in a word.
            step = self.pick(["1", "2", "7", "100"] if t != "F64" else ["0.5", "1.0"])
            x = Node(t, v, f" {self.pick('+-')} ", self.pick([step, step, self.pick(same)]))
            y = Node(
                t,
                self.pick(
                    [
                        v,
                        v,
                        self.pick(same),
                        *([self.pick(edges)] if t != "U32" and t != "F64" else []),
                    ]
                ),
            )
            if self.chance(0.3):
                return self.bounded(t, x)
            arms = [self.bounded(t, x), y]
            self.rng.shuffle(arms)
            test = (
                Node(
                    "Bool",
                    self.pick(same),
                    f" {self.pick(['<', '<=', '>', '==', '!='])} ",
                    self.pick([self.pick(same), step]),
                )
                if self.chance(0.7)
                else self.test(self.pick(types), known, 1)
            )
            return Node(t, "(if ", test, " then ", arms[0], " else ", arms[1], ")")

        def again():
            args = [y for v, t in known.items() for y in (", ", new(v, t))]
            return Node("term", f"{f}({count} - 1", *args, ")")

        text = " ".join(f"${{{v}}}" for v in known)
        parts = [
            f'{f} : (Nat, {", ".join(types)}) -> Str\n{f}(0, {", ".join(known)}) -> "{text}"\n',
            f"{f}({count}, {', '.join(known)}) -> ",
        ]
        if self.chance(0.4):
            t = self.pick(types)
            parts += ["(if ", self.test(t, known, 1), " then ", again(), " else ", again(), ")"]
        else:
            parts.append(again())
        self.define(*parts)
        for count in ("n", f"{self.rng.randrange(1, 40)}"):
            starts = []
            for t in types:
                edge = self.pick(edges)
                starts.append(
                    self.pick(
                        [self.made(t, "n"), *([edge, edge] if t in ("Nat", "Int", "U64") else [])]
                    )
                )
            self.shown.append(self.name())
            self.let(self.shown[-1], f"{f}({count}, {', '.join(starts)})")

    def long(self):
        """Loops that can do several items at once or write over their input."""
        self.easy = self.chance(0.7)
        ty = self.pick(
            ["U8", "U8", "F64"] if self.easy else ["U8", "F64", "U64", "U32", "Nat", "Bool"]
        )
        size, xs, ys, i = (self.name() for _ in range(4))
        self.let(size, self.pick(["n * 7 + 3", "n * 16", "n * 8", "n + 16", "n * 2 + 40"]))
        self.let(xs, f"List.range({size}).map(|{i}| {self.made(ty, i)})")
        self.let(
            ys,
            f"List.range({self.pick([size, f'{size} + 1', '20'])}).map(|{i}| {self.made(ty, i)})",
        )
        none = self.constant(ty)
        for _ in range(self.pick([1, 2, 3])):
            out, x, y, i, zs = (self.name() for _ in range(5))

            def read(zs, i=i):
                at = self.pick(
                    [
                        i,
                        i,
                        i,
                        f"{i} - 1",
                        f"{i} - 1",
                        f"{i} + 1",
                        f"{i} - 3",
                        f"{i} + {self.rng.randrange(2, 20)}",
                        f"{i} * 2",
                        f"({i} + 1).min({zs}.size() - 1)",
                        f"{i}.min({self.rng.randrange(1, 30)})",
                    ]
                )
                return f"{zs}.get({at}).ok_or({none})"

            one, both = self.number(ty, {x: ty}), self.number(ty, {x: ty, y: ty})
            if self.easy and ty == "U8" and self.chance(0.4):
                # Sums that pass 255 before something else reads them.
                one = Node(ty, "(", one, f") {self.pick(['>> 1', '/ 3', '% 7', '& 24'])}")
            one, both = self.bounded(ty, one), self.bounded(ty, both)
            stencil = ["(\n", *[f"  {v} = {read(zs)}\n" for v in (x, y)], "  ", both, "\n  )"]
            source = self.pick([xs, xs, ys])
            kind = self.rng.randrange(7)
            if kind == 0:
                made = [f"{source}.map(|{x}| ", one, ")"]
            elif kind == 1:
                made = [
                    f"{xs}.map2({self.pick([ys, f'{xs}.drop(1)', f'{xs}.reverse()'])}, |{x}, {y}| ",
                    both,
                    ")",
                ]
            elif kind == 2:
                made = [f"n.times({source}, |{zs}| {zs}.map(|{x}| ", one, "))"]
            elif kind == 3:
                # Each round reads items around the one that it writes.
                made = [
                    f"n.times({source}, |{zs}| List.range({zs}.size()).map(|{i}| ",
                    *stencil,
                    "))",
                ]
            elif kind == 4:
                made = [
                    f"(\n  {zs} = {source}\n  List.range({zs}.size()).map(|{i}| ",
                    *stencil,
                    ")\n  )",
                ]
            elif kind == 5:
                made = [
                    f"List.range({self.pick([size, 'n'])}).fold({source}, |{zs}, {i}| {zs}.set(",
                    self.pick([i, f"{i} + 1", f"{i} * 3 % {size}.max(1)"]),
                    ", ",
                    *stencil,
                    "))",
                ]
            else:
                made = [
                    f"{source}.map2({ys}, |{x}, {y}| ",
                    both,
                    f").keep_if(|{x}| ",
                    self.test(ty, {x: ty}),
                    ")",
                ]
            self.let(out, *made)
            self.shown.append(out)
            if ty != "Bool" and self.chance(0.6):
                total, s = self.name(), self.name()
                item = self.pick([x, f"{x} * {x}", f"{x} + 1" if ty != "F64" else f"{x} * 0.5"])
                zero = "0.0" if ty == "F64" else "0"
                self.let(total, f"{self.pick([out, xs])}.fold({zero}, |{s}, {x}| {s} + {item})")
                self.shown.append(total)
            if self.chance(0.5):
                self.shown.append(source)
            if self.chance(0.4):
                xs = out
        self.easy = False

    def cycle(self):
        """Functions that call each other and return a value with what is left of a list."""
        value = self.pick(["Nat", "U64", "Bool", "Str", "List(Nat)", "(Nat, Str)", "F64"])
        fails = self.chance(0.8)
        known = [self.name("f") for _ in range(self.pick([2, 2, 3, 4]))]
        result = f"({value}, List(Nat))"
        result = f"Result({result}, [Bad, Worse(Nat)])" if fails else result

        def changed(v, n, xs):
            options = {
                "Nat": [f"({v} + {n}) % 1000", f"{xs}.size()"],
                "U64": [f"{v} * 3 + 1", f"U64.wrap({n})"],
                "Bool": [f"!{v}", f"{n} % 3 == 1"],
                "Str": [f'"${{{v}.size()}}a${{{n}}}"', f'"${{{n}}}"'],
                "List(Nat)": [f"{v}.keep(9).append({n})", xs, "[]"],
                "(Nat, Str)": [f'({n}, "${{{xs}.size()}}")'],
                "F64": [f"{v} * 0.5", "1.5"],
            }[value]
            return self.pick([v, v, *options])

        def left(n, xs):
            return self.pick([xs, xs, f"{xs}.drop(1)", f"{xs}.keep(9).append({n})"])

        def done(n, xs, v):
            if fails and self.chance(0.25):
                return f"Error({self.pick(['Bad', f'Worse({n})'])})"
            made = f"({changed(v, n, xs)}, {left(n, xs)})"
            return f"Ok({made})" if fails else made

        def call(n, xs, v, half=True):
            # Two calls each get half of the steps.
            steps = f"{n} / {self.pick([2, 3])}" if half else f"{n} - 1"
            return f"{self.pick(known)}({steps}, {left(n, xs)}, {changed(v, n, xs)})"

        def step(n, xs, v):
            a, ys = self.name(), self.name()
            then = self.pick([done, call])
            kind = self.rng.randrange(6 if fails else 3)
            if kind == 0:
                return call(n, xs, v, half=False)
            if kind < 3:
                mark = "?" if fails else ""
                return f"(\n  ({a}, {ys}) = {call(n, xs, v)}{mark}\n  {then(n, ys, a)}\n)"
            if kind == 3:
                other = self.pick([done, call])
                return (
                    f"{call(n, xs, v)} is (\n  Ok(({a}, {ys})) then {then(n, ys, a)}\n"
                    f"  Error(_) then {other(n, xs, v)}\n)"
                )
            if kind == 4:
                return f"{call(n, xs, v)}.or_else(|_| {then(n, xs, v)})"
            return f"(\n  {a} = {call(n, xs, v)}\n  if {a}.is_ok() then {a} else {then(n, xs, v)}\n)"

        for f in known:
            n, xs, v = (self.name() for _ in range(3))
            parts = [f"{f} : (Nat, List(Nat), {value}) -> {result}\n{f}({n}, {xs}, {v}) -> (\n"]
            parts.append(f"  {n} > 0 else return {done(n, xs, v)}\n")
            if self.chance(0.6):
                test = self.pick([f"{xs}.size() > 2", f"{n} % 2 == 0", f"{xs}.get(0).ok_or(1) < {n}"])
                parts.append(f"  {test} else return {step(n, xs, v)}\n")
            self.define(*parts, f"  {step(n, xs, v)}\n)")
        start = {
            "Nat": "n", "U64": "U64.wrap(n)", "Bool": "n == 1", "Str": '"x"',
            "List(Nat)": "[n]", "(Nat, Str)": '(n, "y")', "F64": "2.0",
        }[value]
        for f in known[:2]:
            x, a, ys = (self.name() for _ in range(3))
            arms = f'Ok(({a}, {ys})) then "${{{a}}} ${{{ys}}}"\n  Error(Bad) then "bad"\n'
            arms += "  Error(Worse(k)) then \"worse ${k}\"\n"
            called = f"{f}({self.pick(['n', 'n * 2', '9', '40'])}, List.range(n), {start})"
            self.let(x, f"{called} is (\n  {arms})" if fails else called)
            self.shown.append(x)

    def slots(self):
        """Read an item of a list, do some work, and then put a new item in its place."""
        record = self.chance(0.5)
        kind = "{items: List(Nat), count: Nat}" if record else "List(Nat)"
        items = (lambda x: f"{x}.items") if record else (lambda x: x)
        f, xs, i, n = self.name("f"), *(self.name() for _ in range(3))

        def grown(x):
            return self.pick([f"{x}.append({n})", f"{x}.drop(1)", f"{x}.keep(5)", x, f"[{i}]"])

        def work(known, seen, depth=0):
            """Lines that change `known` items, and the numbers in `seen`."""
            x, y, z = (self.name() for _ in range(3))
            at = self.pick([i, i, f"{n} % 3", "0", f"({i} + 1) % 4"])
            old = self.pick(known)
            choice = self.pick([0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 7])
            if choice == 0:
                seen.append(x)
                return f"  {x} = {old}.fold({n}, |{y}, {z}| ({y} * 31 + {z}) % 1009)\n"
            if choice == 1:
                seen.append(x)
                again = f"{xs}.get({self.pick([z, i])}).map(|{y}| {items(y)}.size()).ok_or({z})"
                # Changing the item in each round makes the loop need its own copy.
                if self.chance(0.5):
                    again = f"{xs}.get({i}).map(|{y}| {items(y)}.append({z}).size()).ok_or({z})"
                return f"  {x} = List.range({n} % 5).map(|{z}| {again}).sum()\n"
            if choice == 2:
                known.append(x)
                return f"  {x} = {xs}.get({at}).map(|{y}| {items(y)}).ok_or({old})\n"
            if choice == 3:
                known.append(x)
                return f"  {x} = ({n} % 4).times({old}, |{y}| {y}.append({y}.size()))\n"
            if choice == 4:
                seen.append(x)
                return f"  {x} = if {old}.get(0) == Ok({i}) then {n} else {old}.size()\n"
            if choice == 5 and depth == 0:
                return f"  if {old}.size() > {self.pick([2, 9])} return {xs}\n"
            if choice == 6:
                seen.append(x)
                return f"  {x} = {xs}.size()\n"
            known.append(x)
            test = self.pick([f"{n} % 2 == 0", f"{old}.is_empty()", f"{old}.size() < 6"])
            return f"  {x} = if {test} then {grown(old)} else {grown(self.pick(known[:-1]))}\n"

        item = self.name()
        known, seen = [items(item)], [n]
        read = self.pick([
            f"  {xs}.get({i}) is Ok({item}) else return {xs}\n",
            f"  {i} < {xs}.size() else return {xs}\n  {xs}.get({i}) is Ok({item}) else return {xs}\n",
        ])
        lines = [work(known, seen) for _ in range(self.pick([1, 2, 3, 4]))]
        last, total = known[-1], " + ".join(seen[-3:])
        new = self.pick([f"{last}.append({total})", f"{last}.append({total}).keep(12)"])
        if record:
            count = self.pick([f"{item}.count + 1", f"{item}.count", total])
            new = f"{{items: {self.pick([new, new, new, f'{item}.items'])}, count: {count}}}"
        to = self.pick([i, i, i, i, f"{n} % 3"])
        if self.chance(0.4):
            # The list is in a record that some steps return or pass on as it is.
            state, old = self.name(), self.name()
            whole = f"{{all: List({kind}), ticks: Nat, last: Nat}}"
            early = self.pick([state, f"{f}({state}, {i}, 0)", f"{{ticks: 7, *{state}}}"])
            lines = [line.replace(f"return {xs}\n", f"return {early}\n") for line in lines]
            kept = self.pick(["", f"last: {n}, "])
            self.define(
                f"{f} : ({whole}, Nat, Nat) -> {whole}\n{f}({state}, {i}, {n}) -> (\n",
                f"  {n} > 0 else return {state}\n  {xs} = {state}.all\n",
                f"  {xs}.get({i}) is Ok({item}) else return {state}\n",
                *lines,
                f"  {{all: {xs}.set({to}, {new}), ticks: {state}.ticks + 1, {kept}*{state}}}\n)",
            )
            start, out, r = (self.name() for _ in range(3))
            one = "{items: [n], count: 0}" if record else "[n]"
            self.let(start, f"{{all: List.repeat({one}, 4), ticks: 0, last: 0}}")
            step = f"{f}({old}, {r} * 7 % 5, {r})"
            self.let(out, f"List.range(n * 2).fold({start}, |{old}, {r}| {step})")
            self.shown += [out] if self.chance(0.6) else [out, start]
            return
        self.define(
            f"{f} : (List({kind}), Nat, Nat) -> List({kind})\n{f}({xs}, {i}, {n}) -> (\n",
            read,
            *lines,
            f"  {xs}.set({to}, {new})\n)",
        )
        start, out, all_, r = (self.name() for _ in range(4))
        one = "{items: [n], count: 0}" if record else "[n]"
        self.let(start, self.pick([f"List.repeat({one}, 4)", f"[{one}, {one}, {one}]"]))
        rounds = f"List.range(n * 2).fold({start}, |{all_}, {r}| {f}({all_}, {r} * 7 % 5, {r}))"
        self.let(out, rounds)
        self.shown += [out] if self.chance(0.6) else [out, start]

    def program(self):
        kinds = [
            self.slots,
            self.slots,
            self.recurrence,
            self.turns,
            self.turns,
            self.union,
            self.union,
            self.record,
            self.stateful,
            self.long,
            self.cycle,
            self.cycle,
        ]
        for make in self.rng.sample(kinds, self.pick([1, 1, 2])):
            make()
        text = " ".join(f"${{{x}}}" for x in self.shown)
        # Main leaves out a value that nothing reads, and tiny can take long to make it.
        body, later = [], text
        for name, line in reversed(self.body):
            if re.search(rf"\b{name}\b", later):
                body[:0] = line
                later += "".join(map(str, line))
        main = Node(
            "item",
            "main!(host) -> host.run!(|{args}| (\n",
            "  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)\n",
            *body,
            f'  "{text}"\n))\n',
        )
        return Node("program", *self.items, main)


if __name__ == "__main__":
    import sys

    print(render(Data(random.Random(int(sys.argv[1]))).program()))
