"""Compare list loops, pairs and numeric operations with stock Faun."""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def source(body):
    return """main!(host) -> host.run!(|{args}| (
  n = args.get(1).try_map(Nat.from_utf8).ok_or(0)
  """ + body + """
))
"""


def output(image, n):
    result = run([image, str(n)], timeout=5, capture_output=True, check=True)
    assert not result.stderr, result
    return result.stdout


def check(stock, tiny, body, definitions=""):
    with TemporaryDirectory() as folder:
        root = Path(folder) / "main.fn"
        root.write_text(definitions + source(body))
        baseline = root.with_name("stock")
        run([stock, "build", root, "-o", baseline], check=True)
        image = root.with_name("demand")
        run([tiny, "demand", root, "-o", image], check=True)
        for n in (0, 1, 2, 3, 14, 63, 64, 127, 1024):
            got, expected = output(image, n), output(baseline, n)
            assert got == expected, (body, n, got, expected)


def reject(tiny, expr, definitions=""):
    with TemporaryDirectory() as folder:
        root = Path(folder) / "main.fn"
        root.write_text(definitions + source('"${' + expr + '}"'))
        image = root.with_name("demand")
        p = run([tiny, "demand", root, "-o", image], capture_output=True)
        assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, p


if __name__ == "__main__":
    stock, tiny = sys.argv[1:]
    check(stock, tiny, """value = (-18446744073709551615) / 5
  text = "<${value}"
  "${value}|${text}|${n}" """)
    check(stock, tiny, '''xs = [0, 1, 2]
  (left, right) = xs.split_at(n)
  "${head(left)} ${head(right)} ${head(left.reverse())} ${left.concat(right).sum()}"''',
          '''head : List(Nat) -> Nat
head([]) -> 7
head([0, *]) -> 8
head([x, *]) -> x
''')
    reject(tiny, "head([n])", "head([0, *]) -> 1\nhead(_) -> 2\n")
    check(stock, tiny, '''(k, (a, b, c)) = n.times((1, (0, 0, 0)), |(i, (x, y, z))| (
    (u, v, w) = step(i)
    (i + 1, (x + u, y + v, z + w))
  ))
  "${k} ${a} ${b} ${c}"''',
          '''step : Nat -> (Nat, Nat, Nat)
step(i) -> (i, i * 2, i * 3)
''')
    check(stock, tiny, '''(x, (y, z)) = n.times((1, (2, 3)), |(a, (b, c))|
    if a % 2 == 0 then (b, (c + 1, a)) else (c, (a, b + 2))
  )
  "${x} ${y} ${z}"''')
    reject(tiny, "( (a, b, c) = if n == 0 then (1, 2, 3) else (4, (5, 6)) a )")
    reject(tiny, "( (a, b, c) = n.times((1, 2, 3), |(x, y, z)| (x, (y, z))) a )")
    check(stock, tiny, '''a = U8.wrap(n)
  word = U32.of_le_bytes(a, 0x11, 0x80, 0xff)
  xs = List.repeat(n, 3)
  same = xs == [n, n, n]
  changed = xs != xs.set(1, n + 1)
  "${word} ${a.to_nat()} ${same.select(1, 0)} ${changed.select(1, 0)}"''')
    check(stock, tiny, '''seed = List.repeat([], 3)
  rows = List.range(n).fold(seed, |r, i| (
    j = i % 4
    r.update(j, .append(i)).update(j, .append(i))
  ))
  old = seed.update(1, .append(n))
  "${old.flatten().sum()} ${rows.flatten().sum()} ${rows.flatten().size()}"''')
    check(stock, tiny, '''seed = List.repeat([], 3)
  rows = List.range(n).fold(seed, |r, i| (
    a = r.update(i % 3, .append(i))
    b = a.update(i % 3, .append(i))
    old = a.get(i % 3).ok_or([]).size()
    b.update(i % 3, .append(old))
  ))
  "${rows.flatten().sum()}"''')
    check(stock, tiny, '''seed = {cells: [[{items: [1], id: 0}]], last: {id: 0, items: [2]}}
  grid = List.range(n).fold(seed, |g, i| (
    cell = {items: [i, i + 1], id: i}
    {cells: [[cell], [g.last]], last: {id: i, *cell}}
  ))
  a = grid.cells.flatten().map(|c| c.items.sum()).sum()
  "${a} ${grid.last.id} ${grid.last.items.sum()} ${seed.last.items.sum()}"''',
          '''Cell = {id: Nat, items: List(Nat)}
Grid = {last: Cell, cells: List(List(Cell))}
''')
    check(stock, tiny, '''xs = List.repeat([1, 2], 3)
  ys = xs.update(n % 3, .append(n))
  (old, zs) = ys.replace(n, [9])
  "${xs.flatten().sum()} ${ys.flatten().sum()} ${old.sum()} ${zs.flatten().sum()}"''')
    check(stock, tiny, '''xs = List.range(n).map(|i| i % 3 == 0)
  (old, ys) = xs.replace(n / 2, True)
  picked = List.range(11).step_by(n)
  "${xs.count(|x| x)} ${ys.count(|x| x)} ${old.select(1, 0)} ${picked.sum()}"''')
    # A record that nothing declares holds naturals.
    check(stock, tiny, '"${count(n)}"', """Counter = {limits: List(U16)}
count(n) -> (
  x = {limits: [65535, 2]}
  x.limits.sum() - n
)
""")
    check(stock, tiny, '''counters = make(n)
  "${counters.words.sum()} ${counters.limits.sum()}"''',
          '''Counters = {words: List(U32), limits: List(U16)}
make : Nat -> Counters
make(n) -> {words: List.repeat(1, n), limits: [65535, 2]}
''')
    check(stock, tiny, '''xs = List.range(n).map(|i| {key: U64.wrap(i % 9), index: i})
  order = xs.sort_on(.key).fold(0, |s, row| s * 17 % 99991 + row.index)
  ranks = [1, 0, -1, 3, -7].sort()
  direct = List.range(n).sort_on(|i| Int.of_nat(i % 8) - 5)
  "${order} ${ranks.first().ok_or(0)} ${direct.last().ok_or(0)} ${xs.size()}"''',
          '''Item = {key: U64, index: Nat}
''')
    check(stock, tiny, '''a = U16.wrap(n * 256)
  b = U16.wrap(Int.of_nat(n) - 3)
  (u, v, w) = ((a + b).to_nat(), (a - b).to_nat(), (b * b).to_nat())
  "${u} ${v} ${w} ${a.max(b)} ${!a} ${U32.wrap(n)}"''')
    check(stock, tiny, '''xs = List.range(n).map(U16.wrap)
  count = Nat.from_int(Int.of_nat(n) - 3).ok_or(7)
  value = F64.sqrt(F64.round_of_nat(count))
  "${total(xs, n)} ${count} ${value.to_fixed(3)}"''', '''words : List(U16)
words = [65535, 2, 3]
total : (List(U16), Nat) -> Nat
total(xs, i) -> (xs.sum() + words.get(i).ok_or(0)).to_nat()
''')
    # A record can hide an alias to the list or to one of its fields.
    check(stock, tiny, '''xs = List.repeat({value: n, tags: [n]}, 2)
  box = hold(xs)
  ys = change(xs, {value: 1, tags: [n + 1]})
  zs = change(select(ys, box), {value: 2, tags: [n + 2]})
  edits = tags(zs).set(0, 77)
  "${head(box.entries).value} ${head(ys).value} ${head(zs).value} ${tags(zs).sum()} ${edits.sum()}"''', '''Entry = {value: Nat, tags: List(Nat)}
Box = {entries: List(Entry)}
hold : List(Entry) -> Box
hold(xs) -> {entries: xs}
select : (List(Entry), Box) -> List(Entry)
select(_, box) -> box.entries
head : List(Entry) -> Entry
head(xs) -> xs.first().ok_or({value: 0, tags: []})
tags : List(Entry) -> List(Nat)
tags(xs) -> head(xs).tags
change : (List(Entry), Entry) -> List(Entry)
change(xs, item) -> xs.set(0, {value: head(xs).value + item.value, *item})
''')
    check(stock, tiny, '''ys = pick([5]).set(0, n)
  "${ys.sum()} ${items.sum()} ${base.sum()}"''', '''items = List.range(4).map(add)
add : Nat -> Nat
add(n) -> n + base.sum()
base = List.repeat(3, 2)
pick : List(Nat) -> List(Nat)
pick(_) -> items
''')
    check(stock, tiny, '''x = U32.wrap(n) + 0xffffffff
  (a, b, c, d) = (!x).rotate_right(n).to_be_bytes()
  (e, f, g, h) = (x * x).to_le_bytes()
  Str.hex([a, b, c, d, e, f, g, h])''')
    check(stock, tiny, '''xs = List.range(n).map(|i| i + 1)
  zs = [*xs.keep(4), 8, *xs.slice(2, 3), *xs.drop(1024)]
  total = zs.fold_right(0, |x, s| x + 2 * s)
  paired = zs.zip([3, 2]).fold(0, |s, (x, y)| s + x * y)
  complete = zs.blocks(n % 5).complete.fold(0, |s, block| s + block.sum())
  "${total} ${paired} ${complete} ${zs.concat(xs).size()}"''')
    change = """change : (List(Nat), Nat) -> List(Nat)
change(xs, n) -> xs.swap(0, n).append(n)
"""
    check(stock, tiny, '''xs = [1, 2, 3]
  ys = change(xs, n)
  zs = change(xs, 1)
  if n == 2 then "${xs.first().ok_or(0)} ${ys.first().ok_or(0)}"
  else "${xs.sum()} ${ys.sum()} ${zs.sum()} ${ys.first().ok_or(0)}"''', change)
    check(stock, tiny, '''xs = [1, 2, 3]
  sizes = List.range(n).map(|i| change(xs, i).size())
  (a, b) = 3.times((xs, xs), |(a, b)| (change(a, 1), b))
  "${a.sum()} ${b.sum()} ${xs.sum()} ${sizes.sum()}"''', change)
    check(stock, tiny, '''xs = [1, 2]
  alias = if n == 0 then xs else [4, 5]
  ys = change(xs, 1)
  "${alias.first().ok_or(0)} ${ys.first().ok_or(0)} ${alias.size()}"''', change)
    check(stock, tiny, '''(a, b) = 4.times(([], []), |(xs, _)| (
    ys = change(xs, n)
    (ys, ys)
  ))
  zs = change(a, 1)
  "${zs.sum()} ${b.sum()} ${b.size()}"''', change)
    check(stock, tiny, '''groups = count([1, 1, 2, 1])
  prefix = List.range(n).keep_while(|i| i < 4)
  row = [1, 2].fold(List.range(n), |xs, x| xs.append(x))
  "${groups} ${prefix.sum()} ${row.size()} ${row.last().ok_or(0)}"''', '''count : List(U8) -> Nat
count(text is [x, *]) -> (
  run = text.keep_while(|y| x == y)
  1 + count(text.drop(run.size()))
)
count([]) -> 0
''')
    check(stock, tiny, '''xs = List.range(n).map(|i| {index: i, bytes: [U64.of_u32(U32.wrap(i)), U64.zero.not()]})
  lower = take(xs) is (
    Ok((x, _)) then x.bytes.min().ok_or(3)
    Error(_) then 77
  )
  "${sum(xs)} ${lower}"''', '''Item = {index: Nat, bytes: List(U64)}
take : List(Item) -> Result((Item, List(Item)), [Empty])
take([]) -> Error(Empty)
take([only]) -> Ok((only, []))
take([*rest, last]) -> Ok((last, rest))
sum : List(Item) -> U64
sum(xs) -> (
  take(xs) is Ok(({index, bytes}, rest)) else return 999
  bytes.max().ok_or(42) + U64.wrap(index + rest.size())
)
''')
    check(stock, tiny, '''xs = List.range(n).map(|x| x + 2)
  (state, ys) = xs.map_with_state(3, |s, x| (s + x, s * 2 + x))
  a = xs.any(|x| x > 10)
  b = xs.all(|x| x < 10)
  "${state} ${ys.sum()} ${xs.first().ok_or(8)} ${xs.last().ok_or(9)} ${xs.is_empty().select(1, 0)} ${xs.count(|x| x % 2 == 0)} ${a.to_nat()} ${b.to_nat()}"''')
    check(stock, tiny, '''dist = U64.wrap(n).distance(U64.wrap(4))
  x = F64.round_of_nat(n).max(1.0).min(7.0)
  "${n.distance(5)} ${dist.to_nat()} ${x.to_fixed(2)} ${n.min(5)} ${n.max(6)}"''')
    check(stock, tiny, '''(a, b) = n.times((12, 34), |(x, y)| (y, x))
  last = List.range(n).fold(42, |_, i| i)
  sum = List.range(n).fold(a, |s, i| s + i)
  "${a} ${b} ${last} ${sum}"''')
    check(stock, tiny, '''xs = List.range(n).map(|x| x + n).keep_if(|x| x % 3 != 0).map(|x| x * 2)
  ys = xs.with_index().keep_if(|(k, _)| k % 2 == 0).map(|(k, x)| k + x)
  zs = ys.map2(xs, |x, y| x + y)
  "${xs.size()} ${ys.size()} ${zs.sum()}"''')
    check(stock, tiny, '''xs = List.repeat(7, n)
  (a, b) = 5.times((xs, xs), |(prev, _)| (prev.map(|x| x + 1), prev))
  combined = 3.times(a, |row| row.with_index().map(|(i, x)| x + b.get(i).ok_or(0)))
  "${a.sum()} ${b.sum()} ${xs.sum()} ${combined.sum()}"''')
    check(stock, tiny, '''(state, ys) = collect(n)
  (a, b) = reduce(n, (state, ys.sum()))
  (x, y) = List.range(n).fold((2, 3), accumulate)
  "${state} ${ys.sum()} ${a} ${b} ${x} ${y}"''', '''step : (Nat, Nat) -> (Nat, Nat)
step(s, x) -> if x % 2 == 0 then (s + x, x * 2) else (s + 1, s)
collect : Nat -> (Nat, List(Nat))
collect(n) -> List.range(n).map_with_state(1, step)
reduce : (Nat, (Nat, Nat)) -> (Nat, Nat)
reduce(n, (a, b)) -> if n == 0 then (a, b) else reduce(n - 1, (b + 1, a))
accumulate : ((Nat, Nat), Nat) -> (Nat, Nat)
accumulate((a, b), x) -> (b + x, a + 3)
''')
    check(stock, tiny, '''(x, y) = many(n, 3, 4, 5, 6, 7)
  (f, g) = sum(n % 16)
  "${x} ${y} ${f} ${g}"''', '''many : (Nat, Nat, Nat, Nat, Nat, Nat) -> (Nat, Nat)
many(n, a, b, c, d, e) -> if n == 0 then (d, a + b + e) else many(n - 1, b, c, d, e, a + 1)
sum : Nat -> (Nat, Nat)
sum(n) -> if n == 0 then (1, 1) else (
  (a, b) = sum(n - 1)
  (a + b, a)
)
''')
    check(stock, tiny, '''(a, b) = if n == 3 then (4, n) if n == 0 then (n, 7) else (1, n + 2)
  (x, y) = two(n)
  (c, d) = walk(n + 500000, 3, 11)
  "${a} ${b} ${x} ${y} ${c} ${d}"''', '''two : Nat -> (Nat, Nat)
two(n) -> ((if n > 3 then n else 2), n)
walk : (Nat, Nat, Nat) -> (Nat, Nat)
walk(n, a, b) -> if n == 0 then (a, b)
                 if n == 1 then (b, a)
                 else walk(n - 2, b + 1, a)
''')
    check(stock, tiny, '''"${split(n.to_int() * 1234567 - 9999999)} ${mask(U64.wrap(n * 99999999977))}"''', '''split : Int -> Int
split(x) -> x / 8 * 1000003 + x % 8 + x / 1 + x % 1 + x / 3 * 7 + x % 3 + x / 1073741824
mask : U64 -> U64
mask(x) -> x / 8 * 1000003 + x % 1024 + x % 3 + (x | 129) + (x ^ 5) + (x & 1000) + (x ^ 100000)
''')
    check(stock, tiny, '''(a, b) = first(if n == 0 then End else Link(n, End))
  "${a} ${b}"''', '''Chain : [End, Link(Nat, Chain)]
first : Chain -> (Nat, Nat)
first(End) -> (0, 7)
first(Link(x, _)) -> (x, x + 1)
''')
    # The caller can reach equality before either call has a result type.
    for signature in ("", "zero : Nat -> F64\n"):
        check(stock, tiny, '''x = zero(n)
  y = zero(1)
  "${(x == y).select(1, 0)} ${(x != y).select(1, 0)}"''',
              signature + "zero(i) -> if i == 0 then -0.0 else 0.0\n")
    check(stock, tiny, '''x = 0.0 / 0.0
  y = -x
  z = F64.round_of_nat(n)
  "${(x == y).select(1, 0)} ${(x != y).select(1, 0)} ${(x > z).select(1, 0)} ${(-0.0 < z).select(1, 0)}"''')
    step = '''step : (F64, Nat) -> F64
step(x, n) -> (
  if n == 0 return x
  step(x * 0.5 - 1.0, n - 1)
)
'''
    check(stock, tiny, '''x = step(2.0, n)
  y = Int.of_nat(n)
  z = U64.wrap(n)
  "${x.to_fixed(6)} ${(x >= 0.0).select(3, 1)} ${0.125.to_fixed(2)} ${2.5.to_fixed(0)} ${(-0.0).to_fixed(2)} '''
                       '''${-7 / y} ${-7 % y} ${z << n} ${(z ^ 0xffffffffffffffff) % 11}"''', step)
    check(stock, tiny, '''x = F64.round_of_nat(n) - 1.75
  y = F64.round_of_u64(base + U64.wrap(n) + 1024) - F64.round_of_u64(base)
  a = x.integer_part().ok_or(11)
  b = x.integer_part().try_map(Nat.from_int).ok_or(23)
  "${a} ${b} ${y.integer_part().ok_or(0)} ${(1.0 / 0.0).integer_part().ok_or(13)}"''',
          "base : U64\nbase = 0x8000000000000000\n")
    check(stock, tiny, '''(_, initial) = List.range(n).map_with_state(0, |a, i|
    (a + i, {left: a, right: i})
  )
  after = steps.times(initial, .map(move))
  "${total(initial)} ${total(after)}"''', '''steps = 4
Point = {left: Nat, right: Nat}
move : Point -> Point
move(p) -> {left: p.left + p.right, *p}
total : List(Point) -> Nat
total(points) -> points.map(|p| p.left + p.right).sum()
''')
    # Tail calls cycle through both the argument registers and stack slots.
    check(stock, tiny, '''(a, b) = wide(n % 17, 11, 13, 17, 19, 23, 29, 31)
  (c, d) = wide(n % 13, b, n, a, 3, a, b, n)
  "${a} ${b} ${c} ${d}"''', '''wide : (Nat, Nat, Nat, Nat, Nat, Nat, Nat, Nat) -> (Nat, Nat)
wide(n, a, b, c, d, e, f, g) ->
  if n == 0 then (a + 5 * b + c * 3 + d, e + 7 * f + 11 * g)
  if n % 3 == 0 then wide(n - 1, g, a, f, b, e + n, c, d)
  else wide(n - 1, f, g, e, a + b, d, d, c)
''')
    # The first argument to move reads a slot on a cycle but isn't on one.
    check(stock, tiny, '"${f(n % 9, 1, 2, 3, (4, 5), 6, 7)}"',
          '''f : (Nat, Nat, Nat, Nat, (Nat, Nat), Nat, Nat) -> Nat
f(n, a, b, c, (d, e), g, h) ->
  if n == 0 then a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * g + 7 * h
  else f(n - 1, g, h, c, (c, g), e, e)
''')
    # Keep more doubles live than there are XMM registers.
    values = "".join(f"  a{i} = (x + {i}.0) * 0.25\n" for i in range(18))
    total = " + ".join(f"a{i}" for i in range(18))
    check(stock, tiny, '''(a, b) = split(F64.round_of_nat(n))
  "${a.to_fixed(5)} ${b.to_fixed(5)}"''', f'''split : F64 -> (F64, F64)
split(x) -> (
{values}  sum = {total}
  (sum + a17, sum - a17)
)
''')
    for count in (8, 32):
        steps = "  x = x * 0.5 + 1.0\n" * count
        check(stock, tiny, '''"${scale(F64.round_of_nat(n)).to_fixed(12)}"''',
              "scale : F64 -> F64\nscale(x) -> (\n" + steps + "  x\n)\n")
    check(stock, tiny, '''(a, b, c) = List.range(n).fold((0, 1, 2), |(a, b, c), i|
    if i % 2 == 0 then (b, c, a + 1) else (a + i, b + 3, c + 4)
  )
  (d, e, f, g) = n.times((a, b, c, 1.0), |(d, e, f, g)| (f, d + 1, e, g + 0.5))
  "${a} ${b} ${c} ${d} ${e} ${f} ${g.to_fixed(2)}"''')
    for expr in ("List.range(n).keep_if(|x| x).size()",
                 "List.range(n).keep_while(|x| x).size()",
                 "List.range(n).fold(0, |s, i| True)",
                 "n.times((0, 1), |(x, y)| x)",
                 "n.times((0, 1, 2), |(x, y, z)| (y, z, x))",
                 "( (a, b, c) = n.times((0, 1, 2), |(x, y, z)| (y, z)) a )",
                 "( (a, b, c) = if n == 0 then (1, 2, 3) else (4, 5, 6, 7) a )",
                 "(U16.wrap(n) + U32.wrap(n)).to_nat()",
                 "U16.wrap(1.5).to_nat()",
                 "List.repeat(1, n).get(0).ok_or(True)",
                 "List.range(n).map(|(x, y)| x).size()"):
        reject(tiny, expr)
    check(stock, tiny, '''xs = List.repeat(7, 3)
  r = List.range(n).fold({a: xs, b: xs}, shift)
  "${r.a.sum()} ${r.b.sum()} ${xs.sum()}"''', '''Pair = {a: List(Nat), b: List(Nat)}
shift : (Pair, Nat) -> Pair
shift(pair, i) -> {a: pair.b, b: pair.a.map(|x| x + i)}
''')
    check(stock, tiny, '''xs = List.range(n).map(|i| i - 7)
  ys = List.range(n).map(|i| Int.of_nat(i) - 7)
  "${xs.sum()} ${ys.sum()} ${n - 7} ${Int.of_nat(n) - 7}"''')
    check(stock, tiny, '''"${less(3)} ${less(n)} ${signed(3)}"''',
          '''less : Nat -> Nat
less(x) -> x - 7
signed : Int -> Int
signed(x) -> x - 7
''')
    check(stock, tiny, '''xs = pick([5])
  ys = xs.update(n, |x| x + width).set(2, n)
  zs = xs.swap(0, 2).append(11)
  delta = (Int.of_nat(n) - Int.of_nat(width)).abs()
  "${xs.sum()} ${ys.sum()} ${zs.first().ok_or(0)} ${delta}"''', '''base = 12
width = base / 3 + 1
items = [1, 2, 3]
pick : List(Nat) -> List(Nat)
pick(_) -> items
''')
    check(stock, tiny, '''xs = List.repeat(1, 3)
  (a, b) = List.range(n).fold((xs, xs), |(left, right), i| (
    left.update(i % 3, |x| x + 2),
    right.update(i % 3, |x| x + left.get(i % 3).ok_or(0)),
  ))
  "${a.sum()} ${b.sum()} ${xs.sum()}"''')
    # These indices pass 2^61, 2^63 and 2^64.
    check(stock, tiny, '''xs = List.range(9).map(|k| k + n)
  big = 1152921504606846976
  sizes = [0, 1, 2, 3, big, big * 2, big * 8, big * 15, big * 16, big * big * n]
  total = List.range(100).fold(0, |sum, i| (
    a = sizes.get(i / 10).ok_or(0)
    b = sizes.get(i % 10).ok_or(0)
    product = a * b
    ys = xs.set(a * b + 1, 50).update(b * 3 + a * n, |x| x + 7)
    sum * 31 + ys.sum() + xs.get(a * b + a).ok_or(77) + xs.get(product + 2).ok_or(product)
  ))
  "${total}"''')
    # Large numbers in sums, tuples, fallible folds and compared lists.
    check(stock, tiny, '''big = 4000000000000000000 * n
  xs = [big, n, big * big]
  ys = List.range(3).map(|i| if i == 0 then big if i == 1 then n else big * big)
  zs = ys.set(2, big * big + 1)
  items = [Gap, One(big), Two(Int.of_nat(0) - Int.of_nat(big), 200), Gap]
  a = items.try_fold(big, step).ok_or(3)
  b = items.try_fold(big * big, step).ok_or(3)
  c = items.map(signed).sum()
  (k, (p, q, r)) = n.times((1, (0, 0, 0)), |(i, (x, y, z))| (
    (u, v, w) = three(i)
    (i + 1, (x + u, y + v, z + w))
  ))
  same = (xs == ys).select(1, 0) + (xs == zs).select(2, 0) + (xs != zs).select(4, 0)
  "${same} ${a} ${b} ${c} ${k} ${p} ${q} ${r} ${head(xs.reverse())} ${head(ys)}"''',
          '''Item : [Gap, One(Nat), Two(Int, U8), Real(F64)]

step : (Nat, Item) -> Result(Nat, [Limit])
step(total, x) -> x is (
  One(k) then Ok(total * total + k)
  Two(a, b) then Ok(total + b.to_nat())
  _ if total > 1000000000000000000000000000000000000000 then Error(Limit)
  _ then Ok(total + 1)
)

signed : Item -> Int
signed(x) -> x is (
  Two(a, b) then a * a * a - 5
  _ then 0
)

three : Nat -> (Nat, Nat, Nat)
three(i) -> (i * 3000000000000000000, i, i * i * 5000000000000000000)

head : List(Nat) -> Nat
head([]) -> 7
head([0, *]) -> 8
head([x, *]) -> x
''')
    token = "Token : [Gap, One(Nat), Two(Nat, Nat)]\n"
    check(stock, tiny, '''xs = [Gap, One(n), Two(7, 9), Gap]
  answer = xs.try_fold(0, step).ok_or(3)
  "${answer} ${xs.any(|x| x is Gap).select(1, 0)}"''', token + '''step : (Nat, Token) -> Result(Nat, [Limit])
step(total, x) -> x is (
  One(k) then Ok(total + k)
  Two(a, b) then Ok(total + a * 10 + b)
  _ if total > 80 then Error(Limit)
  _ then Ok(total)
)
''')
    reject(tiny, "Two(2, 3) is (Two(a, a) then a _ then 9)", token)
    reject(tiny, "Two(2, 3) is (One(a) then a)", token)
    # Release a parameter just before the division.
    check(stock, tiny, '"${left(Empty, 7, Int.of_nat(n) + 3)}"', '''Tree : [Empty, Node(Int, Tree, Tree)]
left : (Tree, Int, Int) -> Int
left(_, x, y) -> x % y
''')
    # The program checks at exit that every node was released once.
    tree = '''Tree : [Empty, Node(Nat, Tree, Tree)]
make : Nat -> Tree
make(n) -> if n == 0 then Empty else Node(n, make(n - 1), make(n - 2))
total : Tree -> Nat
total(Empty) -> 0
total(Node(n, a, b)) -> n + total(a) + total(b)
last : (Nat, Tree) -> Nat
last(n, _) -> n
apply(f, n) -> f(n) + f(n + 1)
later(n) -> wrap(n)
wrap(n) -> Node(n, make(n % 6), Empty)
'''
    check(stock, tiny, '''k = n % 7
  _ = make(k)
  _ = if k > 3 then make(k) else make(2)
  s = make(k)
  t = later(k)
  one = if k > 2 then total(s) else 7
  both = Node(1, t, Node(k, s, t))
  grown = List.range(k).fold(Empty, |old, i| Node(i, old, s))
  kept = List.range(k).fold(s, |old, _| old)
  nested = List.range(3).map(|i| List.range(k).map(|j| i * j + total(t)).sum()).sum()
  sums = "${one} ${total(both)} ${total(grown)} ${total(kept)} ${nested}"
  "${sums} ${apply(|x| x + total(s), k)} ${last(k, both)}"''', tree)
    many = "".join(f"  t{i} = Node({i % 3}, t{i - 1}, Empty)\n" for i in range(1, 300))
    check(stock, tiny, "t0 = make(n % 5)\n" + many + '''  "${total(t299)} ${total(t150)} ${if n > 3 then total(t9) else 0}"''', tree)
    check(stock, tiny, '"${total(shared) + n}"', tree + "shared = make(3)\n")
    reject(tiny, "[1, 2].update(1, |x| True).size()")
    print("list, pair and numeric checks passed")
