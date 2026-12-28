"""Compare list updates through aliases with stock Faun."""
import sys

from lists import check

stock, tiny = sys.argv[1:]

# A transformer can return frozen storage even when it consumes a fresh list.
check(stock, tiny, '''xs = List.repeat(n, 3)
  ys = choose(xs, n).swap(0, 1).append(n)
  zs = choose(xs, n).set(2, 9)
  "${first(ys)} ${ys.size()} ${zs.sum()} ${xs.sum()} ${first(frozen)} ${frozen.sum()}"''',
      '''frozen = List.range(3).map(|i| i + 1)
first : List(Nat) -> Nat
first(xs) -> xs.first().ok_or(0)
choose : (List(Nat), Nat) -> List(Nat)
choose(xs, n) -> if n == 1 then xs if n == 2 then [4, 5, 6] else frozen
''')

# After the call the original and the result can both refer to the same list.
check(stock, tiny, '''xs = List.repeat(n, 3)
  ys = List.repeat(n + 1, 3)
  picked = pick(xs, ys, n)
  left = xs.set(0, 29)
  right = ys.set(1, 31)
  "${left.sum()} ${right.sum()} ${picked.sum()}"''',
      '''pick : (List(Nat), List(Nat), Nat) -> List(Nat)
pick(xs, ys, n) -> if n == 0 then xs else ys
''')

# Both return slots and a field can refer to the same argument.
check(stock, tiny, '''xs = List.repeat(n, 3)
  (a, b) = twice(xs)
  row = {items: b}
  ys = a.append(n)
  zs = b.set(0, 9)
  "${ys.size()} ${ys.sum()} ${zs.sum()} ${row.items.size()} ${row.items.sum()}"''',
      '''Row = {items: List(Nat)}
twice : List(Nat) -> (List(Nat), List(Nat))
twice(xs) -> (xs, xs)
''')

# Each row initially points at the same allocation. Only one row should change.
check(stock, tiny, '''row = List.repeat(n, 3)
  rows = List.repeat(row, 3)
  ys = rows.update(n % 3, .append(11))
  zs = ys.update(1, .set(0, 7))
  "${zs.flatten().sum()} ${zs.flatten().size()} ${ys.flatten().sum()} ${row.sum()}"''')

# A separate call can keep a child after its parent has been consumed.
check(stock, tiny, '''rows = List.range(3).map(|i| List.repeat(i + n, 3))
  first = get(rows, n % 3)
  updated = change(rows, n % 3)
  "${updated.flatten().sum()} ${first.size()} ${first.sum()}"''',
      '''Rows = List(List(Nat))
get : (Rows, Nat) -> List(Nat)
get(rows, i) -> rows.get(i).ok_or([])
change : (Rows, Nat) -> Rows
change(rows, i) -> rows.update(i, .append(11))
''')

# On a miss, replace returns the proposed child and leaves its parent alone.
check(stock, tiny, '''row = List.repeat(n, 3)
  rows = List.repeat(row, 2)
  (old, next) = rows.replace(n, row)
  ys = old.set(1, 7)
  "${ys.sum()} ${next.flatten().sum()}"''')

# One iteration can put the same new child in both slots of the next iteration.
check(stock, tiny, '''xs = List.repeat(n, 3)
  (a, b) = 4.times((xs, xs), |(left, right)| (
    row = left.append(right.sum())
    (row, row)
  ))
  ys = a.set(0, 9)
  "${ys.sum()} ${b.sum()} ${xs.sum()}"''')

# The last lexical use of a capture may still run many times.
check(stock, tiny, '''xs = List.repeat(n, 3)
  rows = List.range(4).map(|i|
    List.range(3).map(|j| xs.append(i + j).sum())
  )
  "${rows.flatten().sum()}"''')

# An inner fold must keep the outer accumulator alive across its checkpoint.
check(stock, tiny, '''start = List.repeat(List.repeat(n, 3), 3)
  rows = List.range(5).fold(start, |grid, i|
    List.range(4).fold(grid, |state, j| (
      old = grid.get(j % 3).ok_or([])
      state.update(i % 3, .append(old.sum() % 17))
    ))
  )
  "${rows.flatten().sum()} ${rows.flatten().size()} ${start.flatten().sum()}"''')

# The callback returns its environment through a call.
check(stock, tiny, '''xs = List.repeat(n, 3)
  saved = apply(|i| if i == 1 then xs else xs.append(i), n)
  ys = xs.set(0, 11)
  "${ys.sum()} ${saved.sum()} ${saved.size()}"''',
      '''apply : (Nat -> List(Nat), Nat) -> List(Nat)
apply(f, n) -> f(n)
''')

# An update can receive the very row it replaces, through a separate argument.
check(stock, tiny, '''row = List.repeat(n, 3)
  rows = List.repeat(row, 3)
  next = change(rows, row, n % 3)
  ys = row.set(1, 23)
  "${next.flatten().sum()} ${ys.sum()}"''',
      '''Rows = List(List(Nat))
change : (Rows, List(Nat), Nat) -> Rows
change(rows, row, i) -> rows.update(i, |old| old.append(row.sum()))
''')

# A loop may retain every previous version of its accumulator.
check(stock, tiny, '''xs = List.repeat(n, 3)
  (last, rows) = List.range(5).map_with_state(xs, |row, i| (row.append(i), row))
  "${rows.flatten().sum()} ${rows.flatten().size()} ${last.sum()} ${last.size()}"''')

# The two inputs may die at different calls, even when the results travel together.
check(stock, tiny, '''flags = List.repeat(False, 4)
  values = List.repeat(n, 4)
  (a, b) = mark((flags, values), 1)
  (c, d) = mark((a, values), 2)
  (e, f) = mark((a, b), 3)
  "${c.count(|x| x)} ${d.sum()} ${e.count(|x| x)} ${f.sum()} ${flags.count(|x| x)}"''',
      '''mark : ((List(Bool), List(Nat)), Nat) -> (List(Bool), List(Nat))
mark((flags, values), i) -> (flags.set(i, True), values.append(i))
''')

# The same row can grow twice in one step. A missing row stays missing.
check(stock, tiny, '''blank = List.repeat([], 4)
  rows = List.range(n).fold(blank, |grid, i|
    grid.update(i % 5, .append(i)).update(i % 5, .append(i + 1))
  )
  touched = blank.update(1, .append(n))
  "${touched.flatten().sum()} ${rows.flatten().sum()} ${rows.flatten().size()} ${rows.get(2).ok_or([]).sum()}"''')

# An update cannot discard an earlier version still readable in the same step.
check(stock, tiny, '''rows = List.range(n).fold(List.repeat([], 4), |grid, i| (
    row = i % 4
    next = grid.update(row, .append(i))
    old = grid.get(row).ok_or([])
    next.update(row, .append(old.size()))
  ))
  "${rows.flatten().sum()} ${rows.flatten().size()}"''')

print("list aliases, calls and nested updates ok")
