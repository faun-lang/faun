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


# The last use of a record need not be the last use of a field.
check(stock, tiny, '''initial = {values: List.repeat(n, 4), flags: List.repeat(False, 4)}
  first = mark(initial, 0)
  saved_values = first.values
  second = mark(first, 1)
  saved_flags = second.flags
  last = mark(second, 2)
  "${saved_values.sum()} ${saved_flags.count(|x| x)} ${last.values.sum()} ${last.flags.count(|x| x)}"''',
      '''State = {values: List(Nat), flags: List(Bool)}
mark : (State, Nat) -> State
mark({values, flags}, i) -> {values: values.set(i, i + 10), flags: flags.set(i, True)}
''')

# Each call can forward one field unchanged across the loop back edge.
check(stock, tiny, '''initial = {values: List.repeat(n, 4), flags: List.repeat(False, 4)}
  state = List.range(n).fold(initial, advance)
  saved = state.flags
  final = List.range(7).fold(state, advance)
  "${saved.count(|x| x)} ${final.values.sum()} ${final.flags.count(|x| x)} ${initial.values.sum()}"''',
      '''State = {values: List(Nat), flags: List(Bool)}
advance : (State, Nat) -> State
advance(s, i) ->
  if i % 2 == 0 then {values: s.values.set(i % 4, i + 1), *s}
  else {flags: s.flags.set((i / 2) % 4, i % 3 == 1), *s}
''')

# A callback can return a saved version of the state on several iterations.
check(stock, tiny, '''start = {values: List.repeat(n, 3), flags: List.repeat(False, 3)}
  state = List.range(6).fold(start, |s, i| (
    picked = apply(|j| if j % 2 == 0 then start else s, i)
    mark(picked, i % 3)
  ))
  "${state.values.sum()} ${state.flags.count(|x| x)} ${start.values.sum()} ${start.flags.count(|x| x)}"''',
      '''State = {values: List(Nat), flags: List(Bool)}
apply : (Nat -> State, Nat) -> State
apply(f, i) -> f(i)
mark : (State, Nat) -> State
mark(s, i) -> {values: s.values.append(i + 5), flags: s.flags.set(i, True)}
''')

# One call can expose an inner list while a later call changes both fields.
check(stock, tiny, '''seed = {counts: List.repeat(n, 4), items: List.repeat({key: n}, 4)}
  before = step(seed, 0)
  old = items(before)
  next = List.range(4).fold(before, step)
  edits = old.set(1, {key: n + 11})
  "${old.map(.key).sum()} ${edits.map(.key).sum()} ${next.items.map(.key).sum()} ${next.counts.sum()}"''',
      '''Entry = {key: Nat}
State = {counts: List(Nat), items: List(Entry)}
items : State -> List(Entry)
items(s) -> s.items
step : (State, Nat) -> State
step(s, i) -> {counts: s.counts.append(i), items: s.items.set(i, {key: i + 3})}
''')

# Earlier states returned from a loop keep their list storage alive.
check(stock, tiny, '''seed = {counts: List.repeat(n, 3), items: List.repeat({key: n}, 3)}
  (state, history) = List.range(5).map_with_state(seed, |s, i| (step(s, i), s))
  counts = history.map(|s| s.counts.sum()).sum()
  sizes = history.map(|s| s.items.size()).sum()
  "${counts} ${sizes} ${state.counts.sum()} ${state.items.size()}"''',
      '''Entry = {key: Nat}
State = {counts: List(Nat), items: List(Entry)}
step : (State, Nat) -> State
step(s, i) -> {counts: s.counts.set(i % 3, i + 1), items: s.items.append({key: i})}
''')

# A capture's last lexical use still executes once per iteration.
check(stock, tiny, '''seed = {values: List.repeat(n, 4), flags: List.repeat(False, 4)}
  outputs = List.range(4).map(|i| mark(seed, i))
  total = outputs.map(|s| s.values.sum()).sum()
  marked = outputs.map(|s| s.flags.count(|x| x)).sum()
  "${total} ${marked}"''',
      '''State = {values: List(Nat), flags: List(Bool)}
mark : (State, Nat) -> State
mark(s, i) -> {values: s.values.set(i, i + 7), flags: s.flags.set(i, True)}
''')

# Separate records share one field. Updating each must keep the other intact.
check(stock, tiny, '''a = {values: List.repeat(n, 3), flags: List.repeat(False, 3)}
  b = {values: a.values, flags: List.repeat(True, 3)}
  x = bump(a, 0)
  y = bump(b, 1)
  "${x.values.sum()} ${y.values.sum()} ${x.flags.count(|z| z)} ${y.flags.count(|z| z)}"''',
      '''State = {values: List(Nat), flags: List(Bool)}
bump : (State, Nat) -> State
bump({values, flags}, i) -> {values: values.append(i + 1), flags: flags.set(i, False)}
''')

# Short and long folds exercise both ways of keeping new entries alive.
check(stock, tiny, '''seed = {counts: List.repeat(n, 2048), items: List.repeat({key: n}, 4)}
  a = walk(seed, n)
  b = walk(a, 3)
  "${a.items.map(.key).sum()} ${b.items.map(.key).sum()} ${b.counts.sum()} ${seed.counts.sum()}"''',
      '''Entry = {key: Nat}
State = {counts: List(Nat), items: List(Entry)}
walk : (State, Nat) -> State
walk(s, n) -> List.range(n).fold(s, step)
step : (State, Nat) -> State
step(s, i) -> (
  old = s.items.get(i).ok_or({key: i})
  {counts: s.counts.set(i, old.key), items: s.items.append({key: old.key + 3})}
)
''')

# Both fields of the input point at the same buffer.
check(stock, tiny, '''xs = List.repeat(n, 4)
  s = split({left: xs, right: xs})
  "${s.left.sum()} ${s.right.sum()} ${xs.sum()}"''',
      '''State = {left: List(Nat), right: List(Nat)}
split : State -> State
split(s) -> {left: s.left.set(0, 7), right: s.right.append(8)}
''')

# Two arguments can be aliases even when only the first is updated.
check(stock, tiny, '''xs = List.repeat(n, 3)
  ys = stretch(xs, xs, n % 5).concat([n + 1])
  doubled = ys.concat(ys)
  "${xs.sum()} ${ys.sum()} ${doubled.sum()} ${doubled.size()}"''',
      '''stretch : (List(Nat), List(Nat), Nat) -> List(Nat)
stretch(out, _, 0) -> out
stretch(out, source, n) ->
  stretch(out.append(n).concat(source.slice(0, 2)), source, n - 1)
''')

print("list aliases, calls and nested updates ok")
