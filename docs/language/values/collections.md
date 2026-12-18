# Collections

This note owns the standard containers: `List`, the hashed `Map` and `Set`,
the ordered `SortedMap` and `SortedSet`, and how a key states its parts
through `hash_into`. Each container is ordinary Faun in the
[standard library](../../../std/) (`list.fn`, `map.fn`,
`set.fn`, `sorted_map.fn`, `sorted_set.fn`). None is built into the
compiler, and the compiler recognizes nothing about a list by its name.
Each file's signatures and `expect` lines state its methods.

## The containers

- **`List(a)`** is declared `[Nil, Cons(a, List(a))]` and written with
  brackets, `[1, 2, 3]`. A `*` copies another list's elements, and a built
  list may mix copies and elements in any order: `[0, *xs, 8, *ys]` is
  `[0, *xs.append(8).concat(ys)]`, the first list copied extended in place
  where nothing else reads it. A pattern has one `*`. How a list is laid
  out, and when one is written in place, is in
  [memory](../../compiler/memory.md).
- **A lookup that can miss** returns a structural tag, `Err(OutOfBounds)`,
  `Err(Empty)`, `Err(NotFound)` or `Err(Missing)`, so a caller's own
  failures join it in one row ([tags](tags.md)).
- **`set(index, value)`** returns the list with `value` at an index, and
  the list unchanged where the index is past the end. To learn whether it
  is in the list, `get` it or compare it with `len` first.
- **`replace(index, value)`** returns an element and stores `value` in its
  place. It consumes everything it is passed exactly once, so a list may
  contain open files or sockets and a program can still remove one.
  `swap(i, j)` exchanges two elements, and gives the list unchanged when
  either index is past the end.
- **`Map(k, v)`** is a persistent hash map, and `Set(k)` is a map with
  empty values. Every observation of one is in insertion order. Inserting a
  key that is present changes its value and keeps its position. Two maps or
  sets are equal where they contain the same entries, in any order.
  Equality is by lookup, linear in the size.
- **`SortedMap(k, v)` and `SortedSet(k)`** are AVL trees ordered by the
  key's `cmp`. Lookup, insertion and removal are logarithmic in the worst
  case. Every observation is in ascending key order. `len` walks the tree.
- **A container is built from a list by a function of the container**:
  `Set.of_list(keys)`, `SortedMap.counted(values)`,
  `Map.grouped(values, key)`. `Map.from_list(entries)` returns
  `Err(DuplicateKey)` when a key repeats, since no value of the two is the
  obvious one to keep. A set merges repeated keys, since that is what a set
  means.
- **A container's `inspect`** writes the source that builds it, with its
  entries in the order `to_list` returns them: `Set.of_list([2, 1])`, and
  `Map.empty.insert("b", 2).insert("a", 1)` for a map.

## Hashing

A key states its parts through `hash_into : (T, h) -> h`, generic over any
hasher. `Hasher(h)` is an alias for a type with two methods, `write_u64`
and `write_bytes`, and nothing more. So a key can write to a hasher but
never read a digest from one. The numbers, `Bool`, `Str` and `List` define
`hash_into`. A tuple or a closed record has one that writes its members. A
declared type derives the structural one or writes its own
([methods](../forms/methods.md)).

`Map` and `Set` use the standard library's hasher, `Mixer`. The standard
package exports `Mixer` as a type only, so a generic signature over a map
can bound its key, `k.hash_into : (k, Mixer) -> Mixer`. Its seeding and its
digest are not exported. `Map.seeded(seed)` is an empty map whose hashing
starts from `seed`, and `Map.empty` starts from zero.

Any type with the two write methods is a hasher, so a library can write its
own, with containers over it, and reuse every `hash_into` there is.

## Open question: containers taking a policy

Undecided, and not built. A container whose layout depends on how its keys
compare would take that comparison as a type parameter, a policy, whose
methods are what the container requires of a key. The container stores the
policy's value beside its entries, and the policy's type resolves each call
statically.

```ruby ignore
KeyHash(p, k) = where
  p.same : (p, k, k) -> Bool,
  p.feed : (p, k, Mixer) -> Mixer

KeyOrder(p, k) = where
  p.compare : (p, k, k) -> Order
```

`Map` and `Set` would require `KeyHash`, and the sorted containers and the
heap `KeyOrder`. The type gains a trailing parameter, `Map(k, v, p)`.
`empty_by(policy)` and `of_list_by(entries, policy)` take a policy, and
`empty` and `of_list` return a container under `Own`, whose methods are the
key's own `equals`, `hash_into` and `cmp`. `feed` takes the hasher as
`Mixer`, so a policy can write to it and never read a digest.

For it:

- A case-blind map is `Map.empty_by(CaseFold({}))`, passed once, and its
  keys keep their type. A largest-first heap is `Reverse(Own({}))`.
- The policy is in the type, so the checker rejects mixing two maps under
  different policies. Scala's `TreeMap` stores its `Ordering` as a value
  outside the type, so two maps of one type can be ordered two ways and
  merged silently. A comparison passed to each call would let two calls on
  one map disagree.
- It is OCaml's `Map.Make(CaseFold)` without a module language.
- It needs no compiler change: `Own`, `Reverse`, combinators of policies
  and a policy with a field all met their bounds under `faun test`.

Against it:

- Every signature naming a container gains a parameter, `Map(Str, Nat, Own)`.
  A generic signature bounds the policy, `KeyHash(p, k)`, one step further
  from the key.
- A policy is a named type with a block, since functions are never stored.
- Two values of one policy type, `Within(0.01)` and `Within(0.1)`, are not
  distinguished: an operation on two containers keeps the receiver's, so
  `a == b` may differ from `b == a`.
- Nothing in the corpus yet wraps a key only to change how it compares. The
  evidence is from Haskell, Rust and Scala.

Open points:

- Whether an alias should have the methods of the type it names, so
  `Map(k, v) = HashMap(k, v, Own)` keeps signatures as they are without
  default parameters.
- Whether `same`, `feed` and `compare` read well.
- Whether a policy without fields costs nothing in the container's record.

A sort or a `max`, which compares and finishes, would keep taking a
callback.

## Rationale

### Why an insertion-ordered map, with a mixer no program sees?

Nothing a program observes then depends on the hash. Every observation of
a `Map` is in insertion order, so the mixer can change without changing any
program's output, and no test depends on it. The order a reader sees is the
order the program wrote, as in Python's dictionaries since 3.7.

The seed follows from it. A hidden seed chosen per run would need
randomness, and pure code has none: an effect needs the `Host`
([effects](../forms/effects.md)). So the default map starts from zero and
is deterministic. A program that must resist keys chosen to collide passes
`Map.seeded` a seed it obtained as an effect. Insertion order keeps the
seed out of every result. The host's `Entropy` capability provides the
bytes ([host effects](../effects/README.md#clocks-and-entropy)).

The cost is a list of entries beside the index of buckets, removed entries
kept until the next resize, and equality by lookup instead of by walking
two structures side by side.

### Why is the default map hashed rather than ordered?

A hashed map requires `equals` and `hash_into` of a key, and every closed
record and tuple has both. An ordered map requires `cmp`, which a record
does not have ([records](records.md)). So `Map` takes record keys with
nothing declared, `Map.empty.insert({x: 1, y: 2}, "p")`, where a `SortedMap`
would need a wrapper type with a written `cmp`.

### Why are SortedMap and SortedSet AVL trees?

A balanced tree returns keys in order by construction. AVL keeps the tree
balanced on every insertion and removal, so every operation is logarithmic
in the worst case, with no randomness and no input that degrades it. The
tree is persistent: an insertion returns a new tree that shares every
untouched node with the old one.

The constructors are not exported, so the choice can change: a B-tree would
change `sorted_map.fn` and nothing else. The cost against `Map` is a
logarithmic factor and a `cmp` on the key. `len` is also a walk, since the
tree stores heights, not sizes.

### Why is a container built by the container?

The caller chooses which container a list becomes, and the choice decides
both the order and what the key must have. `Map.counted` returns entries in
first-seen order and needs `hash_into`. `SortedMap.counted` returns them in
ascending order and needs `cmp`. As methods on `List`, `group_by` and
`counts` had to pick one container, and the list module depended on the map
module. The cost is that a count reads `Map.counted(words)` and does not
chain as `words.counted()`.

### Why is a map written as the call that builds it?

Every `inspect` writes a value as source writes it, and source has no map
literal. The text reads back as an equal map and names its container, so a
`Map` and a `SortedMap` with the same entries are distinguished. Python's
braces, `{"a": 1}` and `{1, 2}`, are shorter, but braces are records in
Faun: an empty map would be written `{}`, as an empty record is, and the
text would not read back.

A `Map` is written in insertion order, so two equal maps built in different
orders are written differently, as Python's are. Writing the keys in order
would require a `cmp` that nothing else a map does requires. A seeded map
is written without its seed, which its equality ignores too.

The cost is text longer than Python's, and a `Map`'s order showing in it.
The alternative was no text: a container could not be spliced or shown
inside another value, and `"${m.to_list()}"` loses which container it was.

### Why is `hash_into` generic over a hasher it cannot read?

It separates what a key is from how it is mixed. The key's author knows
its parts and their order. The container's author knows how to mix them. A
key that could read a digest could depend on the mixing, and then the mixer
could never change. With a write-only hasher, a key's `hash_into` serves
`Mixer` and any hasher a library writes.

Rust's `Hash` is generic over a `Hasher` too, but that trait has `finish`,
so a key's `hash` can read a digest. Faun's alias omits it. The cost is a
`where Hasher(h)` on each `hash_into` signature.

### Why can a map not take a hasher of its own choosing yet?

With insertion order, a hasher changes only speed and how well a map
resists colliding keys, not what any program returns, and those are
`Mixer`'s job. A library that needs another hasher writes it, with a
container over it, and reuses every `hash_into`.

Comparing keys another way, such as case-blind strings or a reversed order,
is open. Today it takes a wrapper key with its own `equals`, `hash_into` or
`cmp`. A policy, under
[open questions](#open-question-containers-taking-a-policy), would let the
container state it instead.

### Why does a key type have one `equals`, `hash_into` and `cmp`?

Each is defined in the type's own block and nowhere else, so every
container in a program agrees on which keys are equal and how they are
ordered. Methods added to a type from outside its block, or instances
chosen in a scope, would give one type two meanings in one program, and a
map built under one would be read under the other.

The cost is that a second way of comparing a key needs a wrapper type: a
`CiStr` around `Str`, wrapped at every insert and lookup, or the standard
`Reverse` for an order, as in Rust (Haskell's `Down`). The heap library
is a min-heap only, so a heap that returns the largest first wraps its
keys. A wrapper suits a value that means something different everywhere, an
`Email` and not a `Str`. For a comparison only one container needs, the undecided recourse
is a policy.

## History

- **2026-12-14:** a built list came to take elements after the rest,
  `[a, *xs, b]`, and several spreads, `[a, *xs, b, *ys]`.
- **2026-12-14:** `Descending`, a sort key ordered greatest first, was
  added, and renamed `Reverse` the same day.
- **2026-12-16:** `List.put`, which writes at an index and gives the list
  unchanged past the end, became `List.set`. The old `set`, which returned
  `Err(OutOfBounds)` past the end, is gone: check the index with `get` or
  `len` first. A call written for the old `set` no longer checks, since it
  now returns a list, not a `Result`.
- **2026-12-16:** `List.swap(index, value)`, which takes an element out and
  leaves a value in its place, became `List.replace`. `swap(i, j)` now
  exchanges two elements, replacing `exchange`, which reported an index past
  the end. A call written for the old `swap` no longer checks, since it now
  returns a list, not a pair.
- **2026-12-18:** `Map.of_list` and `SortedMap.of_list` kept the later
  value of a repeated key, so a mistake in the list was silently dropped.
  They became `from_list`, which returns `Err(DuplicateKey)`, and a map's
  `inspect` became a chain of `insert` calls, since `from_list` returns a
  `Result`. `Set.of_list` and `SortedSet.of_list` stay.

## Related

- [Tags](tags.md): the structural tags a lookup returns on a miss
- [Records](records.md) and [tuples](tuples.md): keys with `equals` and
  `hash_into` they never declare, and why only tuples have `cmp`
- [Methods](../forms/methods.md): asking for a derived `hash_into`
- [Types](../types.md): `where` bounds and constraint aliases such as
  `Hasher(h)`
- [Memory](../../compiler/memory.md): in-place updates of a list with one
  owner
