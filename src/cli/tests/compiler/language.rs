//! Tests the language as Ori defines it, one case at a time, by what a program
//! returns. The programs that must be rejected are in `refused/`, each with the
//! reason beside it.

use crate::support::Package;

struct Program {
    name: &'static str,
    source: &'static str,
    expected: u32,
}

const RUNNING: &[Program] = &[
    Program {
        name: "a wrapped record is taken out, updated and wrapped again",
        source: "Scheduler : {queued: Nat, held: Nat}
         Boxed(a) : {value: a, count: Nat}

         bumped : Scheduler -> Scheduler
         bumped(scheduler) -> (
           Scheduler(fields) = scheduler
           Scheduler({queued: scheduler.queued + 1, *fields})
         )

         main!(host) -> (
           args = host.args!()
           s = bumped(bumped(Scheduler({queued: args.size(), held: 40})))
           Scheduler(record) = s
           plain = {held: 2, *record}
           boxed = Boxed({value: \"ab\", count: 1})
           Boxed(inner) = boxed
           again = Boxed({count: boxed.count + 1, *inner})
           host.exit!(U8.wrap(s.queued + s.held + plain.held * 40 + again.count * 10 + again.value.size()))
         )",
        expected: 145,
    },
    Program {
        name: "a type variable of the signature comes before a value of its name",
        source: "a = {zero: 90}

         Meters : Nat.(
           zero : Meters
           zero = Meters(7)

           of_nat : Nat -> Meters
           of_nat(n) -> Meters(n)
         )

         start : (a, Nat) -> (a, a) where a.zero : a & a.of_nat : Nat -> a
         start(_, n) -> (a.zero, a.of_nat(n))

         other : b -> Nat
         other(_) -> a.zero

         main!(host) -> (
           (Meters(zero), Meters(n)) = start(Meters(1), host.args!().size() + 1)
           host.exit!(U8.wrap(zero * 10 + n + other(1)))
         )",
        expected: 162,
    },
    Program {
        name: "a wrapper's constructor around an update copies a value of the wrapper",
        source: "Scheduler : {queued: Nat, held: Nat}
         Boxed(a) : {value: a, count: Nat}
         Cursor : {at: Nat, line: {number: Nat, column: Nat}}

         bumped : Scheduler -> Scheduler
         bumped(scheduler) -> Scheduler({queued: scheduler.queued + 1, *scheduler})

         counted : (Boxed(Str), List(Nat)) -> Boxed(Str)
         counted(start, xs) -> xs.fold(start, |boxed, x| Boxed({count: boxed.count + x, *boxed}))

         stepped : Cursor -> Cursor
         stepped(cursor) -> Cursor({at: cursor.at + 1, line.column: cursor.line.column + 2, *cursor})

         main!(host) -> (
           args = host.args!()
           s = bumped(bumped(Scheduler({queued: args.size(), held: 40})))
           held = [1, 2, 3].fold(s, |state, x| Scheduler({held: state.held + x, *state}))
           boxed = counted(Boxed({value: \"abc\", count: 1}), [4, 5])
           cursor = stepped(stepped(Cursor({at: 0, line: {number: 7, column: 1}})))
           host.exit!(U8.wrap(s.queued + held.held + boxed.count * 10 + boxed.value.size() + cursor.at + cursor.line.column + cursor.line.number))
         )",
        expected: 166,
    },
    Program {
        name: "a wrapper's constructor copies a wrapper that a field or a method gives",
        source: "Scheduler : {queued: Nat, held: Nat}.(
           drained : Scheduler -> Scheduler
           drained(scheduler) -> Scheduler({held: 0, *scheduler})
         )
         Machine : {scheduler: Scheduler, ticks: {low: Nat, high: Nat}}

         field : {scheduler: Scheduler} -> Scheduler
         field(machine) -> Scheduler({queued: 5, *machine.scheduler})

         method : Scheduler -> Scheduler
         method(scheduler) -> Scheduler({queued: scheduler.queued + 1, *scheduler.drained()})

         path : {machine: Machine} -> Machine
         path(room) -> Machine({ticks.low: 9, *room.machine})

         main!(host) -> (
           args = host.args!()
           scheduler = Scheduler({queued: args.size(), held: 40})
           field = field({scheduler})
           method = method(scheduler)
           path = path({machine: Machine({scheduler, ticks: {low: 1, high: 3}})})
           host.exit!(U8.wrap(field.queued + field.held + method.queued * 50 + method.held + path.ticks.low + path.ticks.high))
         )",
        expected: 157,
    },
    Program {
        name: "a value right of an `|` has names of its own, at types of their own",
        source: "asked : (Result(Nat, [Gone]), List(Bool), Result(Bool, [Gone])) -> Nat
         asked(r, xs, s) -> (
           listed = if r is Ok(n) | xs.any(|n| n) then 1 else 0
           counted = if r is Ok(n) | (
             n = xs.is_empty()
             n
           ) then 2 else 0
           denied = if r is Ok(n) | !(s is Ok(n) & n) then 4 else 0
           listed + counted + denied
         )

         main!(host) -> (
           args = host.args!()
           few = asked(Error(Gone), [args.is_empty(), True], Ok(True))
           more = asked(Error(Gone), [], Error(Gone))
           host.exit!(U8.wrap(few * 10 + more))
         )",
        expected: 16,
    },
    Program {
        name: "a binding and a lambda's parameter take alternatives that match every value",
        source: "Shape : [Circle(Nat), Square(Nat)]

         size : (Shape, Nat) -> Result(Nat, Nat)
         size(shape, limit) -> Ok(1 + (
           (Circle(n) | Square(n)) = shape
           k = if n > limit then Error(n)? else n
           k * 2
         ))

         or_code : Result(Shape, Nat) -> Nat
         or_code(made) -> (
           (Circle(n) | Square(n)) = made is (
             Ok(shape) then shape
             Error(code) return code
           )
           n
         )

         with : (Shape, Nat -> Nat, (Shape, Nat -> Nat) -> Nat) -> Nat
         with(shape, more, use) -> use(shape, more)

         main!(host) -> (
           n = host.args!().size()
           (Ok(small) | Error(small)) = size(Circle(n), 5)
           (Ok(large) | Error(large)) = size(Square(n + 8), 5)
           kept = [Ok(n), Error(30)].map(|(Ok(v) | Error(v))| (
             if v > 20 return 20
             v + small
           ))
           named = [(1, n), (2, 40)].map(|((1, v) | (v, _))| v).sum()
           passed = with(Square(n), |v| v + large, |(Circle(v) | Square(v)), more| more(v))
           host.exit!(U8.wrap(kept.sum() + named + passed + or_code(Ok(Circle(n))) + or_code(Error(50))))
         )",
        // n is 1: small is 3 and large is 9; 4 + 20 + 1 + 2 + 10 + 1 + 50
        expected: 88,
    },
    Program {
        name: "a lambda's parameters unpack wrappers as a clause's do",
        source: "Box : [Box(Nat)]
         Point : {x: Nat, y: Nat}
         Pair : [Pair(Box, Point)]
         Finder : [Finder(Str)].(
           width : Finder -> Nat
           width(Finder(text)) -> text.size() * 10
         )

         main!(host) -> (
           args = host.args!()
           n = args.size()
           boxes = [Box(n), Box(2)].map(|Box(m)| m + 1).sum()
           points = [Point({x: n, y: 3})].map(|Point({x, y})| x + y).sum()
           nested = [(Pair(Box(4), Point({x: 5, y: 0})), n)].map(|(Pair(Box(a), Point({x, *})), b)| a + x + b).sum()
           named = [Finder(\"ab\")].fold(0, |total, finder is Finder(text)| total + text.size() + finder.width())
           host.exit!(U8.wrap(boxes + points * 10 + nested + named))
         )",
        expected: 77,
    },
    Program {
        name: "arithmetic between numerals is exact, and wraps with a value the program computes",
        source: "row = 40
         page = row * 5
         chunk = 64 * 1024
         below : Int
         below = 1 - 3 + 4
         top : U8
         top = 200 + 55
         main!(host) -> (
           args = host.args!()
           x = U16.wrap(args.size() + 63)
           wrapped = x * 1024
           stopped = args.size() - 3
           low = U8.wrap(args.size()) - 2
           host.exit!(if wrapped == 0 & stopped == 0 & low == top & chunk == 65536 & below == 2 & U16.wrap(chunk) == 0
             then page else 1)
         )",
        expected: 200,
    },
    Program {
        name: "a list built with elements and lists after its rest joins them in order",
        source: "main!(host) -> (
           args = host.args!()
           xs = List.range(args.size() + 2)
           one = [*xs, 7]
           several = [5, *xs, 8, 9]
           empty = [*[], 4]
           joined = [*xs, *one, 6, *xs]
           host.exit!(U8.wrap(several.fold(0, |sum, x| sum * 2 + x) + one.get(3).ok_or(0) * 5 + empty.sum() - joined.fold(0, |sum, x| sum * 3 + x) % 7))
         )",
        expected: 234,
    },
    Program {
        name: "a lambda's parameter takes the record out of a wrapper to update it",
        source: "Box : {n: Nat, label: Str}
         Boxed(a) : {value: a, count: Nat}

         bump : (Box, List(Nat)) -> Box
         bump(box, xs) -> xs.fold(box, |Box(fields), x| Box({n: fields.n + x, *fields}))

         counted : (Boxed(Str), List(Nat)) -> Boxed(Str)
         counted(boxed, xs) -> xs.fold(boxed, |Boxed(fields), x| Boxed({count: fields.count + x, *fields}))

         main!(host) -> (
           args = host.args!()
           box = bump(Box({n: args.size(), label: \"ab\"}), [2, 3])
           boxed = counted(Boxed({value: \"abc\", count: 1}), [4, 5])
           plain = [1, 2].fold({n: 0, m: 7}, |record, x| {n: record.n + x, *record})
           host.exit!(U8.wrap(box.n * 10 + box.label.size() + boxed.count + boxed.value.size() + plain.n + plain.m))
         )",
        expected: 85,
    },
    Program {
        name: "an unsigned definition needs a method through a bound that uses the definition",
        source: "Tree : [Leaf(Nat), Node(List(Tree))].(
           compare(a, b) -> value(a).compare(value(b))
         )

         value(Leaf(n)) -> n
         value(Node(trees)) -> trees.max() is (
           Ok(tree) then value(tree)
           Error(_) then 0
         )

         Size : [Size(Nat)].(
           compare(Size(a), Size(b)) -> a.compare(b)
         )

         Row : [Row(List(Size))].(
           compare(a, b) -> widest(a).compare(widest(b))
         )

         widest(Row(sizes)) -> sizes.max().ok_or(Size(0))

         main!(host) -> (
           tree = [Node([Leaf(1), Leaf(5)]), Node([Leaf(2), Node([])])].max()
           rows = Row([Size(1), Size(9)]) > Row([Size(8), Size(2)])
           host.exit!(U8.wrap(tree.map(value).ok_or(0) + (if rows then 10 else 0)))
         )",
        expected: 15,
    },
    Program {
        name: "an unsigned definition needs an unsigned method only through a bound",
        source: "Size : [Size(Nat)].(
           compare(Size(a), Size(b)) -> a.compare(b)
         )

         Key : [Key(Nat)].(
           equals(Key(a), Key(b)) -> a == b
           hash_into(Key(a), hasher) -> a.hash_into(hasher)
         )

         Sum : [Sum(Nat)].(
           zero = Sum(0)
           add(Sum(a), Sum(b)) -> Sum(a + b)
         )

         Square : [Square(Nat)].(
           area(Square(side)) -> side * side
         )

         Tile(a) : [Tile(a)].(
           covered : Tile(a) -> Nat where a.area : a -> Nat
           covered(Tile(shape)) -> shape.area()
         )

         covers : List(a) -> Nat where a.covered : a -> Nat
         covers(tiles) -> tiles.map(|tile| tile.covered()).sum()

         largest = [Size(2), Size(3)].max()
         found = [Key(1), Key(2)].contains(Key(2))
         numbers = Map.empty.insert(Key(1), 10)
         total = [Sum(4), Sum(5)].sum()
         covered = covers([Tile(Square(6))])

         main!(host) -> (
           Size(size) = largest.ok_or(Size(0))
           Sum(sum) = total
           number = if found then numbers.get(Key(1)).ok_or(0) else 100
           host.exit!(U8.wrap(size + sum + number + covered))
         )",
        expected: 58,
    },
    Program {
        name: "unsigned methods spelled alike need only the bounds of what they use",
        source: "Day : [Monday, Friday].(
           number : Day -> Nat
           number(Monday) -> 1
           number(Friday) -> 5
         
           since(day, other) -> day.number() + 7 - other.number()
           until(day, other) -> other.since(day)
         )
         
         Date : [Date(Nat)].(
           since(date, other) -> date.until(other)
           until(Date(a), Date(b)) -> b - a
         )
         
         main!(host) -> host.exit!(U8.wrap(Monday.until(Friday) * 10 + Date(3).since(Date(5))))",
        expected: 112,
    },
    Program {
        name: "an unsigned definition meets the bounds of one it calls that calls it",
        source: "even(n, stop) -> if n == 0 then 1 else odd(n - 1, stop)
         
         odd(n, stop) -> if n == 0 | stop > 5 then 2 else even(n - 1, stop)
         
         main!(host) -> host.exit!(U8.wrap(even(4, 2) * 10 + odd(4, 9)))",
        expected: 12,
    },
    Program {
        name: "a numeral an expression's arms test is tested as a clause's is",
        source: "bucket : Nat -> Nat
         bucket(x) -> x is (
           70 then 1
           200 then 2
           _ then 0
         )
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(bucket(n + 69) * 10 + bucket(n + 199) + bucket(n)))
         )",
        expected: 12,
    },
    Program {
        name: "numerals past what is taken apart beside a successor are each tested once",
        source: "import faun {Succ}

         f : Nat -> Nat
         f(0) -> 3
         f(2000) -> 1
         f(70) -> 5
         f(Succ(n)) -> if n > 100 then 7 else n % 50
         
         main!(host) -> (
           args = host.args!()
           k = args.size()
           host.exit!(U8.wrap(f(k - 1) + f(k + 1999) * 10 + f(k + 69) * 20 + f(k + 9) + f(k + 300)))
         )",
        expected: 129,
    },
    Program {
        name: "a bound asking its own method again at the same types is met where it is asked",
        source: "Box(a) : [B(a)].(
           foo : (Box(a), b) -> Nat where b.foo : (b, b) -> Nat
           foo(_, _) -> 6
         )
         
         main!(host) -> host.exit!(U8.wrap(B(1).foo(B(2))))",
        expected: 6,
    },
    Program {
        name: "a bound on a constructor that can refuse is met by every type with one, refusing with its own",
        source: "Level : Nat.(
           from_nat : Nat -> Result(Level, [TooHigh])
           from_nat(n) if n <= 9 then Ok(Level(n))
           from_nat(_) -> Error(TooHigh)
         
           rung : Level -> Nat
           rung(Level(n)) -> n
         )
         
         made : (Nat, a) -> a where a.from_nat : Nat -> Result(a, e)
         made(n, otherwise) -> a.from_nat(n).ok_or(otherwise)
         
         main!(host) -> (
           level = made(7, Level(1)).rung() + made(12, Level(1)).rung()
           byte = made(200, U8.wrap(1)).to_nat() + made(300, U8.wrap(1)).to_nat()
           integer = made(20, -1).abs()
           host.exit!(U8.wrap(level + byte + integer + made(3, 0)))
         )",
        expected: 232,
    },
    Program {
        name: "a numeral at a signature's variable is what the type handed answers, as one inferred is",
        source: "bumped : a -> a where a.add : (a, a) -> a & a.from_nat : Nat -> Result(a, e)
         bumped(x) -> x + 3
         
         lowered : a -> a where a.add : (a, a) -> a & a.from_nat : Nat -> Result(a, e) & a.neg : a -> a
         lowered(x) -> x + -3
         
         main!(host) -> host.exit!(bumped(U8.wrap(4)) + U8.wrap(bumped(10) + lowered(-1).abs()))",
        expected: 24,
    },
    Program {
        name: "a record holding itself through another record is held whole there",
        source: "import faun.host {Host, InputFile}
         
         Wrap(a) : {x: a}
         Node : {file: InputFile, next: Wrap(Node)}
         
         count : Node -> Nat
         count(_) -> 0
         
         main!(host) -> host.exit!(9)",
        expected: 9,
    },
    Program {
        name: "clauses ending a list in fewer elements each try the next once, not once for each way the last fails",
        source: "f : List(Nat) -> Nat
         f([*_, a0, a1, a2, a3, a4, a5, a6, a7]) -> 8 * 10 + a0
         f([*_, a0, a1, a2, a3, a4, a5, a6]) -> 7 * 10 + a0
         f([*_, a0, a1, a2, a3, a4, a5]) -> 6 * 10 + a0
         f([*_, a0, a1, a2, a3, a4]) -> 5 * 10 + a0
         f([*_, a0, a1, a2, a3]) -> 4 * 10 + a0
         f([*_, a0, a1, a2]) -> 3 * 10 + a0
         f([*_, a0, a1]) -> 2 * 10 + a0
         f([*_, a0]) -> 1 * 10 + a0
         f([]) -> 0
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(f([n, 2, 3]) + f([n]) + f([]) + f([n, 1, 1, 1, 1, 1, 1, 1, 1, 1])))
         )",
        expected: 123,
    },
    Program {
        name: "guarded clauses each fall through to the next once, not once for each way the guard fails",
        source: "Opt : [Some(Nat), None]
         
         g : Opt -> Nat
         g(x) if x is Some(y) & y == 0 then 0
         g(x) if x is Some(y) & y == 1 then 1
         g(x) if x is Some(y) & y == 2 then 2
         g(x) if x is Some(y) & y == 3 then 3
         g(x) if x is Some(y) & y == 4 then 4
         g(x) if x is Some(y) & y == 5 then 5
         g(x) if x is Some(y) & y == 6 then 6
         g(x) if x is Some(y) & y == 7 then 7
         g(x) if x is Some(y) & y == 8 then 8
         g(x) if x is Some(y) & y == 9 then 9
         g(x) if x is Some(y) & y == 10 then 10
         g(x) if x is Some(y) & y == 11 then 11
         g(x) if x is Some(y) & y == 12 then 12
         g(x) if x is Some(y) & y == 13 then 13
         g(x) if x is Some(y) & y == 14 then 14
         g(x) if x is Some(y) & y == 15 then 15
         g(x) if x is Some(y) & y == 16 then 16
         g(x) if x is Some(y) & y == 17 then 17
         g(_) -> 50
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(g(Some(n + 4)) + g(Some(n + 40)) + g(None)))
         )",
        expected: 105,
    },
    Program {
        name: "a match in a clause's guard has guards that read the names around it",
        source: "Opt : [Some(Nat), None]
         
         above : (Nat, Nat) -> Opt
         above(a, b) -> if a > b then Some(a * b) else None
         
         f : (Str, Nat) -> Nat
         f(s, a) if (above(a, 2) is (
           Some(y) if above(y, a) is Some(z) & z > a then z + a
           Some(y) if above(y, 1) is Some(z) & z > 5 then z
           _ then a
         )) > 3 then 10
         f(s, a) if s.size() > 4 then a
         f(_, _) -> 11
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           short = \"abc\"
           host.exit!(U8.wrap(f(short, n) * 5 + f(short, n + 3) + f(\"abcde\", n + 1)))
         )",
        expected: 55 + 10 + 2,
    },
    Program {
        name: "guarded arms each fall through to the next once, and read the names around them",
        source: "Opt : [Some(Nat), None]
         
         above : (Nat, Nat) -> Opt
         above(a, b) -> if a > b then Some(a) else None
         
         g : (Nat, Nat, Nat) -> Nat
         g(n, limit, base) -> n is (
           0 then base
           _ if above(limit, 0) is Some(y) & y < 2 then y + base
           _ if above(limit, 1) is Some(y) & y < 3 then y + base
           _ if above(limit, 2) is Some(y) & y < 4 then y + base
           _ if above(limit, 3) is Some(y) & y < 5 then y + base
           _ if above(limit, 4) is Some(y) & y < 6 then y + base
           _ if above(limit, 5) is Some(y) & y < 7 then y + base
           _ if above(limit, 6) is Some(y) & y < 8 then y + base
           _ if above(limit, 7) is Some(y) & y < 9 then y + base
           _ if above(limit, 8) is Some(y) & y < 10 then y + base
           _ if above(limit, 9) is Some(y) & y < 11 then y + base
           _ if above(limit, 10) is Some(y) & y < 12 then y + base
           _ if above(limit, 11) is Some(y) & y < 13 then y + base
           _ if above(limit, 12) is Some(y) & y < 14 then y + base
           _ if above(limit, 13) is Some(y) & y < 15 then y + base
           _ if above(limit, 14) is Some(y) & y < 16 then y + base
           _ if above(limit, 15) is Some(y) & y < 17 then y + base
           _ if above(limit, 16) is Some(y) & y < 18 then y + base
           _ if above(limit, 17) is Some(y) & y < 19 then y + base
           _ if above(limit, 18) is Some(y) & y < 20 then y + base
           _ if above(limit, 19) is Some(y) & y < 21 then y + base
           _ then 50
         )
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(g(0, n, 3) + g(n, n + 4, 10 * n) + g(n, n + 40, n)))
         )",
        expected: 3 + 15 + 50,
    },
    Program {
        name: "a guard of alternatives each testing goes on to the next clause once",
        source: "h : (Bool, Bool) -> Nat
         h(a, b) if (a is True | b is True) & (a is True | b is True) & (a is True | b is True) & (a is True | b is True) & (a is True | b is True) & (a is True | b is True) then 7
         h(_, _) -> 3
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(h(n == 1, False) * 10 + h(False, n == 2)))
         )",
        expected: 73,
    },
    Program {
        name: "a chain of else ifs each testing is written once, not once for each part of the tests before",
        source: "Opt : [Some(Nat), None]
         
         pick : Opt -> Nat
         pick(o) -> (
           if o is Some(y) & y == 0 then 100
           if o is Some(y) & y == 1 then 1
           if o is Some(y) & y == 2 then 2
           if o is Some(y) & y == 3 then 3
           if o is Some(y) & y == 4 then 4
           if o is Some(y) & y == 5 then 5
           if o is Some(y) & y == 6 then 6
           if o is Some(y) & y == 7 then 7
           if o is Some(y) & y == 8 then 8
           if o is Some(y) & y == 9 then 9
           if o is Some(y) & y == 10 then 10
           if o is Some(y) & y == 11 then 11
           if o is Some(y) & y == 12 then 12
           if o is Some(y) & y == 13 then 13
           if o is Some(y) & y == 14 then 14
           if o is Some(y) & y == 15 then 15
           if o is Some(y) & y == 16 then 16
           if o is Some(y) & y == 17 then 17
           if o is Some(y) & y == 18 then 18
           if o is Some(y) & y == 19 then 19
           if o is Some(y) & y == 20 then 20
           if o is Some(y) & y == 21 then 21
           else 50
         )
         
         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(pick(Some(n + 6)) + pick(Some(n + 60)) + pick(None)))
         )",
        expected: 107,
    },
    Program {
        name: "a buffer handed through many ifs in a step is asked about once for each",
        source: "work : (List(U8), Nat) -> Nat
         work(xs, n) -> worked(xs, 0, 0, n)

         worked : (List(U8), Nat, Nat, Nat) -> Nat
         worked(xs, i, count, n) if i >= n then xs.size() + count
         worked(xs, i, count, n) -> (
           xs = xs.set(i % 3, U8.wrap(i % 200))
           (xs, count) = if i % 2 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 3 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 4 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 5 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 6 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 7 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 8 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 9 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 10 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 11 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 12 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 13 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 14 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 15 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 16 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 17 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 18 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 19 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 20 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 21 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 22 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 23 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 24 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 25 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 26 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 27 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 28 == 0 then (xs, count + 1) else (xs, count)
           (xs, count) = if i % 29 == 0 then (xs, count + 1) else (xs, count)
           worked(xs, i + 1, count, n)
         )
         
         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(work([1, 2, 3], args.size())))
         )",
        expected: 31,
    },
    Program {
        name: "a walk building a list whose base case answers something else of it compiles",
        source: "w : (List(Nat), List(Nat)) -> Nat
         w(xs, built) -> xs is (
           [] then built.size()
           [x, *rest] then w(rest, built.append(x + 1))
         )

         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(w([1, 2, 3].keep(args.size() + 1), [])))
         )",
        expected: 2,
    },
    Program {
        name: "a helper doubling what it is handed is no larger for arithmetic recognition to read",
        source: "d : Nat -> Nat
         d(n) -> (
           m = n + n
           p = m + m
           q = p + p
           if q > 1000000 then q else d(q)
         )

         w : (Nat, Nat) -> Nat
         w(a, _) -> d(a + 1)

         main!(host) -> (
           args = host.args!()
           k = args.size()
           host.exit!(U8.wrap(w(k, k) / 65536))
         )",
        expected: 64,
    },
    Program {
        name: "a recursive call at another type that stops growing needs finitely many definitions",
        source: "size : (a, Nat) -> Nat
         size(_, 0) -> 0
         size(_, n) -> 1 + size(n, n - 1)

         Tree(a) : [Leaf(a), Node(List(Tree(a)))]

         leaves : Tree(a) -> Nat
         leaves(Leaf(_)) -> 1
         leaves(Node(children)) -> children.fold(0, |sum, child| sum + leaves(child))

         main!(host) -> (
           tree = Node([Leaf(\"a\"), Node([Leaf(\"b\"), Leaf(\"c\")])])
           host.exit!(U8.wrap(size(\"s\", 3) * 10 + leaves(tree)))
         )",
        expected: 33,
    },
    Program {
        name: "an order chained with `|` works out the next only where the first ties",
        source: "forever : Nat -> Nat
         forever(n) -> forever(n + 1)

         main!(host) -> (
           args = host.args!()
           n = args.size()
           order = n.compare(n + 1) | forever(n).compare(0)
           host.exit!(if order.lt() then 7 else 0)
         )",
        expected: 7,
    },
    Program {
        name: "a list of words mapped, written without asking, is read after as it was",
        source: "main!(host) -> (
           args = host.args!()
           n = args.size()
           xs = [U32.wrap(n), U32.wrap(n + 1), U32.wrap(n + 2)]
           ys = xs.map(|x| x + 10)
           host.exit!(U8.wrap(xs.fold(0, |s, x| s + x.to_nat()) * 10 + ys.fold(0, |s, y| s + y.to_nat()) + ys.size() - 3))
         )",
        expected: 96,
    },
    Program {
        name: "a list a walk rewrites through another walk is read after as it was",
        source: "pass : List(Nat) -> List(Nat)
         pass([x, *rest]) -> (
           (total, others) = rest.map_with_state(x, |s, y| (s + y, y + 1))
           [total, *pass(others)]
         )
         pass([]) -> []

         main!(host) -> (
           args = host.args!()
           n = args.size()
           xs = [n, n + 1, n + 2]
           ys = pass(xs)
           host.exit!(U8.wrap(xs.fold(0, |s, x| s * 10 + x) - 100 + ys.fold(0, |s, y| s + y) + ys.size() - 3))
         )",
        expected: 41,
    },
    Program {
        name: "a walk going on with what it worked out is fused with the map after it",
        source: "pass : List(Nat) -> List(Nat)
         pass([x, *rest]) -> (
           (total, others) = rest.map_with_state(x, |s, y| (s + y, y + 1))
           [total, *pass(others)]
         )
         pass([]) -> []

         main!(host) -> (
           args = host.args!()
           n = args.size()
           ys = pass([n, n + 1, n + 2]).map(|y| y * 2)
           host.exit!(U8.wrap(ys.fold(0, |s, y| s + y) + ys.size() - 3))
         )",
        expected: 36,
    },
    Program {
        name: "a list mapped is read after as it was",
        source: "main!(host) -> (
           args = host.args!()
           n = args.size()
           xs = [n, n + 1, n + 2]
           ys = xs.map(|x| x + 10)
           host.exit!(U8.wrap(xs.fold(0, |s, x| s + x) * 10 + ys.fold(0, |s, y| s + y) + ys.size() - 3))
         )",
        expected: 96,
    },
    Program {
        name: "a list nothing else holds is mapped where it lies",
        source: "main!(host) -> (
           args = host.args!()
           n = args.size()
           ys = [n, n + 1, n + 2].map(|x| x * 2)
           host.exit!(U8.wrap(ys.fold(0, |s, y| s * 10 + y) + ys.size() - 3))
         )",
        expected: 246,
    },
    Program {
        name: "a list mapped with a running state keeps the state and the order",
        source: "main!(host) -> (
           args = host.args!()
           n = args.size()
           (total, ys) = [n, n + 1, n + 2].map_with_state(0, |s, x| (s + x, s))
           host.exit!(U8.wrap(total * 10 + ys.fold(0, |s, y| s * 10 + y)))
         )",
        expected: 73,
    },
    Program {
        name: "a definition that never stops for some inputs is a program all the same",
        source: "import faun {Succ, Zero}

         step : Nat -> Nat
         step(Succ(n)) -> hop(n)
         step(Zero) -> 7

         hop : Nat -> Nat
         hop(m) -> step(Succ(Succ(m)))

         main!(host) -> host.exit!(U8.wrap(step(0)))",
        expected: 7,
    },
    Program {
        name: "a large numeral is a test, however large",
        source: "code : Nat -> Nat
         code(13) -> 1
         code(95) -> 2
         code(2000) -> 3
         code(_) -> 0

         main!(host) -> host.exit!(U8.wrap(code(95) * 27 + code(2000) * 9 + code(13) * 3 + code(7)))",
        expected: 84,
    },
    Program {
        name: "a large signed numeral is a sign and a test",
        source: "sign : Int -> Nat
         sign(-40) -> 5
         sign(40) -> 6
         sign(_) -> 7

         main!(host) -> host.exit!(U8.wrap(sign(-40) * 25 + sign(40) * 5 + sign(-39)))",
        expected: 162,
    },
    Program {
        name: "a type nothing pins is Nat",
        source: "main!(host) -> host.exit!(U8.wrap([].size() + [[], []].size()))",
        expected: 2,
    },
    Program {
        name: "a function, a constructor and a lambda are passed into calls",
        source: "twice : Nat -> Nat
         twice(n) -> n * 2

         main!(host) -> (
           doubled = [1, 2].map(twice).fold(0, |s, x| s + x)
           wrapped = [3].map(Ok).map(|r| r.ok_or(0)).fold(0, |s, x| s + x)
           host.exit!(U8.wrap(doubled + wrapped))
         )",
        expected: 9,
    },
    Program {
        name: "an alias is its type",
        source: "MyError = [NotFound, SomethingElse]
         Point = {x: Nat, y: Nat}
         Numbers = List(Nat)

         cat : Nat -> Result(Nat, MyError)
         cat(0) -> Error(NotFound)
         cat(1) -> Error(SomethingElse)
         cat(n) -> Ok(n)

         sum : Point -> Nat
         sum({x, y}) -> x + y

         total : Numbers -> Nat
         total(xs) -> xs.fold(0, |s, x| s + x)

         main!(host) -> host.exit!(U8.wrap(cat(5).ok_or(0) + sum({x: 1, y: 2}) + total([4])))",
        expected: 12,
    },
    Program {
        name: "an alias with parameters is its type at each use's arguments",
        source: "Edge(e) = {target: Nat, weight: e}
         Pair(a, b) = (a, b)
         Weighted(e) = List(Edge(e))

         heaviest : Weighted(Nat) -> Nat
         heaviest(edges) -> edges.map(|edge| edge.weight).max().ok_or(0)

         targets : Weighted(e) -> List(Nat)
         targets(edges) -> edges.map(|edge| edge.target)

         swap : Pair(a, b) -> Pair(b, a)
         swap((x, y)) -> (y, x)

         main!(host) -> (
           edges = [{target: 4, weight: 30}, {target: 2, weight: 7}]
           (named, _) = swap((1, \"a\"))
           labelled = [{target: 3, weight: \"x\"}]
           host.exit!(U8.wrap(heaviest(edges) + targets(labelled).sum() + named.size()))
         )",
        expected: 34,
    },
    Program {
        name: "the ordering operators are views of one compare",
        source: "bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           args = host.args!()
           n = args.size() + 2
           a = bit(n < 5) + bit(n <= 3) * 2 + bit(n > 3) * 4 + bit(n >= 3) * 8
           b = bit(-2 < 1) * 16 + bit(-3 < -2) * 32 + bit(False < True) * 64 + bit(2 > 7) * 128
           host.exit!(U8.wrap(a + b))
         )",
        expected: 123,
    },
    Program {
        name: "a type is ordered by defining compare",
        source: "Size : [Small, Large].(
           compare : (Size, Size) -> Order
           compare(Small, Large) -> Lt
           compare(Large, Small) -> Gt
           compare(_, _) -> Eq
         )

         main!(host) -> host.exit!(U8.wrap((Small < Large).to_nat() + (Large <= Small).to_nat() * 2))",
        expected: 1,
    },
    Program {
        name: "? answers an Error early and joins its producers' rows",
        source: "cat : Nat -> Result(Nat, [NotFound, SomethingElse])
         cat(0) -> Error(NotFound)
         cat(1) -> Error(SomethingElse)
         cat(n) -> Ok(n)

         dog : Nat -> Result(Nat, [Blah, NotFound])
         dog(0) -> Error(NotFound)
         dog(1) -> Error(Blah)
         dog(n) -> Ok(n)

         foo : Nat -> Result(Nat, [Blah, NotFound, SomethingElse])
         foo(n) -> (
           x = cat(n)?
           y = dog(n + 1)?
           Ok(x + y)
         )

         inline(n) -> Ok(cat(n)? + dog(n)? * 2)

         code : Result(Nat, [Blah, NotFound, SomethingElse]) -> Nat
         code(Ok(n)) -> n
         code(Error(NotFound)) -> 100
         code(Error(SomethingElse)) -> 101
         code(Error(Blah)) -> 102

         main!(host) -> host.exit!(U8.wrap(code(foo(5)) + code(foo(1)) + code(foo(0)) + code(inline(3)) - 190))",
        expected: 31,
    },
    Program {
        name: "? in a lambda answers from the lambda",
        source: "half : Nat -> Result(Nat, [Odd])
         half(n) if n % 2 == 0 then Ok(n / 2)
         half(_) -> Error(Odd)

         main!(host) -> (
           halves = [2, 4].map(|n| Ok(half(n)? + 1))
           host.exit!(U8.wrap(halves.map(|r| r.ok_or(0)).fold(0, |s, x| s + x)))
         )",
        expected: 5,
    },
    Program {
        name: "tuples, record rows, updates and destructuring",
        source: "import faun {Succ}

         swap : ((Nat, Bool)) -> (Bool, Nat)
         swap((n, b)) -> (b, n)

         first((k, _)) -> k

         get_name : {name: Nat, *} -> Nat
         get_name(r) -> r.name

         age_of(r) -> r.age

         older(r) -> {age: r.age + 1, *r}

         sub(x, y) -> subtract((x, y))
         subtract((0, _)) -> 0
         subtract((Succ(m), 0)) -> Succ(m)
         subtract((Succ(m), Succ(n))) -> subtract((m, n))

         main!(host) -> (
           (flag, n) = swap((3, True))
           user = {name: 7, age: 30, city: 2}
           bumped = older(user)
           {age, *} = bumped
           pairs = [(1, 2), (3, 4)].map(|(a, b)| a * b).fold(0, |s, x| s + x)
           host.exit!(U8.wrap(n + flag.to_nat() + get_name(user) + age + age_of(user) + first((5, 6)) + sub(9, 4) + pairs))
         )",
        expected: 96,
    },
    Program {
        name: "`==` in a clause's head compares with a name bound before it there",
        source: "doubled : List(Nat) -> Bool
         doubled([a, ==a]) -> True
         doubled(_) -> False

         same : (Nat, Nat) -> Nat
         same(n, ==n) if n > 0 then 4
         same(_, _) -> 0

         paired : List((Str, Nat)) -> Nat
         paired([(key, v), (==key, w), *_]) -> v + w
         paired(_) -> 0

         main!(host) -> (
           args = host.args!()
           n = args.size()
           two = doubled([n, n]).select(1, 0) + doubled([n, n + 1]).select(10, 0)
           host.exit!(U8.wrap((two + same(n, n) + same(n, 2) + paired([(\"a\", n), (\"a\", 2)])) % 64))
         )",
        expected: 1 + 4 + 3,
    },
    Program {
        name: "a guard's gap that closes ends a loop",
        source: "import faun {Succ}

         upto : (Nat, Nat) -> Nat
         upto(i, n) if i < n then upto(Succ(i), n)
         upto(i, _) -> i

         countdown : (Nat, Nat) -> Nat
         countdown(n, total) if n > 0 then countdown(n - 1, total + 1)
         countdown(_, total) -> total

         bisect : (Nat, Nat, Nat) -> Nat
         bisect(n, lo, hi) -> probe(n, lo, (lo + hi) / 2, hi)

         probe : (Nat, Nat, Nat, Nat) -> Nat
         probe(_, lo, mid, hi) if mid <= lo | hi <= mid then lo
         probe(n, lo, mid, hi) if mid * mid <= n then bisect(n, mid, hi)
         probe(n, lo, mid, _) -> bisect(n, lo, mid)

         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap((upto(n, 5) + countdown(n + 2, 0) + bisect(n + 15, 0, n + 16)) % 64))
         )",
        expected: 5 + 3 + 4,
    },
    Program {
        name: "a sift down closes the gap to its bound, once built",
        source: "at : (List(Nat), Nat) -> Nat
         at(xs, i) -> xs.get(i).ok_or(0)

         larger : (List(Nat), Nat, Nat, Nat) -> Nat
         larger(xs, a, b, n) if b < n & at(xs, a) < at(xs, b) then b
         larger(_, a, _, _) -> a

         sift : (List(Nat), Nat, Nat) -> List(Nat)
         sift(xs, i, n) -> settle(xs, i, larger(xs, larger(xs, i, 2 * i + 1, n), 2 * i + 2, n), n)

         settle : (List(Nat), Nat, Nat, Nat) -> List(Nat)
         settle(xs, i, top, n) if i < top & top < n then sift(xs.swap(i, top), top, n)
         settle(xs, _, _, _) -> xs

         main!(host) -> (
           args = host.args!()
           heap = sift([args.size(), 9, 4, 7, 8], 0, 5)
           host.exit!(U8.wrap((at(heap, 0) * 10 + at(heap, 1)) % 128))
         )",
        expected: 98,
    },
    Program {
        name: "a walk goes round on a list a call answers no longer than a part",
        source: "pull : (Nat, List(Nat)) -> (Nat, List(Nat))
         pull(held, []) -> (held, [])
         pull(held, [x, *rest]) -> (
           (last, others) = pull(held + x, rest)
           (last, [x + held, *others])
         )

         walk : List(Nat) -> List(Nat)
         walk([x, *rest]) -> (
           (pulled, others) = pull(x, rest)
           [pulled, *walk(others)]
         )
         walk(xs) -> xs

         shifted : List(Nat) -> Nat
         shifted([x, *rest]) -> x + shifted(rest.map(|y| y + x))
         shifted([]) -> 0

         carried : List(Nat) -> Nat
         carried([x, *rest]) -> (
           (_, moved) = rest.map_with_state(x, |s, y| (s + y, s))
           x + carried(moved)
         )
         carried([]) -> 0

         kept : List(Nat) -> Nat
         kept([x, *rest]) -> x + kept(rest.keep_if(|y| y > x).reverse())
         kept([]) -> 0

         main!(host) -> (
           args = host.args!()
           xs = [args.size(), 2, 3]
           walked = walk(xs).fold(0, |sum, x| sum + x)
           host.exit!(U8.wrap(walked + shifted(xs) + carried(xs) + kept(xs)))
         )",
        expected: 24 + 11 + 3 + 4,
    },
    Program {
        name: "a walk goes round on a list cut shorter than one it knows the length of",
        source: "merge : (List(Nat), List(Nat)) -> List(Nat)
         merge([], right) -> right
         merge(left, []) -> left
         merge([x, *xs], [y, *ys]) if x <= y then [x, *merge(xs, [y, *ys])]
         merge(left, [y, *ys]) -> [y, *merge(left, ys)]

         sort : List(Nat) -> List(Nat)
         sort([]) -> []
         sort([x]) -> [x]
         sort(values) -> (
           (front, back) = values.split_at(values.size() / 2)
           merge(sort(front), sort(back))
         )

         tails : List(Nat) -> Nat
         tails([]) -> 0
         tails(values) -> 1 + tails(values.drop(1))

         fronts : List(Nat) -> Nat
         fronts([]) -> 0
         fronts(values) -> 1 + fronts(values.keep(values.size() - 1))

         halvings : Nat -> Nat
         halvings(0) -> 0
         halvings(n) -> 1 + halvings(n / 2)

         main!(host) -> (
           args = host.args!()
           xs = [5, args.size(), 4, 2, 3]
           sorted = sort(xs)
           host.exit!(U8.wrap(sorted.get(0).ok_or(9) * 10 + tails(xs) + fronts(xs) + halvings(sorted.size())))
         )",
        expected: 10 + 5 + 5 + 3,
    },
    Program {
        name: "a number a guard keeps at least ten, or one grown past a bound, ends a walk",
        source: "digits : (Nat, Nat) -> Nat
         digits(n, count) if n < 10 then count + 1
         digits(n, count) -> digits(n / 10, count + 1)

         below : (Nat, Nat, Nat) -> Nat
         below(0, _, j) -> j
         below(tenths, unit, j) if tenths * 10 < unit then below(tenths * 10, unit, j + 1)
         below(_, _, j) -> j

         hundreds : (Nat, Nat, Nat) -> Nat
         hundreds(0, _, j) -> j
         hundreds(tenths, unit, j) if tenths * 10 < unit then hundreds(tenths * 100, unit, j + 1)
         hundreds(_, _, j) -> j

         narrow : (Nat, Nat, Nat) -> Nat
         narrow(n, low, high) if high > low + 1 then halved(n, low, (low + high) / 2, high)
         narrow(_, _, high) -> high

         halved : (Nat, Nat, Nat, Nat) -> Nat
         halved(_, low, middle, high) if middle <= low | high <= middle then high
         halved(n, _, middle, high) if n >= middle * middle then narrow(n, middle, high)
         halved(n, low, middle, _) -> narrow(n, low, middle)

         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(digits(12345 * n, 0) + below(n, 1000, 1) + hundreds(n, 1000, 1) + narrow(50 * n, 0, 64)))
         )",
        expected: 5 + 3 + 2 + 8,
    },
    Program {
        name: "a parser goes round on the rest it answers inside an `Ok`",
        source: "Read : [Found(Nat, List(Nat)), NotFound]

         until : (List(Nat), Nat, Nat) -> Read
         until([], _, _) -> NotFound
         until([x, *rest], stop, seen) if x == stop then Found(seen, rest)
         until([_, *rest], stop, seen) -> until(rest, stop, seen + 1)

         value : List(Nat) -> Result((Nat, List(Nat)), [Bad])
         value([]) -> Error(Bad)
         value([0, *rest]) -> list(rest, 0)
         value([x, *rest]) -> Ok((x, rest))

         list : (List(Nat), Nat) -> Result((Nat, List(Nat)), [Bad])
         list([], _) -> Error(Bad)
         list([1, *rest], total) -> Ok((total, rest))
         list(bytes, total) -> (
           (x, after) = value(bytes)?
           list(after, total + x)
         )

         skipped : List(Nat) -> Nat
         skipped([]) -> 0
         skipped([5, *rest]) -> read(until(rest, 6, 0))
         skipped([_, *rest]) -> skipped(rest) + 1

         read : Read -> Nat
         read(Found(seen, rest)) -> seen + skipped(rest)
         read(NotFound) -> 0

         main!(host) -> (
           args = host.args!()
           n = args.size()
           (total, _) = value([0, 2, n, 3, 1]).ok_or((0, []))
           host.exit!(U8.wrap((total + skipped([n, 5, 7, 7, 6, n])) % 64))
         )",
        expected: 2 + (1 + 2 + 1),
    },
    Program {
        name: "a closed row joins a wider one where answers meet",
        source: "import faun {Succ}

         merge(Absent) -> Found(1)
         merge(Found(n)) -> Found(n + 1)

         scan(0) -> Absent
         scan(Succ(n)) -> merge(scan(n))

         scanned(0) -> Bad(7)
         scanned(n) -> scan(n)

         value : [Absent, Found(Nat), Bad(Nat)] -> Nat
         value(Absent) -> 0
         value(Found(n)) -> n
         value(Bad(n)) -> n

         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(value(scanned(args.size() + 2)) % 64))
         )",
        expected: 3,
    },
    Program {
        name: "a bare word on a receiver not yet known reads a field",
        source: "Args : Nat.(
           rest : Args -> Nat
           rest(Args(n)) -> n
         )

         count(config) -> config.rest.size() + config.size

         main!(host) -> host.exit!(U8.wrap((count({rest: [1, 2], size: 4}) + Args(3).rest()) % 64))",
        expected: 9,
    },
    Program {
        name: "a signature may name a function type by its alias",
        source: "Step = (Nat -> Nat)

         twice : (Step, Nat) -> Nat
         twice(step, n) -> step(step(n))

         bump : Step
         bump(n) -> n + 3

         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(twice(bump, args.size()) % 64))
         )",
        expected: 7,
    },
    Program {
        name: "a binding takes apart the one constructor whose others hold the empty row",
        source: "pair : Nat -> Result((Nat, Nat), [])
         pair(n) -> Ok((n, n + 1))

         main!(host) -> (
           args = host.args!()
           Ok((low, high)) = pair(args.size())
           (Ok(i), _) = (Int.from_nat(4), 0)
           Ok(_) = pair(0)
           whole = pair(2) is (Ok((a, b)) then a + b)
           host.exit!(U8.wrap(low + high + i.abs() + whole))
         )",
        expected: 12,
    },
    Program {
        name: "a binding takes apart a type's one constructor",
        source: "Memo : List(Nat)
         Pair : [Pair(Nat, Nat)]
         Box : {size: Nat, name: Str}

         step : Nat -> (Nat, Memo)
         step(n) -> (n + 1, Memo([n, n]))

         main!(host) -> (
           args = host.args!()
           (value, Memo(entries)) = step(args.size())
           Pair(left, right) = Pair(value, 10)
           Box({size, *}) = Box({size: right, name: \"b\"})
           Box(whole) = Box({size: left, name: \"bb\"})
           host.exit!(U8.wrap((value + entries.size() + size + whole.size + whole.name.size()) % 64))
         )",
        expected: 2 + 2 + 10 + 2 + 2,
    },
    Program {
        name: "a numeral takes the word its position asks for",
        source: "byte : U8 -> U8
         byte(b) -> b + 250

         wide : U16 -> U16
         wide(w) -> w * 300

         main!(host) -> host.exit!(U8.wrap(byte(10).to_nat() + wide(300).to_nat() % 256 + (0 - U64.wrap(1)).to_nat() % 7))",
        expected: 149,
    },
    Program {
        name: "a value's numeral used where nothing types it takes its default",
        source: "t = 200
         n = -3
         half = 0.5

         said = (t + t).inspect().size()

         main!(host) -> host.exit!(U8.wrap(said + (n + n).inspect().size() * 10 + (half + half).inspect().size() * 40))",
        expected: 3 + 20 + 120,
    },
    Program {
        name: "arithmetic between numerals in an unsigned function has the type of each call",
        source: "delay(x) -> x + 60 * 60
         nested(x) -> (1 + 2 * 3) * 4 + x
         row(x) -> [x, 5 - 3]
         halved(x) -> x + 6 / 2
         main!(host) -> (
           n = host.args!().size()
           word = row(U8.wrap(n + 254)).fold(U8.wrap(0), |sum, x| sum + x)
           below = delay(-3600 - n.to_int()) == -1 & nested(-n.to_int()) == 27
           host.exit!(if below & halved(n) == 4 then word + 41 else 1)
         )",
        expected: 42,
    },
    Program {
        name: "a method of a numeral in an unsigned function",
        source: "after(x) -> x + 7.to_nat()
         main!(host) -> host.exit!(
           if after(host.args!().size() + 34) == 42 then 42 else 1
         )",
        expected: 42,
    },
    Program {
        name: "a numeral negated through a name or a sum defaults to an Int",
        source: "below(k) -> (
           x = 5
           (-x)
         )
         sum(k) -> -(2 + 3)

         main!(host) -> host.exit!(U8.wrap(below(0) + sum(0) + 20))",
        expected: 10,
    },
    Program {
        name: "a top-level value takes the one type its uses across the program give it",
        source: "t = 70
         u = t + t
         digits = ['1', '2']

         byte : U8 -> U8
         byte(b) -> b

         first : List(U8) -> U8
         first(bytes) -> bytes.get(0).ok_or(0)

         main!(host) -> host.exit!(byte(u) + byte(t) + first(digits))",
        expected: (140 + 70 + 49) % 256,
    },
    Program {
        name: "a field's numeral a generic definition answers takes its default where nothing types it",
        source: "make(n) -> {n: n, k: 1, low: -2, half: 0.5}
         keep(f) -> {call: f, k: 1}

         main!(host) -> (
           x = make(3)
           y = keep(4)
           host.exit!(U8.wrap(x.n + y.call + x.low.inspect().size() * 10 + x.half.inspect().size() * 40))
         )",
        expected: 3 + 4 + 20 + 120,
    },
    Program {
        name: "a numeral a generic receiver's method takes is what the method takes where the receiver is known",
        source: "Quiet : [Quiet(Host)].(
           println! : (Quiet, Str) => {}
           println!(Quiet(_), _) -> {}
           exit! : (Quiet, Nat) => []
           exit!(Quiet(host), code) -> host.exit!(U8.wrap(code + 40))
         )

         fail!(host, text) -> (
           host.println!(text)
           host.exit!(1)
         )

         main!(host) -> (
           args = host.args!()
           if args.size() == 1 then fail!(host, \"x\") else fail!(Quiet(host), \"q\")
         )",
        expected: 1,
    },
    Program {
        name: "a numeral reaches the type a bound takes through two calls",
        source: "Quiet : [Quiet(Host)].(
           println! : (Quiet, Str) => {}
           println!(Quiet(_), _) -> {}
           exit! : (Quiet, Nat) => []
           exit!(Quiet(host), code) -> host.exit!(U8.wrap(code + 40))
         )

         bail!(host, code) -> host.exit!(code + 1)

         fail!(host, text) -> (
           host.println!(text)
           bail!(host, 4)
         )

         main!(host) -> (
           args = host.args!()
           if args.size() == 1 then fail!(host, \"x\") else fail!(Quiet(host), \"q\")
         )",
        expected: 5,
    },
    Program {
        name: "a numeral a generic receiver's method takes is met where a `?` widened what it answers",
        source: "second(r) -> (
           n = Nat.from_str(r.words.get(1)?)?
           Ok(n)
         )

         main!(host) -> host.exit!(U8.wrap(second({words: [\"a\", \"7\"]}).ok_or(0) + second({words: [\"a\"]}).ok_or(10)))",
        expected: 17,
    },
    Program {
        name: "a block's binding is its own, unseen by the arguments after it",
        source: "assigned(n) -> (
           (x = 5
           x).add((x = n
           x))
         )
         called(n) -> (
           Nat.add((x = 5
           x), (x = n
           x))
         )

         main!(host) -> host.exit!(U8.wrap(assigned(1) + called(1) * 10))",
        expected: 66,
    },
    Program {
        name: "values say themselves as text",
        source: "main!(host) -> host.exit!(U8.wrap(1234.inspect().size() + (-56).inspect().size() * 10 + True.inspect().concat(\"x\").size() * 100))",
        expected: 22,
    },
    Program {
        name: "an interpolation is its value's text",
        source: "main!(host) -> (
           args = host.args!()
           n = args.size() + 41
           host.exit!(U8.wrap(\"n is ${n}, big ${n > 3}, neg ${-7}!\".size() + \"${n}${n}\".size() * 10))
         )",
        expected: 66,
    },
    Program {
        name: "strings are ordered by their bytes",
        source: "bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> host.exit!(U8.wrap(bit(\"apple\" < \"banana\") + bit(\"ab\" < \"a\") * 2 + bit(\"x\" == \"x\") * 4))",
        expected: 5,
    },
    Program {
        name: "bounds, written and inferred, are met by each type's own members",
        source: "double(x) -> x.mul(2)

         total : List(a) -> a where
           a.zero : a &
           a.add : (a, a) -> a
         total(values) -> values.fold(a.zero, |sum, value| sum.add(value))

         main!(host) -> (
           a = double(3) + double(U8.wrap(200)).to_nat()
           b = [1, 2, 3].sum() + (-10 + [-1, -2].sum()).abs() + total([4, 5])
           c = [[1, 2], [3]].contains([3]).to_nat() + ([1, 2] == [1, 2]).to_nat() * 2
           host.exit!(U8.wrap(a + b + c))
         )",
        expected: 181,
    },
    Program {
        name: "a literal on a word or a string is an equality test",
        source: "verb : Str -> Nat
         verb(\"get\") -> 1
         verb(\"put\") -> 2
         verb(_) -> 0

         bytes : U8 -> Nat
         bytes(0) -> 10
         bytes(255) -> 20
         bytes(b) if b.to_nat() > 100 then 30
         bytes(_) -> 40

         nested : Result(U8, Str) -> Nat
         nested(Ok(7)) -> 1
         nested(Error(\"x\")) -> 2
         nested(_) -> 3

         main!(host) -> host.exit!(U8.wrap(verb(\"put\") + verb(\"post\") * 10 + bytes(255) + bytes(150) + bytes(3) + nested(Ok(7)) + nested(Error(\"x\")) * 10))",
        expected: 113,
    },
    Program {
        name: "a record or a tuple is equal by its parts, and a tuple ordered by them",
        source: "weigh : (Bool, Nat) -> Nat
         weigh(True, n) -> n
         weigh(False, _) -> 0

         main!(host) -> (
           same = weigh((1, \"a\") == (1, \"a\"), 1) + weigh({x: 1, y: [2, 3]} == {y: [2, 3], x: 1}, 2)
           differ = weigh((1, 2) != (1, 3), 4) + weigh({x: 1, y: [2]} == {x: 1, y: [3]}, 64)
           ordered = weigh((1, (2, \"b\")) < (1, (2, \"c\")), 8) + weigh((2, 1) > (1, 9), 32) + weigh((1, 1) < (1, 1), 128)
           host.exit!(U8.wrap(same + differ + ordered + weigh([(1, 2), (3, 4)].contains((3, 4)), 16)))
         )",
        expected: 63,
    },
    Program {
        name: "a declared type asks for equals, compare, inspect and hash_into by its signature alone",
        source: "Point : {x: Nat, y: Nat}.(
           equals : (Point, Point) -> Bool
           inspect : Point -> Str
         )

         Slot(k) : [Filled(k, Nat), Removed].(
           compare : (Slot(k), Slot(k)) -> Order where k.compare : (k, k) -> Order
           inspect : Slot(k) -> Str where k.inspect : k -> Str
           hash_into : (Slot(k), h) -> h where
             Hasher(h) &
             k.hash_into : (k, h) -> h
         )

         filled : (Str, Nat) -> Slot(Str)
         filled(key, n) -> Filled(key, n)

         removed : Slot(Str)
         removed = Removed

         bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           p = Point({x: 1, y: 2})
           points = bit(p == Point({y: 2, x: 1})) + bit(p != Point({x: 1, y: 3})) * 2 + bit(p.inspect() == \"Point({x: 1, y: 2})\") * 4
           slots = bit(filled(\"a\", 1) == filled(\"a\", 1)) * 8 + bit(filled(\"a\", 1) != removed) * 16
           ordered = bit(filled(\"a\", 2) < filled(\"b\", 1)) * 32 + bit(removed > filled(\"z\", 9)) * 64
           both = [filled(\"a\", 1), removed]
           printed = bit(\"${both}\" == \"[Filled(\\\"a\\\", 1), Removed]\") * 128
           keyed = Map.empty.insert(filled(\"a\", 1), 1).insert(removed, 2).insert(filled(\"a\", 1), 4)
           host.exit!(U8.wrap(points + slots + ordered + printed - keyed.size() - keyed.get(removed).ok_or(0) + keyed.get(filled(\"a\", 1)).ok_or(0)))
         )",
        expected: 255 - 2 - 2 + 4,
    },
    Program {
        name: "an interpolation inserts a Str as it is and any other value as its inspect",
        source: "Email : Str.(
           inspect : Email -> Str
         )

         wrap(x) -> \"<${x}>\"

         bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           quoted = bit(\"a\".inspect() == \"\\\"a\\\"\") + bit(3.inspect() == \"3\") * 2
           derived = bit(Email(\"a\").inspect() == \"Email(\\\"a\\\")\") * 4 + bit([\"a\", \"b\"].inspect() == \"[\\\"a\\\", \\\"b\\\"]\") * 8
           generic = bit(wrap(\"a\") == \"<a>\") * 16 + bit(wrap(3) == \"<3>\") * 32 + bit(wrap([\"a\"]) == \"<[\\\"a\\\"]>\") * 64
           host.exit!(U8.wrap(quoted + derived + generic))
         )",
        expected: 127,
    },
    Program {
        name: "a type of one constructor named like it is the wrapper `T : X` is short for",
        source: "Point : [Point({x: Nat, y: Nat})].(
           inspect : Point -> Str
         )

         Email : Str.(
           inspect : Email -> Str
         )

         bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           p = Point({x: 3, y: 4})
           e = Email(\"a\")
           Point(fields) = p
           moved = Point({x: 5, *fields})
           printed = bit(\"${p} ${e}\" == \"Point({x: 3, y: 4}) Email(\\\"a\\\")\") * 100
           host.exit!(U8.wrap(printed + p.x * 10 + moved.y))
         )",
        expected: 100 + 30 + 4,
    },
    Program {
        name: "constraint aliases compose, each keeping its own variables",
        source: "import sealed {Sized}

         Additive(a) = where
           a.zero : a &
           a.add : (a, a) -> a

         Summable(a) = where
           Additive(a) &
           a.inspect : a -> Str

         total : List(a) -> a where Summable(a) & Additive(a)
         total(values) -> values.fold(a.zero, |sum, value| sum + value)

         Tally(r) = where
           r.fold : (r, Nat, (Nat, e) -> Nat) -> Nat

         tally : (r, e) -> Nat where Tally(r)
         tally(values, _) -> values.fold(0, |count, _| count + 1)

         Crate : [Crate(Nat)].(
           size : Crate -> Nat
           size(Crate(n)) -> n
         )

         measure : a -> Nat where Sized(a)
         measure(x) -> x.size()

         main!(host) -> host.exit!(U8.wrap(total([1, 2, 3]) + total([-4, -5]).abs() + tally([7, 8], \"e\") + measure(Crate(20))))",
        expected: 37,
    },
    Program {
        name: "a bound's implementation determines a variable another bound is on",
        source: "Person : [Person(Str)].(
           name : Person -> Str
           name(Person(name)) -> name
         )

         row : r -> Nat where
           r.fold : (r, Nat, (Nat, x) -> Nat) -> Nat &
           x.name : x -> Str
         row(items) -> items.fold(0, |total, item| total + item.name().size())

         main!(host) -> host.exit!(U8.wrap(row([Person(\"ab\"), Person(\"cde\")])))",
        expected: 5,
    },
    Program {
        name: "a line ending with an infix operator goes on with the next, and one beginning `(-` negates",
        source: "negated : Int -> Int
         negated(m) -> (
           k = m
           (-k)
         )

         main!(host) -> (
           n = 2 +
             3 *
             4
           big = n > 10 &
             n < 20 &
             negated(-7) == 7
           host.exit!(U8.wrap(big.select(n, 0)))
         )",
        expected: 14,
    },
    Program {
        name: "an or-pattern matches either alternative, binding the same names",
        source: "Shape : [Circle(Nat), Square(Nat), Dot]

         size : Shape -> Nat
         size(Circle(n) | Square(n)) -> n
         size(Dot) -> 0

         bucket : Nat -> Nat
         bucket(0) -> 0
         bucket(1 | 2) -> 1
         bucket(_) -> 2

         opens : List(Nat) -> Nat
         opens([1 | 2, *_] | [_, 3, *_]) -> 1
         opens(_) -> 0

         main!(host) -> (
           sizes = size(Circle(3)) + size(Square(4)) + size(Dot)
           buckets = bucket(0) + bucket(2) * 10 + bucket(7) * 100
           opened = opens([2, 9]) + opens([7, 3]) * 2 + opens([7, 4]) * 4
           host.exit!(U8.wrap(sizes + buckets + opened))
         )",
        expected: 7 + 210 + 3,
    },
    Program {
        name: "tags compare and print structurally, and results compare by their sides",
        source: "kind : Nat -> [Small, Big(Nat)]
         kind(n) if n < 10 then Small
         kind(n) -> Big(n)

         parse : Str -> Result(Nat, [Malformed])
         parse(text) -> Nat.from_str(text)

         opens : List(Nat) -> Nat
         opens([a, b, *]) -> a + b
         opens(_) -> 0

         bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           tags = bit(kind(3) == Small) + bit(kind(30) == Big(30)) * 2 + bit(kind(30) != Big(31)) * 4
           printed = bit(\"${kind(30)} ${kind(1)}\" == \"Big(30) Small\") * 8
           results = bit(parse(\"48\") == Ok(48)) * 16 + bit(parse(\"x\") == Error(Malformed)) * 32
           host.exit!(U8.wrap(tags + printed + results + opens([1, 2, 9]) * 64))
         )",
        expected: 63 + 3 * 64,
    },
    Program {
        name: "a definition is made for each callback, so a callback's own calls stop as they would alone",
        source: "vowels : List(U8) -> Nat
         vowels(bytes) -> bytes.count(|byte| ['a', 'e'].contains(byte))

         twice : (Nat, Nat -> Nat) -> Nat
         twice(n, f) -> f(f(n))

         shifted : (Nat, Nat -> Nat) -> Nat
         shifted(n, f) -> twice(n, |x| f(x) + 1)

         double : Nat -> Nat
         double(n) -> n * 2

         main!(host) -> (
           counted = vowels(['a', 'b', 'e'])
           wrapped = shifted(1, double)
           nested = [[1, 2], [3]].map(|inner| inner.map(|x| x * 10).sum()).sum()
           host.exit!(U8.wrap(counted + wrapped * 10 + nested))
         )",
        expected: 2 + 70 + 60,
    },
    Program {
        name: "a list's end is matched from the back, what comes before it bound whole",
        source: "ends : List(Nat) -> Nat
         ends([]) -> 0
         ends([only]) -> only
         ends([*front, a, b]) -> front.size() * 50 + a * 10 + b

         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(ends([n, 2, 3, n + 3]) + ends([n + 6]) + ends([])))
         )",
        expected: 141,
    },
    Program {
        name: "a list's end tests what it holds, and a list too short for it goes on to the next clause",
        source: "kind : List(Nat) -> Nat
         kind([*, 0]) -> 1
         kind([*, a3, _, _]) -> a3 * 10
         kind([x, *_]) -> x + 100
         kind([]) -> 3

         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(kind([n, 0]) + kind([n + 4, n, n]) + kind([n, n]) + kind([])))
         )",
        expected: 155,
    },
    Program {
        name: "a list's front and end are matched together, the middle bound whole",
        source: "shape : List(Nat) -> Nat
         shape([first, second, *middle, y, z]) -> first + second + middle.size() * 20 + y * 10 + z
         shape(_) -> 0

         main!(host) -> (
           args = host.args!()
           n = args.size()
           host.exit!(U8.wrap(shape([n, 2, 3, 4, 5, n + 6]) + shape([n, 2, 3]) + shape([n, 2, 3, 4])))
         )",
        expected: 137,
    },
    Program {
        name: "a list's end matches a range, holds any type and stands inside a tuple",
        source: "ends_in_digit : List(U8) -> Bool
         ends_in_digit([*, '0'..'9']) -> True
         ends_in_digit(_) -> False

         last_two : List(a) -> Result((a, a), [Short])
         last_two([*, x, y]) -> Ok((x, y))
         last_two(_) -> Error(Short)

         beside : ((List(Nat), Nat)) -> Nat
         beside(([*, x], y)) -> x * y
         beside(_) -> 0

         main!(host) -> (
           args = host.args!()
           n = args.size()
           digit = if ends_in_digit(['a', 'b', '7']) then 1 else 0
           letter = if ends_in_digit(['7', 'b']) then 1 else 0
           (a, b) = last_two([n, n + 1, n + 2]).ok_or((0, 0))
           (w, v) = last_two([\"x\", \"yz\"]).ok_or((\"\", \"\"))
           host.exit!(U8.wrap(digit * 100 + letter * 50 + a * 10 + b + w.size() + v.size() + beside(([n, 4], 5)) + beside(([], 9))))
         )",
        expected: 146,
    },
    Program {
        name: "`&` and `|` on `Bool` work out their right side only where the left has not decided",
        source: "spin : Nat -> Bool
         spin(n) -> spin(n)

         main!(host) -> (
           args = host.args!()
           n = args.size()
           yes = n < 100
           no = !yes
           a = if yes | spin(0) then 1 else 0
           b = if no & spin(0) then 0 else 2
           c = if no & (if n == 0 then spin(n) else spin(n + 1)) then 0 else 4
           host.exit!(U8.wrap(a + b + c))
         )",
        expected: 7,
    },
    Program {
        name: "a generic `&` and `|` is the connective where it is specialized at `Bool`, and its method elsewhere",
        source: "spin : Nat -> Bool
         spin(n) -> spin(n)

         both(a, f) -> a & f(a)
         either(a, f) -> a | f(a)

         main!(host) -> (
           args = host.args!()
           n = args.size()
           yes = n < 100
           a = if either(yes, |_| spin(0)) then 1 else 0
           b = if both(!yes, |_| spin(0)) then 0 else 2
           c = both(U8.wrap(n + 12), |x| x + 6)
           d = either(U8.wrap(n + 15), |x| x + 16)
           host.exit!(U8.wrap(a + b) + c * 4 + d)
         )",
        // 13 & 19 is 1, and 16 | 32 is 48.
        expected: 55,
    },
    Program {
        name: "a character literal is its scalar at a wide integer, and an ASCII one is a byte",
        source: "lower : U8 -> Bool
         lower('a'..'z') -> True
         lower(_) -> False

         accented(x) -> x == 'é'

         n : Nat
         n = 'é'

         w : U32
         w = '\\u{e9}'

         a : U8
         a = 'a'

         bit : Bool -> Nat
         bit(b) -> b.to_nat()

         main!(host) -> (
           wide = bit(n == 233) + bit(w == 233) * 2 + bit(accented(U32.wrap(233))) * 4
           bytes = bit(a == 97) * 8 + bit(lower('q')) * 16 + bit(\"q\".to_utf8() == ['q']) * 32
           host.exit!(U8.wrap(wide + bytes))
         )",
        expected: 63,
    },
    Program {
        name: "a branch that never answers takes the type of the other, which answers here",
        source: "main!(host) -> (
           args = host.args!()
           n = if args.size() > 0 then 3 else host.exit!(2)
           host.exit!(U8.wrap(n))
         )",
        expected: 3,
    },
    Program {
        name: "a branch that never answers takes the type of the other, and ends the program",
        source: "main!(host) -> (
           args = host.args!()
           n = if args.size() > 1 then 3 else host.exit!(2)
           host.exit!(U8.wrap(n))
         )",
        expected: 2,
    },
    Program {
        name: "an arm whose block never answers takes the type of the arm that does",
        source: "main!(host) -> (
           args = host.args!()
           text = if args.size() > 1 then \"forty\" else \"42\"
           v = Nat.from_str(text) is (
             Ok(v) then v
             Error(_) then (
               status = 1
               host.exit!(U8.wrap(status))
             )
           )
           host.exit!(U8.wrap(v))
         )",
        expected: 42,
    },
    Program {
        name: "an arm that never answers ends the program with the status it is given",
        source: "main!(host) -> (
           args = host.args!()
           text = if args.size() > 0 then \"forty\" else \"42\"
           v = Nat.from_str(text) is (
             Ok(v) then v
             Error(_) then host.exit!(1)
           )
           host.exit!(U8.wrap(v))
         )",
        expected: 1,
    },
    Program {
        name: "a leaving line returning what never answers meets the clause's answer",
        source: "port! : (Host, Str) => Nat
         port!(host, text) -> (
           Nat.from_str(text) is Ok(n) else return host.exit!(2)
           n
         )

         main!(host) -> (
           good = port!(host, \"8\")
           bad = port!(host, \"eight\")
           host.exit!(U8.wrap(good + bad))
         )",
        expected: 2,
    },
    Program {
        name: "nested branches that never answer, and a helper that never answers",
        source: "fail! : (Host, Nat) => []
         fail!(host, status) -> (
           host.print!(\"failed\")
           host.exit!(U8.wrap(status))
         )

         pick! : (Host, Nat) => Nat
         pick!(host, n) -> if n > 3 then n * 10 if n > 1 then fail!(host, n) else host.exit!(9)

         unsigned!(host, n) -> if n == 0 then fail!(host, 5) else n + 1

         main!(host) -> (
           args = host.args!()
           n = args.size()
           a = pick!(host, n + 3)
           b = unsigned!(host, n)
           c = pick!(host, n + 1)
           host.exit!(U8.wrap(a + b + c))
         )",
        expected: 2,
    },
    Program {
        name: "a numeral that only inferred bounds mention is a natural",
        source: "f(x) -> x.map(|_| 1).sum()

         mean(numbers) -> (
           (total, count) = numbers.fold((0, 0), |(total, count), n| (total + n, count + 1))
           total / count
         )

         main!(host) -> host.exit!(U8.wrap(f([1, 2]) * 10 + mean([2, 4])))",
        expected: 23,
    },
    Program {
        name: "numerals stay undecided through a chain and a helper's helper",
        source: "ones(x) -> x.map(|_| 1).sum()
         more(x) -> ones(x) + 3
         chain(x) -> x.map(|_| 1).map(|n| n + 1).sum()

         main!(host) -> host.exit!(U8.wrap(more([1, 2]) * 10 + chain([1, 2])))",
        expected: 54,
    },
    Program {
        name: "a caller's type is the type of a numeral no parameter mentions",
        source: "ones(x) -> x.map(|_| 1).sum()
         more(x) -> ones(x) + 3

         mean(numbers) -> (
           (total, count) = numbers.fold((0, 0), |(total, count), n| (total + n, count + 1))
           total / count
         )

         byte : List(Nat) -> U8
         byte(x) -> more(x) + 255

         below : List(Nat) -> Int
         below(x) -> more(x) - 9

         bytes : List(U8)
         bytes = [200, 100]

         main!(host) -> (
           signed = below([1, 2]) == -4 & mean([-20, 10]) == -5
           host.exit!(if signed then byte([1, 2]) * 10 + mean(bytes) else 0)
         )",
        expected: 62,
    },
    Program {
        name: "an implementation's bounds decide a numeral before its default",
        source: "Cell : [Cell(Nat)].(
           digit : (Cell, Nat -> a) -> Bool where a.is_ascii_digit : a -> Bool
           digit(Cell(n), f) -> f(n).is_ascii_digit()
         )

         Bytes : [Bytes(List(U8))].(
           map : (Bytes, U8 -> U8) -> Bytes
           map(Bytes(all), f) -> Bytes(all.map(f))

           sum : Bytes -> U8
           sum(Bytes(all)) -> all.sum()
         )

         digit(cell) -> cell.digit(|_| 49)
         weigh(items) -> items.map(|_| 200).sum()

         main!(host) -> (
           right = digit(Cell(1)) & weigh([1, 2]) == 400
           host.exit!(if right then weigh(Bytes([1, 2])) else 0)
         )",
        expected: 144,
    },
    Program {
        name: "a numeral's members choose among the numeral types alone",
        source: "step(x, dx) -> x + dx
         size(x) -> x.abs()

         rotate((dx, dy), 'L') -> (-dy, dx)
         rotate((dx, dy), _) -> (dy, -dx)
         facing(turns) -> turns.fold((0, 1), |facing, turn| rotate(facing, turn))

         main!(host) -> (
           walked = size(step(0, 3))
           (x, y) = facing(['L', 'L', 'R'])
           host.exit!(U8.wrap(walked * 10 + (x + 2 * y + 5).abs()))
         )",
        expected: 34,
    },
    Program {
        name: "an unsigned method call is a bound that each caller's type meets",
        source: "A : [A(Nat)].(
           frob : A -> Nat
           frob(A(n)) -> n
         )
         B : [B(Nat)].(
           frob : (B, Nat) -> Nat
           frob(B(n), m) -> n * m
         )

         go(x) -> x.frob()
         go2(x) -> x.frob(5)

         main!(host) -> host.exit!(U8.wrap(go(A(3)) + go2(B(4))))",
        expected: 23,
    },
    Program {
        name: "a type of the program's own is never a numeral's",
        source: r#"Money : [Money(Nat)].(
           zero : Money
           zero = Money(0)

           from_nat : Nat -> Result(Money, [])
           from_nat(n) -> Ok(Money(n))

           add : (Money, Money) -> Money
           add(Money(a), Money(b)) -> Money(a + b + 1)

           inspect : Money -> Str
           inspect(Money(n)) -> "money ${n}"
         )

         shown(x) -> x.map(|_| 1).sum().inspect()

         main!(host) -> host.exit!(if shown([1, 2]) == "2" then 1 else 0)"#,
        expected: 1,
    },
    Program {
        name: "negative and decimal numerals that only inferred bounds mention have their defaults",
        source: "negative(x) -> x.map(|_| -1).sum()
         decimal(x) -> x.map(|_| 1.5).fold(0.0, |a, b| a + b)
         both(x) -> x.map(|_| -1.5).fold(0.0, |a, b| a + b)

         single : List(Nat) -> F32
         single(x) -> decimal(x)

         main!(host) -> (
           integer = negative([1, 2]) == -2
           double = decimal([1, 2]) == F64.round_of_decimal(30, 1) & both([1, 2]) == -3.0
           host.exit!(if integer & double & single([1, 2]) == 3.0 then 1 else 0)
         )",
        expected: 1,
    },
    Program {
        name: "numerals in tuples, records, tags and a declared record are decided alike",
        source: r#"tuple(x) -> x.map(|_| (1, 2)).map(|(a, b)| a + b).sum()

         record(x) -> (
           all = x.fold({sum: 0, count: 0}, |all, n| {sum: all.sum + n, count: all.count + 1})
           all.sum / all.count
         )

         tag(x) -> x.map(|n| if n == 0 then Missing else Found(7)).map(|found| found is (
           Missing then 5
           Found(n) then n
         )).sum()

         Named(a) : {item: a, name: Str}
         named(x) -> x.map(|name| Named({item: 250, name})).map(|Named(named)| named.item + 1).sum()

         bytes : List(U8)
         bytes = [200, 100]

         byte : List(Str) -> U8
         byte(x) -> named(x)

         main!(host) -> (
           naturals = tuple([1, 2]) == 6 & record([2, 4]) == 3 & tag([0, 2]) == 12
           wrapped = record(bytes) == 22 & named(["a", "b"]) == 502
           host.exit!(if naturals & wrapped then byte(["a", "b"]) else 0)
         )"#,
        expected: 246,
    },
    Program {
        name: "word numerals in patterns are tested where their column is, binding what they hold",
        source: "kind : List(U8) -> Nat
         kind(['n', 'u', 'l', 'l', *rest]) -> 10 + rest.size()
         kind(whole is ['t', *rest]) -> 20 + whole.size() * 2 + rest.size()
         kind([0, x, *_]) -> 40 + x.to_nat()
         kind([_, 'u', *rest]) -> 60 + rest.size()
         kind(_) -> 0

         pair : ((U8, U64)) -> Nat
         pair(('a', 0xffffffffffffffff)) -> 1
         pair(('a', _)) -> 2
         pair((_, 7)) -> 3
         pair(_) -> 4

         main!(host) -> (
           args = host.args!()
           n = U8.wrap(args.size())
           words = [['n', 'u', 'l', 'l', 'x'], ['n', 'u', 'l'], ['t', 'r'], [0, n + 5], [0], ['q', 'u', 'a'], ['n', 'u'], []]
           kinds = words.map(kind)
           big = U64.wrap(0xffffffffffffffff + args.size())
           pairs = pair(('a', big)) + pair(('a', U64.wrap(7))) * 2 + pair(('b', U64.wrap(7))) * 3 + pair(('b', big)) * 4
           checked = if [0, n + 1, 'z'] is [0, _, 'z', *rest] then rest.size() + 5 else 9
           host.exit!(U8.wrap(kinds.fold(0, |total, k| total * 3 + k) % 251 + pairs + checked))
         )",
        expected: 22,
    },
];

/// Programs that read a value below the lower bound that a pass could wrongly
/// give it.
const BELOW_THE_LEAST: &[Program] = &[
    Program {
        name: "each term of a sum may be below the least of the sum",
        source: r"main!(host) -> (
           args = host.args!()
           steps = List.range(args.size() + 2)
           host.exit!(U8.wrap(steps.fold(0, |sum, x| (sum * 3 + x % 5 + 4) % 1009)))
         )",
        expected: 57,
    },
    Program {
        name: "a remainder from the quotient beside it is below the dividend's least",
        source: r"main!(host) -> (
           args = host.args!()
           second = (args.size() - 1) % 1000 + 1
           cycle = second + 9
           host.exit!(U8.wrap(second / cycle * 7 + second % cycle))
         )",
        expected: 1,
    },
    Program {
        name: "one less than a number is below its least",
        source: r"import faun {Succ}

         main!(host) -> (
           args = host.args!()
           four = (args.size() - 1) % 5 + 4
           less = four is (
             Succ(three) then three
             0 then 9
           )
           host.exit!(U8.wrap(less))
         )",
        expected: 3,
    },
    Program {
        name: "a field its constructor lacks is still a number of its class",
        source: r"Fault = [Bad, Worse(Nat)]

         main!(host) -> (
           args = host.args!()
           n = args.size()
           done = List.repeat(0, 0).fold(Error(Bad), |_, _| Ok({a: n, b: False, c: U16.wrap(0)}))
           last = [Ok({a: 0, b: True, c: U16.wrap(0)}), done].last().ok_or(Error(Bad))
           host.exit!(last is (
             Ok(record) then U8.wrap(record.a)
             Error(_) then 9
           ))
         )",
        expected: 9,
    },
];

#[test]
fn values_are_read_within_their_classes() {
    for Program {
        name,
        source,
        expected,
    } in BELOW_THE_LEAST
    {
        assert_eq!(Package::new(name, source).run(), *expected, "{name}");
    }
}

#[test]
fn programs_return_expected() {
    for Program {
        name,
        source,
        expected,
    } in RUNNING
    {
        assert_eq!(Package::new(name, source).run(), *expected, "{name}");
    }
}

#[test]
fn drop_past_end_is_empty() {
    let package = Package::new(
        "dropped-past-the-end",
        r"
        main!(host) -> (
          args = host.args!()
          big = List.range(100 + args.size()).map(|n| n % 7)
          ys = big.drop(110).append(9).append(3)
          zs = [1, 2, 3].drop(4).concat([5, 6])
          host.exit!(U8.wrap(ys.size() * 10 + ys.get(1).ok_or(0) + zs.get(1).ok_or(0) * 100))
        )
        ",
    );
    assert_eq!(package.run(), (20 + 3 + 600) % 256);
}

#[test]
fn wrapping_uses_projection() {
    let package = Package::new(
        "wrapping-an-integer-projection",
        r"
        Count : [Count(Nat)].(
          to_int : Count -> Int
          to_int(Count(n)) -> Int.of_nat(n)
        )

        main!(host) -> (
          args = host.args!()
          host.exit!(U8.wrap(Count(299 + args.size())))
        )
        ",
    );
    assert_eq!(package.run(), 44);
}
