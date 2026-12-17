use super::execution::PRODUCTS;
use super::{EXIT_ZERO, Program, TARGET, execute, execute_counts, programs, read, status};
use faun_machine::targets::Target as _;

/// Every program here and what it leaves with. What a program answers is a
/// fact about the program, so it is said once rather than once per
/// machine, and every target has to answer the same.
fn running() -> Vec<(&'static str, Program, i32)> {
    let mut programs = built();
    for (name, select_exit, expected) in [
        ("an arm that comes back", false, 2),
        ("an arm that leaves", true, 1),
    ] {
        let routines = TARGET.routines();
        let barb = faun_machine::optimize(programs::match_with_exit(select_exit), &routines);
        let machine = faun_machine::lower_to_machine_ir(&barb, &routines).expect("a program");
        programs.push((name, machine, expected));
    }
    for (name, text, expected) in WRITTEN {
        let program = read(text).unwrap_or_else(|error| panic!("{name}: {error}\n{text}"));
        programs.push((name, program, *expected));
    }
    programs
}

/// The programs built in machine IR, and what each leaves with.
fn built() -> Vec<(&'static str, Program, i32)> {
    vec![
        ("two and two", programs::two_and_two(), 4),
        (
            "a long arm first",
            programs::a_branch_over_a_long_arm(40, true),
            40,
        ),
        (
            "a long arm last",
            programs::a_branch_over_a_long_arm(40, false),
            40,
        ),
        ("a global", programs::counts_in_a_global(), 3),
        ("eight bits", programs::wraps_at_eight_bits(), 4),
        (
            "values across a call",
            programs::values_survive_a_call(),
            45,
        ),
        ("a flag it read", programs::branches_on_a_flag_it_read(), 7),
        (
            "a total into an arm",
            programs::carries_a_total_into_an_arm(3),
            3,
        ),
    ]
}

/// Programs written in Faun and what each leaves with.
const WRITTEN: &[(&str, &str, i32)] = &[
    ("exit zero", EXIT_ZERO, 0),
    (
        "a status it was told",
        "import std.host {Host}
         main! : Host => []
         main!(host) -> host.exit!(3)",
        3,
    ),
    (
        "a name that leaves",
        "import std.host {Host}
         die! : (Host, Nat) => []
         die!(host, n) -> host.exit!(U8.wrap(n))
         main! : Host => []
         main!(host) -> die!(host, 2)",
        2,
    ),
    (
        "a tag from a count",
        "import std.host {Host}
         main! : Host => []
         main!(host) -> host.exit!(U8.wrap(True.to_nat()))",
        1,
    ),
    (
        "how many arguments",
        "import std.host {Host}
         import std {Succ}
         below : (Nat, Nat) -> Bool
         below(_, 0) -> False
         below(0, Succ(_)) -> True
         below(Succ(a), Succ(b)) -> below(a, b)
         finish! : (Host, Bool, Nat) => []
         finish!(host, True, n) -> host.exit!(U8.wrap(n + n))
         finish!(host, False, _) -> host.exit!(0)
         main! : Host => []
         main!(host) -> (
           wrote = host.stdout.write!([])
           count = wrote.ok_or(0) + 1
           finish!(host, below(count, 2), count)
         )",
        2,
    ),
    (
        "a runtime guard exits early",
        "import std.host {Host}
         import std {Succ}
         below : (Nat, Nat) -> Bool
         below(_, 0) -> False
         below(0, Succ(_)) -> True
         below(Succ(a), Succ(b)) -> below(a, b)
         finish! : (Host, Bool, Nat) => []
         finish!(host, True, n) -> host.exit!(U8.wrap(n))
         finish!(host, False, _) -> host.exit!(7)
         main! : Host => []
         main!(host) -> (
           wrote = host.stdout.write!([])
           count = wrote.ok_or(0) + 1
           finish!(host, below(count, 1), count)
         )",
        7,
    ),
    ("a tag", ORDER_LT, 0),
    ("a tag", ORDER_GT, 2),
    ("two columns", COLUMNS_MONUS, 2),
    ("two columns", COLUMNS_UNDERFLOW, 0),
    ("two columns", COLUMNS_LESS, 0),
    ("two columns", COLUMNS_SAME, 1),
    ("two columns", COLUMNS_MORE, 2),
    ("runtime addition", ARITHMETIC_ADD, 11),
    ("runtime monus", ARITHMETIC_MONUS, 7),
    ("runtime underflow", ARITHMETIC_UNDERFLOW, 0),
    ("runtime multiplication", ARITHMETIC_MUL, 18),
    ("runtime division", ARITHMETIC_DIV, 4),
    ("runtime remainder", ARITHMETIC_MOD, 1),
    ("runtime division by zero", ARITHMETIC_DIV_ZERO, 0),
    ("runtime remainder by zero", ARITHMETIC_MOD_ZERO, 9),
    ("runtime less than", ARITHMETIC_LESS, 1),
    ("runtime equality", ARITHMETIC_EQUAL, 1),
    ("runtime inequality", ARITHMETIC_UNEQUAL, 0),
];

/// A tag read back as the constructor it is.
macro_rules! ordering {
    ($which:literal) => {
        concat!(
            "import std.host {Host}
             import std {Succ}
             Place : [First, Second, Third]
             rank : Place -> Nat
             rank(First) -> 0
             rank(Second) -> 1
             rank(Third) -> 2
             pick : Nat -> Place
             pick(0) -> First
             pick(Succ(_)) -> Third
             main! : Host => []
             main!(host) -> host.exit!(U8.wrap(rank(pick(",
            $which,
            "))))"
        )
    };
}
const ORDER_LT: &str = ordering!("0");
const ORDER_GT: &str = ordering!("1");

/// Two columns matched at once. Subtraction stops at zero rather than
/// wrapping, which is what the second column buys.
macro_rules! columns {
    ($expected:literal) => {
        concat!(
            "import std.host {Host}
             import std {Succ}
             sub : (Nat, Nat) -> Nat
             sub(0, _) -> 0
             sub(Succ(m), 0) -> Succ(m)
             sub(Succ(m), Succ(n)) -> sub(m, n)
             cmp : (Nat, Nat) -> Order
             cmp(0, 0) -> Eq
             cmp(0, Succ(_)) -> Lt
             cmp(Succ(_), 0) -> Gt
             cmp(Succ(m), Succ(n)) -> cmp(m, n)
             rank : Order -> Nat
             rank(Lt) -> 0
             rank(Eq) -> 1
             rank(Gt) -> 2
             main! : Host => []
             main!(host) -> host.exit!(U8.wrap(",
            $expected,
            "))"
        )
    };
}
const COLUMNS_MONUS: &str = columns!("sub(3, 1)");
const COLUMNS_UNDERFLOW: &str = columns!("sub(1, 3)");
const COLUMNS_LESS: &str = columns!("rank(cmp(1, 3))");
const COLUMNS_SAME: &str = columns!("rank(cmp(3, 3))");
const COLUMNS_MORE: &str = columns!("rank(cmp(3, 1))");

/// Runtime arithmetic: the count cannot fold, and the guard is what makes
/// what follows fit even on the smallest target. The count is one more than
/// what standard output took of an empty write: one when the program runs,
/// and nothing a compiler knows, with nothing allocated to learn it.
macro_rules! arithmetic {
    ($expected:literal) => {
        concat!(
            "import std.host {Host}
             import std {Succ}
             below : (Nat, Nat) -> Bool
             below(_, 0) -> False
             below(0, Succ(_)) -> True
             below(Succ(a), Succ(b)) -> below(a, b)
             finish! : (Host, Bool, Nat) => []
             finish!(host, False, _) -> host.exit!(0)
             finish!(host, True, n) -> (
               a = n + 8
               b = n + 1
               z = n - n
               host.exit!(U8.wrap(",
            $expected,
            "))
             )
             main! : Host => []
             main!(host) -> (
               wrote = host.stdout.write!([])
               count = wrote.ok_or(0) + 1
               finish!(host, below(count, 2), count)
             )"
        )
    };
}
const ARITHMETIC_ADD: &str = arithmetic!("a + b");
const ARITHMETIC_MONUS: &str = arithmetic!("a - b");
const ARITHMETIC_UNDERFLOW: &str = arithmetic!("b - a");
const ARITHMETIC_MUL: &str = arithmetic!("a * b");
const ARITHMETIC_DIV: &str = arithmetic!("a / b");
const ARITHMETIC_MOD: &str = arithmetic!("a % b");
const ARITHMETIC_DIV_ZERO: &str = arithmetic!("a / z");
const ARITHMETIC_MOD_ZERO: &str = arithmetic!("a % z");
const ARITHMETIC_LESS: &str = arithmetic!("below(b, a).to_nat()");
const ARITHMETIC_EQUAL: &str = arithmetic!("a.equals(a).to_nat()");
const ARITHMETIC_UNEQUAL: &str = arithmetic!("a.equals(b).to_nat()");

/// The standard list's functions over `[0, 1, 2, 3, 4]`, whose last element
/// is evaluated while the program runs so that nothing here is folded
/// before a target sees it.
macro_rules! listed {
    ($expected:literal) => {
        concat!(
            "import std.host {Host}
             import std {Succ}
             small : Nat -> Nat
             small(0) -> 0
             small(Succ(_)) -> 1
             main! : Host => []
             main!(host) -> (
               args = host.args!()
               n = 4 + small(args.len())
               xs = [0, 1, 2, 3, n - 1]
               host.exit!(U8.wrap(",
            $expected,
            "))
             )"
        )
    };
}
const LIST_GET: &str = listed!("xs.get(3).ok_or(9) + xs.get(n).ok_or(9) * 10");
const LIST_SET: &str = listed!("xs.set(1, 7).get(1).ok_or(0)");
const LIST_FIND: &str =
    listed!("xs.find(|x| x % 2 == 1).ok_or(9) + xs.find(|x| x == 7).ok_or(9) * 10");
const LIST_FILTER: &str = listed!("xs.filter(|x| x % 2 == 1).len()");
const LIST_DROP_TAKE: &str = listed!("xs.drop(1).take(2).get(1).ok_or(9)");
const LIST_TAKE_PAST: &str = listed!("xs.take(9).len()");
const LIST_LAST: &str = listed!("xs.last().ok_or(9)");
// A list put before itself, which its buffer is shared with.
const LIST_CONCAT: &str =
    listed!("xs.concat(xs).get(6).ok_or(9) * 10 + xs.concat(xs).get(9).ok_or(9)");
const LIST_REVERSE: &str =
    listed!("xs.reverse().get(0).ok_or(9) * 10 + xs.reverse().get(4).ok_or(9)");
// Elements that are lists themselves, each holding a claim to its buffer.
// What a list of lists holds is not bounded, so the result is made to fit.
const LIST_OF_LISTS: &str = listed!(
    "([xs, xs.drop(3)].reverse().get(0).ok_or([]).get(0).ok_or(9) % 10) + ([[xs], [xs.drop(4)]].flatten().get(1).ok_or([]).get(0).ok_or(9) % 10) * 10"
);

/// Programs written in Faun, each prepared for the target and run passed
/// each count of arguments, and the status it leaves with for each. A
/// lookup that can miss answers a `Result`, which a target holds as a cell,
/// so each is prepared before it runs.
const PREPARED: &[(&str, &str, &[u16], &[i32])] = &[
    // The standard list.
    ("a list read at an index", LIST_GET, &[1], &[93]),
    ("a list with an element replaced", LIST_SET, &[1], &[7]),
    ("a list searched", LIST_FIND, &[1], &[91]),
    ("a list filtered and counted", LIST_FILTER, &[1], &[2]),
    ("a list dropped from and taken from", LIST_DROP_TAKE, &[1], &[2]),
    ("a list taken past its end", LIST_TAKE_PAST, &[1], &[5]),
    ("the last of a list", LIST_LAST, &[1], &[4]),
    ("a list put before itself", LIST_CONCAT, &[1], &[14]),
    ("a list reversed", LIST_REVERSE, &[1], &[40]),
    // Lists of lists reversed and flattened: elements holding a claim to a
    // buffer of their own, and a count of them no bound is known for.
    ("lists of lists", LIST_OF_LISTS, &[1], &[43]),
    // One argument: the flag is set, so the triple is rotated to
    // T(P(False True) True). Two: it is kept as T(P(True False) True).
    ("products", PRODUCTS, &[1, 2], &[4, 0]),
    // A list of small tags holds each tag and its fields packed by their bits:
    // a literal byte, or a match's length below 259 and distance up to 32768,
    // share four bytes. Built by pushing and appending, then matched, compared,
    // replaced and reversed, it reads back what was written.
    // 7 + 258 + 68 + 200 + 3 + 1 = 537, 537 % 32 = 25; replacing the 200
    // by 258 + 68 makes 663, 663 % 32 = 23; and they compare as they should.
    (
        "a list of small tags reads back its packed fields",
        "import std.host {Host}

         Symbol = [Literal(U8), Match(Nat, Nat)]

         weigh : (Nat, Symbol) -> Nat
         weigh(total, Literal(byte)) -> total + byte.to_nat()
         weigh(total, Match(length, distance)) -> total + length + distance % 100

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() % 4
           symbols = [Literal(U8.wrap(n + 6))].concat([Match(n + 257, n + 32767), Literal(200)]).append(Match(3, 1))
           changed = symbols.set(2, Match(258, 32768)).reverse()
           same = symbols.reverse().reverse() == symbols & symbols != changed
           host.exit!(U8.wrap(symbols.fold(0, weigh) % 32 + changed.fold(0, weigh) % 32 + same.select(64, 0)))
         )",
        &[1],
        &[25 + 23 + 64],
    ),
    // A shift down read as a byte is evaluated as wide as the bits it moves
    // down: 1300 moved down nine places is 2, not what its low byte moved
    // down nine places would be.
    (
        "a shift down read narrow keeps what it moves down",
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           x = U16.wrap(args.len() * 1000 + 300)
           host.exit!(U8.wrap((x.shift_right(9) & 0x7f).to_nat()))
         )",
        &[1],
        &[2],
    ),
    // A match on a mantissa a float routine took apart compares it with
    // zero, which the tier above holds in no bits, and the mantissa in
    // fifty-three: the comparison reads both at the wider width. Read at the
    // narrower one's, `2^52 + 2^51` was zero, whose low thirty-two bits it
    // shares, and the sum took the arm a zero takes: the x86 backends
    // compiled mandelbrot's software floats wrong this way.
    (
        "a wide number is not nought where its low bits are",
        "import std.host {Host}

         Unpacked : [Inf, Finite(Nat, Nat)]

         classify : (Nat, Nat) -> Unpacked
         classify(0, fraction) -> Finite(fraction, 1)
         classify(field, fraction) -> Finite(fraction + 0x10000000000000, field)

         add : Unpacked -> Nat
         add(Finite(mantissa, _)) -> aligned(mantissa)
         add(_) -> 3

         aligned : Nat -> Nat
         aligned(m) if 0 > m then 1
         aligned(m) if m > 0 then m + 2
         aligned(_) -> 0

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           bits = 0x4008000000000000 + args.len() - 1
           field = bits / 0x10000000000000 % 2048
           host.exit!(U8.wrap(add(classify(field, bits % 0x10000000000000)) % 251))
         )",
        &[1],
        &[8],
    ),
    // An `if` evaluates only the branch it chooses, so the recursion its
    // other branch would start never begins, and a branch may be a block of
    // its own; the count of arguments says which branch runs.
    (
        "an if works out only the branch it chooses",
        "import std.host {Host}

         count : Nat -> Nat
         count(n) -> if n == 0 then 0 else 1 + count(n - 1)

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           answer = if n > 1 then 99 else (
             more = n + 4
             count(more)
           )
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[5, 99],
    ),
    // A test binds where it holds: along its `&` chain and into `then`, a
    // tuple tested whole, and a list by its end; the count of arguments picks
    // the way it goes.
    (
        "a test binds where it holds",
        "import std.host {Host}

         parsed : Nat -> Result(Nat, [Few])
         parsed(n) -> if n > 1 then Ok(n * 10) else Err(Few)

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           r = parsed(n)
           a = if r is Ok(v) & v < 25 then v else 1
           b = if (r, n) is (Ok(_), 2) then 2 else 3
           c = if [n, n + 1] is [*_, last] then last else 0
           host.exit!(U8.wrap(a + b + c))
         )",
        &[1, 2, 3],
        &[1 + 3 + 2, 20 + 2 + 3, 1 + 3 + 4],
    ),
    // An `expect` line continues where its condition holds, with what it bound,
    // and leaves where it fails, from a clause and from a branch answering it.
    (
        "an expect goes on or leaves",
        "import std.host {Host}

         first_or : (List(Nat), Nat) -> Nat
         first_or(xs, fallback) -> (
           xs is [x, *_] else return fallback
           x * 10
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           listed = if n > 1 then [n] else []
           answer = first_or(listed, 7)
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[7, 20],
    ),
    // A pattern names a whole value and destructures it, compares with a name
    // by `==name`, and a guard's test, and names both sides of an `|` bind,
    // are seen by what follows.
    (
        "patterns name wholes compare and bind from guards",
        "import std.host {Host}

         merge : (List(Nat), List(Nat)) -> List(Nat)
         merge([], right) -> right
         merge(left, []) -> left
         merge([x, *xs], right is [y, *_]) if x <= y then [x, *merge(xs, right)]
         merge(left is [_, *_], [y, *ys]) -> [y, *merge(left, ys)]

         lookup : (List(Nat), Nat) -> Nat
         lookup(xs, i) if xs.get(i) is Ok(found) then found
         lookup(_, _) -> 0

         either : (Result(Nat, [Gone]), Result(Nat, [Gone])) -> Nat
         either(a, b) -> if a is Ok(v) | b is Ok(v) then v else 1

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           merged = merge([n, 5], [2, 4])
           second = lookup(merged, 1)
           found = if merged is [_, ==n, *_] then 100 else 0
           tried = if n > 1 then Ok(n) else Err(Gone)
           answer = second + found + either(Err(Gone), tried) * 10
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[12, 122],
    ),
    // An arm leaves where `then` would stand: `return` answers the clause,
    // from arms that are a binding's value and from arms on a line of their
    // own, which go on with `{}`, and a walk continues by calling itself.
    (
        "an arm may leave",
        "import std.host {Host}

         picked : List(Nat) -> Nat
         picked([]) -> 9
         picked([x, *xs]) -> (
           step = x is (
             0 return 9
             1 return picked(xs)
             n then (
               if n > 2 return n
               n
             )
           )
           x is (
             2 return step * 10
             _ then {}
           )
           picked(xs)
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           answer = picked([1, n + 1, 0, 7]) + picked([0, 5])
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[29, 12],
    ),
    // An `is` with arms answers by the first arm whose pattern matches and
    // whose guard holds, as a value the body continues from and as a clause's
    // answer.
    (
        "arms answer by the first that matches",
        "import std.host {Host}

         Shape : [Circle(Nat), Square(Nat), Dot]

         area : Shape -> Nat
         area(shape) -> shape is (
           Circle(r) then 3 * r * r
           Square(s) then s * s
           Dot then 0
         )

         sized : List(Nat) -> Nat
         sized(xs) -> xs.first() is (
           Ok(n) if n > 1 then 100
           Ok(1 | 0) then 10
           Ok(_) then 5
           Err(_) then 1
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           shape = if n > 1 then Square(n) else Dot
           counted = sized([n]) + sized([])
           answer = area(shape) + counted
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[11, 105],
    ),
    // A branch whose value continues into more of the body may leave by `?`
    // or a line's `else`, the rest of the body continuing from each branch that
    // does not.
    (
        "a branch whose value goes on may leave",
        "import std.host {Host}

         parsed : (Bool, Str) -> Result(Nat, [Malformed])
         parsed(strict, text) -> (
           n = if strict then Nat.from_str(text)? else 3
           Ok(n + 1)
         )

         scaled : (Nat, Nat) -> Nat
         scaled(n, k) -> (
           step = (
             k > 0 else return 7
             n / k
           )
           step * 10
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           text = if n > 1 then \"x\" else \"5\"
           tried = parsed(True, text).ok_or(9) + parsed(False, text).ok_or(9)
           answer = tried + scaled(4, n - 1)
           host.exit!(U8.wrap(answer))
         )",
        &[1, 2],
        &[17, 53],
    ),
    // A branch, an arm or a `return` that never answers takes the type the
    // others answer: where it is taken the program ends with its status, and
    // where it is not the program continues with the other's value.
    (
        "a way that never answers meets one that does",
        "import std.host {Host}

         fail! : (Host, Nat) => []
         fail!(host, status) -> host.exit!(U8.wrap(status))

         port! : (Host, Str) => Nat
         port!(host, text) -> (
           Nat.from_str(text) is Ok(n) else return host.exit!(6)
           n
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           count = args.len()
           n = if count > 1 then 3 else host.exit!(2)
           p = port!(host, if count == 3 then \"x\" else \"1\")
           m = count is (
             2 | 3 then 4
             _ then fail!(host, 5)
           )
           host.exit!(U8.wrap(n + p + m))
         )",
        &[1, 2, 3, 4],
        &[2, 8, 6, 5],
    ),
    // A name bound again shadows the one before it on the lines below, to the
    // end of its block: a branch's binding is the branch's alone.
    (
        "a name bound again shadows to the end of its block",
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len()
           count = n
           count = count * 10
           label = if n > 1 then (
             count = count + 5
             count
           ) else 2
           host.exit!(U8.wrap(count + label))
         )",
        &[1, 2],
        &[12, 45],
    ),
    // A list is written where it lies where nothing else holds it, and copied
    // first where something does, which then reads what it held: numbers and
    // strings, each replaced in a list threaded through a fold and in one held
    // twice, and a position past the end rejected.
    (
        "a list set where nothing else holds it is written in place",
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() % 4
           host.exit!(U8.wrap(held(threaded(n)) + held(shared(n)) * 2 + held(strings(n)) * 4 + held(past(n)) * 8))
         )

         held : Bool -> Nat
         held(True) -> 1
         held(False) -> 0

         threaded : Nat -> Bool
         threaded(n) -> List.range(n + 5).fold(List.repeat(0, n + 5), |xs, i| xs.set(i, i * i)) == [0, 1, 4, 9, 16, 25]

         shared : Nat -> Bool
         shared(n) -> (
           xs = [n, 2, 3]
           ys = xs.set(0, 7)
           xs == [1, 2, 3] & ys == [7, 2, 3]
         )

         strings : Nat -> Bool
         strings(n) -> (
           names = [\"a${n}\", \"b\", \"c\"]
           renamed = names.set(1, \"d${n}\")
           again = renamed.set(2, \"e\")
           names == [\"a1\", \"b\", \"c\"] & again == [\"a1\", \"d1\", \"e\"]
         )

         past : Nat -> Bool
         past(n) -> [n].set(n, 5) == [n]",
        &[1],
        &[15],
    ),
];

#[test]
fn returns_prepared_program_exit_statuses() {
    for (name, text, counts, expected) in PREPARED {
        let program = read(text).unwrap_or_else(|error| panic!("{name}: {error}\n{text}"));
        let prepared = TARGET
            .prepare(&program)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let statuses: Vec<_> = execute_counts(&prepared, counts)
            .into_iter()
            .map(|(status, _)| status)
            .collect();
        assert_eq!(statuses, *expected, "{name}");
    }
}

#[test]
fn returns_corpus_exit_statuses() {
    for (name, program, expected) in running() {
        assert_eq!(status(&program), expected, "{name}");
    }
}

#[test]
fn writes_expected_corpus_output() {
    for (name, program, expected) in programs::printing() {
        assert_eq!(execute(&program).1, expected, "{name}");
    }
}
