//! Tests of structural tags and nominal constructors, which behave as in Ori.
//!
//! A structural tag needs no declaration and belongs to no module. Rows of tags
//! combine where values meet. The row in a signature is closed inside the
//! function's body and open to its callers.
//!
//! A constructor that a module declares, or imports with `.*`, keeps that
//! meaning throughout the module. If two types share the constructor's name, it
//! must be written with the type's name.
//!
//! Each case is a Faun package that is lowered for x86-64 and run on the
//! reference interpreter. The cases that must be rejected are in `refused/`.

use crate::support::Package;
use faun_x86_64::X86_64_LINUX;

struct Program {
    name: &'static str,
    source: &'static str,
    expected: u32,
}

const RUNNING: &[Program] = &[
    Program {
        name: "failures from two producers join in one row",
        source: "cat : Nat -> Result(Nat, [NotFound, SomethingElse])
         cat(0) -> Error(NotFound)
         cat(1) -> Error(SomethingElse)
         cat(n) -> Ok(n)

         dog : Nat -> Result(Nat, [Blah, NotFound])
         dog(0) -> Error(NotFound)
         dog(1) -> Error(Blah)
         dog(n) -> Ok(n)

         pick : (Bool, Nat) -> Result(Nat, [Blah, NotFound, SomethingElse])
         pick(True, n) -> cat(n)
         pick(False, n) -> dog(n)

         code : Result(Nat, [Blah, NotFound, SomethingElse]) -> Nat
         code(Ok(n)) -> n
         code(Error(NotFound)) -> 100
         code(Error(SomethingElse)) -> 101
         code(Error(Blah)) -> 102

         main!(host) -> host.exit!(U8.wrap(code(pick(False, 1)) + code(pick(True, 0)) - 200))",
        expected: 2,
    },
    Program {
        name: "a branch and an arm that give a result have fewer tags than its signature",
        source: "load : Nat -> Result(Nat, [Missing])
         load(n) -> if n == 0 then Error(Missing) else Ok(n)

         branch : (Result(Nat, [Missing]), Nat) -> Result(Nat, [Missing, Low])
         branch(loaded, n) -> if n < 2 then Error(Low) else loaded

         arm : (Result(Nat, [Missing]), Nat) -> Result(Nat, [Missing, Low, High])
         arm(loaded, n) -> n is (
           0 then loaded
           1 then Error(Low)
           _ then (
             more = n + 1
             if more > 5 then Error(High) if more > 3 then branch(loaded, n) else loaded
           )
         )

         early : (Result(Nat, [Missing]), Nat) -> Result(Nat, [Missing, Low])
         early(loaded, n) -> (
           if n > 2 return (if n > 4 then loaded else Error(Low))
           loaded
         )

         code : Result(Nat, [Missing, Low, High]) -> Nat
         code(Ok(n)) -> n
         code(Error(Missing)) -> 10
         code(Error(Low)) -> 20
         code(Error(High)) -> 40

         main!(host) -> (
           args = host.args!().size()
           ok = load(args)
           no = load(args - 1)
           arms = code(arm(no, 0)) + code(arm(ok, 1)) + code(arm(ok, 2)) + code(arm(no, 3)) + code(arm(ok, 9))
           host.exit!(U8.wrap(arms + code(branch(ok, 5)) + code(early(no, 3)) + code(early(no, 9)) + code(early(ok, 1))))
         )",
        expected: 113,
    },
    Program {
        name: "an unsigned match with a catch-all takes tags it does not name",
        source: "f(A) -> 1
         f(B(n)) -> n
         f(_) -> 7

         main!(host) -> host.exit!(U8.wrap(f(C) + f(B(3)) + f(A)))",
        expected: 11,
    },
    Program {
        name: "unsigned arms with no catch-all close their row as clauses do, and a test does not",
        source: "describe(r) -> r is (
           Ok(n) then n
           Error(Empty) then 10
           Error(Zero) then 20
         )

         tested(r) -> if r is Error(Empty) then 1 else 2

         main!(host) -> host.exit!(U8.wrap(describe(Ok(3)) + describe(Error(Empty)) + describe(Error(Zero)) + tested(Error(Other))))",
        expected: 35,
    },
    Program {
        name: "the words of numbers' constructors are ordinary tags",
        source: "eval(0, _) -> Error(Zero)
         eval(v, env) -> env.get(v).set_error(Unbound)

         code(Ok(n)) -> n
         code(Error(Zero)) -> 10
         code(Error(Unbound)) -> 20

         main!(host) -> (
           unbound = if eval(7, [1]) == Error(Unbound) then 100 else 0
           host.exit!(U8.wrap(unbound + code(eval(0, [1])) + code(eval(7, [1])) + code(eval(1, [1, 5]))))
         )",
        expected: 135,
    },
    Program {
        name: "a closed row answered where a caller widens it is widened",
        source: "same : [A, B] -> [A, B]
         same(x) -> x

         code : [A, B, C] -> Nat
         code(A) -> 1
         code(B) -> 2
         code(C) -> 3

         pick : Bool -> [A, B, C]
         pick(True) -> same(B)
         pick(False) -> C

         kept : List([A, B]) -> List([A, B])
         kept(xs) -> xs

         main!(host) -> (
           listed = kept([A, B]).map(|x| code(x)).fold(0, |s, x| s + x)
           host.exit!(U8.wrap(code(pick(True)) * 10 + code(pick(False)) + listed * 50))
         )",
        expected: 173,
    },
    Program {
        name: "a row with no tags is widened, alone and inside a list, a tuple and a map",
        source: "result : Result(Nat, []) -> Result(Nat, [A])
         result(x) -> x

         branch : (Result(Nat, []), Nat) -> Result(Nat, [A, B(Nat)])
         branch(x, n) -> if n > 5 then Error(B(n)) else x

         tried : Result(Nat, []) -> Result(Nat, [A])
         tried(x) -> Ok(x? + 1)

         failed : Result([], Nat) -> Result([A], Nat)
         failed(x) -> x

         list : List([]) -> List([A])
         list(xs) -> xs

         pairs : List(([], Nat)) -> List(([A], Nat))
         pairs(xs) -> xs

         map : Map(Nat, []) -> Map(Nat, [A])
         map(m) -> m

         none : List(a)
         none = []

         main!(host) -> (
           n = host.args!().size()
           sizes = list(none).size() + pairs(none).size() + map(Map.empty).size()
           results = result(Ok(n)).ok_or(90) + tried(Ok(n + 1)).ok_or(90) + branch(Ok(n + 3), n).ok_or(90)
           others = if branch(Ok(n), n + 6) == Error(B(n + 6)) & failed(Error(n)) == Error(n) then 100 else 0
           host.exit!(U8.wrap(sizes + results + others))
         )",
        expected: 108,
    },
    Program {
        name: "a closed row read out of a call, a constructor or a field is widened too, and through `?`",
        source: "Box : {held: [Gone, Here]}
         Wrapped : [Wrapped([Gone, Here])]

         opened : Box -> [Gone, Here]
         opened(Box({held})) -> held

         unwrapped : Wrapped -> [Gone, Here]
         unwrapped(Wrapped(held)) -> held

         read : Box -> [Gone, Here]
         read(Box(inner)) -> inner.held

         first : List(Result(e, [Gone])) -> Result(e, [Gone])
         first(results) -> results.get(0).ok_or(Error(Gone))

         Table : {rows: List(Result(Nat, [Gone])), size: Nat}

         doubled : Table -> Result(Nat, [Gone])
         doubled(Table({rows, *})) -> (
           n = rows.get(0).ok_or(Error(Gone))?
           Ok(n * 2)
         )

         code : [Gone, Here, Other] -> Nat
         code(Gone) -> 1
         code(Here) -> 2
         code(Other) -> 3

         status : Result(Nat, [Gone]) -> Nat
         status(Ok(n)) -> n
         status(Error(Gone)) -> 5

         main!(host) -> (
           here = Box({held: Here})
           kinds = code(opened(here)) + code(unwrapped(Wrapped(Gone))) * 10 + code(read(here)) * 60
           found = status(first([Ok(40)])) + status(first([Ok(40)].keep(0)))
           tabled = status(doubled(Table({rows: [Ok(3)], size: 1})))
           host.exit!(U8.wrap(kinds + found + tabled))
         )",
        expected: 183,
    },
    Program {
        name: "a row inside a tag is widened with it",
        source: "wrap : Result(Nat, [Empty]) -> Result(Nat, [Outer([Empty])])
         wrap(Ok(n)) -> Ok(n)
         wrap(Error(e)) -> Error(Outer(e))

         unwrap(Error(Outer(Empty))) -> 5
         unwrap(Ok(n)) -> n

         main!(host) -> host.exit!(U8.wrap(unwrap(wrap([7].keep(0).first())) + unwrap(wrap([7].first()))))",
        expected: 12,
    },
    Program {
        name: "a lambda matches the tag a library answers",
        source: "main!(host) -> host.exit!(U8.wrap([1, 2].get(5).map_error(|OutOfBounds| 9).error_or(0)))",
        expected: 9,
    },
    Program {
        name: "a word its module declares is that constructor wherever it is written",
        source: "Light : [Low, High].(
           inspect : Light -> Str
           brightness : Light -> Nat
           brightness(Low) -> 1
           brightness(High) -> 10
         )

         glow(_) -> Low
         bright(Low) -> 1
         bright(High) -> 2
         is_low(Low) -> True
         is_low(_) -> False

         main!(host) -> (
           kept = Low
           shown = glow(0).inspect().size()
           host.exit!(U8.wrap(kept.brightness() + shown + bright(High) * 10 + is_low(High).to_nat() * 100))
         )",
        expected: 24,
    },
    Program {
        name: "the prelude's words are its constructors where nothing else decides",
        source: "flag(n) -> n > 2
         found(n) -> if n > 2 then Ok(n) else Error(Missing)

         main!(host) -> (
           yes = True
           sum = Ok(20).map(|n| n + 2).ok_or(0)
           host.exit!(U8.wrap(sum + (yes & flag(3)).to_nat() + found(1).ok_or(5)))
         )",
        expected: 28,
    },
    Program {
        name: "an alias claims no words, so a row of its tags meets another row",
        source: "Light = [Low, High]

         level : [Low, Other] -> Nat
         level(Low) -> 1
         level(Other) -> 2

         dim : Light -> Nat
         dim(Low) -> 3
         dim(High) -> 4

         main!(host) -> (
           y = Low
           host.exit!(U8.wrap(level(y) + dim(Low) * 10))
         )",
        expected: 31,
    },
    Program {
        name: "two types may each declare a word, written with its type's name",
        source: "Match : [Failed(Nat), Matched]
         Parse : [Failed(Nat), Parsed]

         blame : Match -> Parse
         blame(Match.Failed(m)) -> Parse.Failed(m + 1)
         blame(Matched) -> Parsed

         code : Parse -> Nat
         code(Parse.Failed(n)) -> n
         code(Parsed) -> 0

         main!(host) -> host.exit!(U8.wrap(code(blame(Match.Failed(4)))))",
        expected: 5,
    },
    Program {
        name: "a row of errors joins through `?` beside the prelude's words",
        source: "AppError = [Missing, Bad(Str)]

         check(n) -> if n > 3 then Ok(n) else Error(Missing)

         run : Nat -> Result(Nat, [Missing, Bad(Str), Other])
         run(n) -> (
           m = check(n)?
           if m > 9 then Error(Other) else Ok(m)
         )

         code : Result(Nat, [Missing, Bad(Str), Other]) -> Nat
         code(Ok(n)) -> n
         code(Error(Missing)) -> 20
         code(Error(Bad(_))) -> 30
         code(Error(Other)) -> 40

         main!(host) -> host.exit!(U8.wrap(code(run(5)) + code(run(1)) + code(run(12))))",
        expected: 65,
    },
    Program {
        name: "a qualified constructor names its type outright",
        source: "Match : [Failed(Nat), Matched]
         Parse : [Failed(Nat), Parsed]

         pick(n) -> Parse.Failed(n)

         code(Parse.Failed(n)) -> n
         code(Parse.Parsed) -> 0

         main!(host) -> host.exit!(U8.wrap(code(pick(9))))",
        expected: 9,
    },
    Program {
        name: "a word a module keeps private is free for others to write as a tag",
        source: "import sealed {Failure}

         code : [NotFound, Other] -> Nat
         code(NotFound) -> 3
         code(Other) -> 4

         main!(host) -> host.exit!(U8.wrap(code(NotFound)))",
        expected: 3,
    },
    Program {
        name: "a tag where a function is wanted builds the tag from its fields",
        source: "cat : Nat -> Result(Nat, [NotFound])
         cat(0) -> Error(NotFound)
         cat(n) -> Ok(n)

         code : Result(Nat, [CatFailure([NotFound])]) -> Nat
         code(Ok(n)) -> n
         code(Error(CatFailure(NotFound))) -> 7

         main!(host) -> host.exit!(U8.wrap(code(cat(0).map_error(CatFailure)) + code(cat(3).map_error(CatFailure)) + [1, 2].map(Boxed).size()))",
        expected: 12,
    },
    Program {
        name: "a result bound before `?` answers its error at the wider row",
        source: "narrow : Nat -> Result(Nat, [A])
         narrow(0) -> Error(A)
         narrow(n) -> Ok(n)

         wide : Nat -> Result(Nat, [B, A])
         wide(n) -> (
           taken = narrow(n)
           kept = taken?
           Ok(kept)
         )

         code : Result(Nat, [B, A]) -> Nat
         code(Ok(n)) -> n % 10
         code(Error(A)) -> 50
         code(Error(B)) -> 60

         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(code(wide(args.size() - 1)) + code(wide(7))))
         )",
        expected: 57,
    },
    Program {
        name: "a signature's `_` is the row its clauses fail with",
        source: "half : Nat -> Result(Nat, [Odd])
         half(n) if n % 2 == 0 then Ok(n / 2)
         half(_) -> Error(Odd)

         small : Nat -> Result(Nat, [Big])
         small(n) if n < 10 then Ok(n)
         small(_) -> Error(Big)

         both : Nat -> Result(Nat, _)
         both(n) -> small(half(n)?)

         code : Result(Nat, [Odd, Big]) -> Nat
         code(Ok(n)) -> n
         code(Error(Odd)) -> 10
         code(Error(Big)) -> 20

         main!(host) -> host.exit!(U8.wrap(code(both(8)) + code(both(3)) + code(both(40))))",
        expected: 34,
    },
    Program {
        name: "a parameter's row with `*` takes tags a caller adds, which its catch-all handles",
        source: "describe : [NotFound, Denied(Nat), *] -> Nat
         describe(NotFound) -> 1
         describe(Denied(n)) -> n
         describe(_) -> 50

         lookup : Nat -> Result(Nat, [NotFound, TimedOut])
         lookup(0) -> Error(NotFound)
         lookup(1) -> Error(TimedOut)
         lookup(n) -> Ok(n)

         failure(n) -> lookup(n) is (
           Error(e) then describe(e)
           Ok(_) then 0
         )

         main!(host) -> host.exit!(U8.wrap(describe(Denied(3)) + describe(Gone) + failure(0) * 100 + failure(1)))",
        expected: 203,
    },
    Program {
        name: "an alias with `*` names a parameter's row, which takes tags a caller adds",
        source: "Size = [Small, Big(Nat), *]

         code : Size -> Nat
         code(Small) -> 1
         code(Big(n)) -> n
         code(_) -> 7

         main!(host) -> host.exit!(U8.wrap(code(Small) + code(Big(20)) + code(Neither) * 10))",
        expected: 91,
    },
    Program {
        name: "a result written `_` returns the row with `*` it was passed, with the caller's tags",
        source: "kept : ([A, *], Nat) -> _
         kept(x, _) -> x

         code : [A, B, C] -> Nat
         code(A) -> 1
         code(B) -> 2
         code(C) -> 3

         main!(host) -> host.exit!(U8.wrap(code(kept(C, 0)) + code(kept(A, 0)) * 10))",
        expected: 13,
    },
    Program {
        name: "a `where` bound's result may write `*`, which the caller's method fills with its own tags",
        source: "T : [T(Nat)].(
           size : T -> [Small, Big]
           size(T(n)) -> if n < 10 then Small else Big
         )

         small : a -> Nat where a.size : a -> [Small, *]
         small(x) -> x.size() is (
           Small then 1
           _ then 0
         )

         main!(host) -> host.exit!(U8.wrap(small(T(3)) * 10 + small(T(30))))",
        expected: 10,
    },
    Program {
        name: "a row with `*` inside other types, through an alias, and in a callback's answer, is each use's own",
        source: "Failure = [NotFound, *]

         first_code : (List(Result(Nat, Failure)), Nat -> [Stop, *]) -> Nat
         first_code([], _) -> 0
         first_code([Ok(n), *rest], judge) -> judge(n) is (
           Stop then n
           _ then first_code(rest, judge)
         )
         first_code([Error(NotFound), *rest], judge) -> 100 + first_code(rest, judge)
         first_code([Error(_), *rest], judge) -> 10 + first_code(rest, judge)

         judge(n) -> if n > 5 then Stop if n == 0 then Zero else Go(n)

         main!(host) -> host.exit!(U8.wrap(first_code([Error(Odd), Ok(1), Error(NotFound), Ok(0), Ok(9), Ok(20)], judge)))",
        expected: 119,
    },
    Program {
        name: "a row with `*` is passed on where one is wanted, and a callback is given rows as a result is",
        source: "inner : [A, *] -> Nat
         inner(A) -> 1
         inner(_) -> 4

         outer : [A, *] -> Nat
         outer(A) -> 10
         outer(x) -> inner(x) + loose(x)

         loose(A) -> 100
         loose(_) -> 200

         apply : ([A] -> Nat) -> Nat
         apply(f) -> f(A)

         main!(host) -> host.exit!(U8.wrap(outer(A) + outer(B) + apply(outer)))",
        expected: 224,
    },
    Program {
        name: "a test names a tag that a branch, another clause or the caller gives its value",
        source: "status : Nat -> [Done, Failed]
         status(n) -> if n == 0 then Done else Failed

         branched(n) -> (
           s = if n == 9 then Other else status(n)
           s is Other
         )

         climbed(0) -> status(0)
         climbed(n) -> if climbed(n - 1) is Stopped then Stopped if n > 2 then Stopped else status(n)

         even(0) -> status(0)
         even(n) -> if odd(n - 1) is Odd then Even else status(n)

         odd(0) -> status(1)
         odd(n) -> if even(n - 1) is Even then status(0) else Odd

         same(x) -> x

         passed(x) -> same(x) is Whatever

         one(b) -> if b then 1 else 0

         main!(host) -> host.exit!(U8.wrap(one(branched(9)) + one(climbed(4) is Stopped) + one(even(2) is Even) + one(passed(Whatever)) + one(passed(status(1)))))",
        expected: 4,
    },
    Program {
        name: "an unsigned definition's callback adds tags to the row its method starts with",
        source: "walk(xs) -> xs.fold(Done, |acc, x| if x > 3 then Stopped else acc)

         stopped(xs) -> walk(xs) is Stopped

         both(xs, ys) -> (
           first = xs.fold(Done, |acc, x| if x > 3 then Stopped else acc)
           ys.fold(first, |acc, y| if y > 7 then Other(y) else acc) is Other(_)
         )

         trail(xs) -> xs.fold([Start], |seen, x| if x > 3 then seen.append(Big(x)) else seen)

         until : (List(a), b, (b, a) -> [Continue(b), Stop(b)]) -> b
         until([], state, _) -> state
         until([x, *rest], state, f) -> f(state, x) is (
           Continue(next) then until(rest, next, f)
           Stop(done) then done
         )

         hunt(xs) -> until(xs, None, |seen, x| if x > 3 then Stop(Found(x)) else Continue(seen)) is Found(_)

         wide : List(Nat) -> [Done, Stopped, Missing]
         wide([]) -> Missing
         wide(xs) -> walk(xs)

         one(b) -> if b then 1 else 0

         main!(host) -> host.exit!(U8.wrap(one(stopped([1, 5])) + one(stopped([1])) * 10 + one(both([1, 5], [8])) + one(both([5], [2])) * 10 + trail([1, 5]).size() + one(hunt([1, 5])) + one(wide([5]) is Stopped) + one(wide([]) is Missing)))",
        expected: 7,
    },
    Program {
        name: "an unsigned definition calls a method on what a record's, tuple's or row's own method returns",
        source: "shown(x) -> x.inspect().size()

         differs(x, y) -> x.equals(y).not()

         least(x, y) -> x.compare(y).or(Lt) == Lt

         one(b) -> if b then 1 else 0

         main!(host) -> host.exit!(U8.wrap(shown({a: 1}) + shown((1, 2)) * 10 + shown(Red) + one(differs((1, 2), (1, 3))) + one(least((1, 2), (1, 3)))))",
        expected: 71,
    },
    Program {
        name: "a comparison names a tag that a branch, a callback or the caller gives, and two results need share none",
        source: "status : Nat -> [Done, Failed]
         status(n) -> if n == 0 then Done else Failed

         load : Nat -> Result(Nat, [Missing])
         load(n) -> if n == 0 then Error(Missing) else Ok(n)

         other : Nat -> Result(Nat, [Gone])
         other(n) -> if n == 9 then Error(Gone) else Ok(n)

         wider(n) -> if n > 5 then Other else status(n)

         same(x) -> x == Whatever

         climbed(0) -> status(0)
         climbed(n) -> if climbed(n - 1) == Stopped then Stopped if n > 2 then Stopped else status(n)

         walk(xs) -> xs.fold(Done, |acc, x| if acc == Stopped then acc if x > 3 then Stopped else acc)

         one(b) -> if b then 1 else 0

         main!(host) -> (
           equal = load(3) == other(3)
           different = load(0) != other(9)
           fallback = (load(0) | other(3)) == Ok(3)
           tags = one(wider(9) == Other) + one(same(Whatever)) + one(same(Done)) * 10
           stopped = one(climbed(4) == Stopped) + one(walk([1, 5]) == Stopped)
           host.exit!(U8.wrap(one(equal) + one(different) + one(fallback) + tags + stopped))
         )",
        expected: 7,
    },
    Program {
        name: "the rows a message prints of a failure and of a lone tag are written in signatures",
        source: "say! : Host => Result({}, [BrokenPipe, NoSpace, Stalled, Other(Nat)])
         say!(host) -> host.stdout.write!([])

         found : [NotFound, *] -> Nat
         found(NotFound) -> 3
         found(_) -> 0

         main!(host) -> (
           said = say!(host) is (
             Ok(_) then 1
             Error(_) then 0
           )
           host.exit!(U8.wrap(said + found(NotFound) + found(Other)))
         )",
        expected: 4,
    },
];

#[test]
fn programs_return_expected() {
    for Program {
        name,
        source,
        expected,
    } in RUNNING
    {
        let package = Package::new(name, source);
        assert_eq!(package.run(), *expected, "{name}");
    }
}

/// Counts the functions named `name` in the program's Barb before it is
/// optimized.
fn lowered(source: &str, name: &str) -> usize {
    let package = Package::new("lowered", source);
    let barb = crate::support::lower_to_barb(&package.entry(), &X86_64_LINUX).unwrap();
    barb.functions()
        .iter()
        .filter(|function| barb.name(function.name) == name)
        .count()
}

/// `count` returns the tags in its signature, and `wider` needs them in a row
/// with one more. The compiler builds the returned value directly in the
/// caller's row.
///
/// That works for a tag, a call, a branch and the passed-on result of a
/// callback, so no conversion is needed.
#[test]
fn a_returned_value_is_built_in_its_caller_s_row() {
    let built = "
        stop : Nat -> Result(Nat, [Stop])
        stop(0) -> Error(Stop)
        stop(n) -> Ok(n)

        all : List(Nat) -> Result(List(Nat), [Stop])
        all(values) -> values.try_map(|n| stop(n))

        count : Nat -> Result(Nat, [Stop, Low])
        count(0) -> Error(Low)
        count(n) -> (
          m = stop(n - 1)?
          if m > 3 then count(m - 1) else Ok(all([m])?.size())
        )

        wider : Nat -> Result(Nat, [Stop, Low, High])
        wider(n) -> if n > 9 then Error(High) else count(n)

        main!(host) -> host.exit!(U8.wrap(wider(host.args!().size()) is (
          Ok(n) then n
          Error(High) then 1
          Error(_) then 2
        )))";
    assert_eq!(lowered(built, "widen"), 0);
}

/// `value` is built before the compiler knows that it will be returned, so
/// returning it must convert it to the caller's row.
#[test]
fn a_held_value_is_rebuilt_in_its_caller_s_row() {
    let held = "
        stop : Nat -> [Stop, Go]
        stop(0) -> Stop
        stop(_) -> Go

        held : Nat -> [Stop, Go]
        held(n) -> (
          value = stop(n)
          value is (
            Stop then Stop
            Go then value
          )
        )

        wider : Nat -> [Stop, Go, Other]
        wider(n) -> if n > 9 then Other else held(n)

        main!(host) -> host.exit!(wider(host.args!().size()) is (
          Stop then 1
          Go then 2
          Other then 3
        ))";
    assert_eq!(lowered(held, "widen"), 1);
}
