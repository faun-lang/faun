"""Compare programs that declare several data types with stock Faun.

python3 tiny/data.py target/release/faun target/release/tiny-core
"""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from lists import output, reject, source

SHAPES = """Shape : [Circle(Nat), Square(Nat), Rect({w: Nat, h: Nat}), Dot]
Scene : [Blank, Layer(Shape, Scene), Both(Scene, Scene), Named(Str, List(Shape))]

area : Shape -> Nat
area(Circle(r)) -> 3 * r * r
area(Square(s)) -> s * s
area(Rect({w, h})) -> w * h
area(Dot) -> 0

total : Scene -> Nat
total(Blank) -> 0
total(Layer(s, rest)) -> area(s) + total(rest)
total(Both(a, b)) -> total(a) + total(b)
total(Named(name, shapes)) -> name.size() + shapes.map(area).sum()

shape : Nat -> Shape
shape(n) if n % 4 == 0 then Dot
shape(n) if n % 4 == 1 then Circle(n)
shape(n) -> if n % 4 == 2 then Square(n) else Rect({w: n, h: n + 1})

scene : Nat -> Scene
scene(0) -> Blank
scene(n) if n % 5 == 0 then Named("n${n}", List.range(n).map(shape))
scene(n) -> if n % 3 == 0 then Both(scene(n / 2), scene(n / 3)) else Layer(shape(n), scene(n - 1))

"""

SIDE = """side(s) -> s is (
  Circle(r) | Square(r) then r
  Rect({w, *}) then w
  Dot then 1
)

larger(old, i) -> if area(old) > 40 then shape(i) else Square(i)

"""

CASES = """Expr : [Num(Int), Add(Expr, Expr), Mul(Expr, Expr), Neg(Expr), Sum(Items)]
Items : [Done, Item(Expr, Items)]

simple : Expr -> Expr
simple(Add(Num(0), e) | Add(e, Num(0))) -> simple(e)
simple(Mul(Num(0), _)) -> Num(0)
simple(Mul(Num(1), e)) -> simple(e)
simple(Neg(Neg(e))) -> simple(e)
simple(whole is Add(Num(a), Num(b))) -> if a > b then whole else Num(a + b)
simple(Add(a, b)) -> Add(simple(a), simple(b))
simple(Mul(a, b)) -> Mul(simple(a), simple(b))
simple(Sum(Item(e, Done))) -> simple(e)
simple(e) -> e

value : Expr -> Int
value(Num(n)) -> n
value(Add(a, b)) -> value(a) + value(b)
value(Mul(a, b)) -> value(a) * value(b)
value(Neg(e)) -> -value(e)
value(Sum(items)) -> sum(items, 0)

sum : (Items, Int) -> Int
sum(Done, n) -> n
sum(Item(e, rest), n) -> sum(rest, n + value(e))

size : Expr -> Nat
size(e) -> e is (
  Num(_) then 1
  Add(a, b) | Mul(a, b) then 1 + size(a) + size(b)
  Neg(a) then 1 + size(a)
  Sum(Item(a, _)) then 2 + size(a)
  Sum(Done) then 1
)

expr : (Nat, Int) -> Expr
expr(0, k) -> Num(k % 3)
expr(n, k) if k % 7 == 1 then Neg(Neg(expr(n - 1, k + 2)))
expr(n, k) if k % 7 == 4 then Sum(Item(expr(n - 1, k * 3), if k % 2 == 0 then Done else Item(Num(k), Done)))
expr(n, k) -> if k % 2 == 0 then Add(expr(n - 1, k + 1), expr(n - 1, k + 3)) else Mul(expr(n - 1, k + 5), Num(k % 4))

"""

# Each phase allocates cells of another size, so later ones reuse the memory.
HEAP = """One : [End1, One(Nat, One)]
Two : [End2, Two(Nat, Nat, Two)]
Six : [End6, Six(Nat, Nat, Nat, Nat, Nat, Six)]

one : (Nat, One) -> One
one(0, rest) -> rest
one(n, rest) -> one(n - 1, One(n, rest))

two : (Nat, Two) -> Two
two(0, rest) -> rest
two(n, rest) -> two(n - 1, Two(n, n + 1, rest))

six : (Nat, Six) -> Six
six(0, rest) -> rest
six(n, rest) -> six(n - 1, Six(n, 1, 2, 3, 4, rest))

sum1 : (One, Nat) -> Nat
sum1(End1, n) -> n
sum1(One(a, rest), n) -> sum1(rest, n + a)

sum2 : (Two, Nat) -> Nat
sum2(End2, n) -> n
sum2(Two(a, b, rest), n) -> sum2(rest, n + a + b)

sum6 : (Six, Nat) -> Nat
sum6(End6, n) -> n
sum6(Six(a, _, _, _, b, rest), n) -> sum6(rest, n + a + b)

copy : One -> One
copy(End1) -> End1
copy(One(a, rest)) -> One(a, copy(rest))

"""

EQUAL = """Truth : [Free, Set(Bool), Many(Nat, Nat)].(
  equals : (Truth, Truth) -> Bool
)
Mod : [Zero, Rest(Nat)].(
  equals : (Mod, Mod) -> Bool
  equals(a, b) -> a.value() % 5 == b.value() % 5

  value : Mod -> Nat
  value(Zero) -> 0
  value(Rest(n)) -> n
)

truth : Nat -> Truth
truth(n) if n % 3 == 0 then Free
truth(n) -> if n % 3 == 1 then Set(n % 2 == 0) else Many(n, 18446744073709551616 * n)

"""

PROGRAMS = [
    (EQUAL, """${truth(n) == Free} ${truth(n) == Set(True)} ${truth(n) != Many(2, 36893488147419103232)} ${
      List.range(n).map(truth).count(|t| t == truth(n + 3))} ${Rest(n) == Zero} ${Rest(n) != Rest(6)}""",
     [0, 1, 2, 4, 5, 10, 11]),
    (SHAPES, "${total(scene(n))} ${total(Both(scene(n + 1), Layer(Dot, scene(n + 2))))}", [0, 1, 7, 30, 95]),
    (SHAPES + SIDE, "${List.range(n).map(shape).map(side).sum()} ${area(List.range(n).fold(Dot, larger))}",
     [0, 1, 9, 40]),
    (CASES, "${value(expr(n, 5))} ${size(expr(n, 5))} ${size(simple(expr(n, 2)))} ${value(simple(expr(n, 2)))}",
     [0, 1, 4, 9, 13]),
    (HEAP, """${List.range(20).map(|i| sum1(one(n, One(i, End1)), 0)).sum()} ${
      List.range(20).map(|i| sum2(two(n, Two(i, i, End2)), 0)).sum()} ${
      List.range(20).map(|i| sum6(six(n, End6), i)).sum()} ${sum1(copy(one(n, End1)), 0)}""",
     [0, 3, 4000, 60000]),
]

REJECTED = [
    ("Shape : [Circle(Nat), Square(Nat)]\nScene : [Blank, Layer(Shape, Scene)]\n"
     "f : Scene -> Nat\nf(Blank) -> 0\nf(Layer(Circle(r), _)) -> r\n", "${f(Blank)}"),
    ("A : [One(Nat)]\nB : [Two(Nat)]\nf : A -> Nat\nf(One(n)) -> n\n", "${f(Two(n))}"),
]


def main(stock, tiny):
    for definitions, text, counts in PROGRAMS:
        with TemporaryDirectory() as work:
            file = Path(work) / "main.fn"
            file.write_text(definitions + source(f'"{text}"'))
            images = [file.with_name(mode) for mode in ("build", "demand")]
            for compiler, image in zip((stock, tiny), images):
                run([compiler, image.name, file, "-o", image], check=True)
            for n in counts:
                expected, actual = [output(image, n) for image in images]
                assert expected == actual, (text, n, expected, actual)
    for definitions, text in REJECTED:
        reject(tiny, f'"{text}"', definitions)
    print("Programs with several data types checked")


main(*sys.argv[1:])
