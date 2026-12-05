//! The standard list answers what Ori's does. Each case is a Faun program
//! lowered for x86-64 and run on the reference interpreter, so what it
//! checks is the library and the tiers above a target, whatever any one
//! backend can yet hold: lists of lists, and counts with no bound.

mod support;

use faun_core::targets::Target;
use faun_x86_64_linux::X86_64Linux;
use support::{Exited, Package};

/// A case: what it exercises, an expression of `xs` and `n`, and the
/// status it leaves with.
struct Case {
    name: &'static str,
    expression: &'static str,
    expected: u32,
}

/// Each case: what it exercises, the status it exits with, and what it
/// leaves with from `xs`, `[0, 1, 2, 3, 4]`, and `n`, its length.
const CASES: &[Case] = &[
    Case {
        name: "len",
        expression: "xs.len() + xs.take(0).len()",
        expected: 5,
    },
    Case {
        name: "is_empty",
        expression: "xs.is_empty().to_nat() + xs.take(0).is_empty().to_nat() * 2",
        expected: 2,
    },
    Case {
        name: "append",
        expression: "xs.append(9).get(5).ok_or(0)",
        expected: 9,
    },
    // Dropped past its end, a list is empty wherever it starts.
    Case {
        name: "drop past the end",
        expression: "xs.drop(7).len() + xs.drop(7).append(9).get(0).ok_or(0) * 10 + xs.drop(9).concat([4]).len() * 100",
        expected: 190,
    },
    Case {
        name: "taken and dropped past the end",
        expression: "xs.drop(6).take(3).len() + xs.drop(6).drop(2).len() * 10 + xs.drop(5).append(7).append(8).get(1).ok_or(0) * 20",
        expected: 160,
    },
    Case {
        name: "concat",
        expression: "xs.concat([7, 8]).get(6).ok_or(0) + xs.concat([7, 8]).len() * 10",
        expected: 78,
    },
    Case {
        name: "prepend",
        expression: "xs.prepend(9).get(0).ok_or(0) + xs.prepend(9).len() * 10",
        expected: 69,
    },
    Case {
        name: "map",
        expression: "xs.map(|x| x * 2).get(4).ok_or(0)",
        expected: 8,
    },
    Case {
        name: "map2",
        expression: "xs.map2([10, 20], |a, b| a + b).fold(0, |s, x| s + x)",
        expected: 31,
    },
    Case {
        name: "flat_map",
        expression: "xs.flat_map(|x| [x, x]).len()",
        expected: 10,
    },
    Case {
        name: "flatten",
        expression: "[[1, 2], [], [3]].flatten().len()",
        expected: 3,
    },
    Case {
        name: "join",
        expression: "[[1], [2, 3], [4]].join([0, 0]).len() + [[7]].join([0]).len() * 10",
        expected: 18,
    },
    Case {
        name: "filter",
        expression: "xs.filter(|x| x % 2 == 1).fold(0, |s, x| s + x)",
        expected: 4,
    },
    Case {
        name: "count",
        expression: "xs.count(|x| x % 2 == 0)",
        expected: 3,
    },
    Case {
        name: "any",
        expression: "xs.any(|x| x == 2).to_nat() + xs.any(|x| x == 9).to_nat() * 2",
        expected: 1,
    },
    Case {
        name: "all",
        expression: "[1, 3].all(|x| x % 2 == 1).to_nat() + xs.all(|x| x % 2 == 1).to_nat() * 2",
        expected: 1,
    },
    Case {
        name: "fold",
        expression: "xs.fold(0, |s, x| s * 10 + x)",
        expected: 1_234 % 256,
    },
    Case {
        name: "fold_right",
        expression: "xs.fold_right(0, |x, s| s * 10 + x)",
        expected: 43_210 % 256,
    },
    Case {
        name: "trail",
        expression: "xs.trail(0, |s, x| s + x).get(4).ok_or(0) + xs.trail(0, |s, x| s + x).len() * 20",
        expected: 110,
    },
    Case {
        name: "reverse",
        expression: "xs.reverse().get(0).ok_or(9) + xs.reverse().len() * 10",
        expected: 54,
    },
    Case {
        name: "first",
        expression: "xs.first().ok_or(9) + xs.take(0).first().ok_or(9) * 10",
        expected: 90,
    },
    Case {
        name: "last",
        expression: "xs.last().ok_or(9) + xs.take(0).last().ok_or(9) * 10",
        expected: 94,
    },
    Case {
        name: "get",
        expression: "xs.get(3).ok_or(9) + xs.get(n).ok_or(9) * 10",
        expected: 93,
    },
    Case {
        name: "get_or",
        expression: "xs.get(2).ok_or(9) + xs.get(n).ok_or(9) * 10",
        expected: 92,
    },
    Case {
        name: "put",
        expression: "xs.put(1, 7).get(1).ok_or(0) + xs.put(n, 7).len() * 10 + xs.put(n, 7).get(4).ok_or(0) * 100",
        expected: (7 + 50 + 400) % 256,
    },
    Case {
        name: "set",
        expression: "xs.set(1, 7).ok_or([]).get(1).ok_or(0) + xs.set(n, 7).ok_or([]).len() * 10",
        expected: 7,
    },
    Case {
        name: "find",
        expression: "xs.find(|x| x % 2 == 1).ok_or(9) + xs.find(|x| x == 7).ok_or(9) * 10",
        expected: 91,
    },
    Case {
        name: "find_index",
        expression: "xs.find_index(|x| x == 3).ok_or(9) + xs.find_index(|x| x == 7).ok_or(9) * 10",
        expected: 93,
    },
    Case {
        name: "try_map",
        expression: "xs.try_map(|x| Ok(x + 1)).ok_or([]).fold(0, |s, x| s + x)",
        expected: 15,
    },
    Case {
        name: "exchange",
        expression: "xs.exchange(0, 4).ok_or([]).get(0).ok_or(9) + xs.exchange(0, n).ok_or([]).len() * 10",
        expected: 4,
    },
    Case {
        name: "take",
        expression: "xs.take(2).len() + xs.take(9).len() * 10",
        expected: 52,
    },
    Case {
        name: "drop",
        expression: "xs.drop(1).get(0).ok_or(9) + xs.drop(9).len() * 10",
        expected: 1,
    },
    Case {
        name: "take_while",
        expression: "xs.take_while(|x| x % 4 == x).len()",
        expected: 4,
    },
    Case {
        name: "drop_while",
        expression: "xs.drop_while(|x| x % 4 == x).get(0).ok_or(9)",
        expected: 4,
    },
    Case {
        name: "range",
        expression: "List.range(n).fold(0, |s, x| s + x) + List.range(0).len()",
        expected: 10,
    },
    Case {
        name: "repeat",
        expression: "List.repeat(7, 3).fold(0, |s, x| s + x) + List.repeat(7, 0).len()",
        expected: 21,
    },
];

#[test]
fn every_list_function_answers_what_ori_says() {
    for Case {
        name,
        expression,
        expected,
    } in CASES
    {
        let package = Package::new(
            name,
            &format!(
                "small : Nat -> Nat
                 small(0) -> 0
                 small(Succ(_)) -> 1

                 main! : Host -> []
                 main!(host) -> (
                   n = 4 + small(host.args.len())
                   xs = [0, 1, 2, 3, n - 1]
                   host.exit!(U8.of_nat({expression}))
                 )"
            ),
        );
        assert_eq!(package.run(), *expected, "`{name}`: {expression}");
    }
}

/// A list's first elements are the same buffer holding fewer, so taking
/// them, splitting a list, and cutting one into blocks copy nothing: the
/// standard library's walk for `take` is answered as a view, and no walk of
/// it is left to run. What each answers is what the walk would have.
#[test]
fn taking_a_lists_first_elements_is_a_view_of_it() {
    let package = Package::new(
        "take-view",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> answer(input.stdin.map(|b| b.to_nat() - 48))

         answer : List(Nat) -> Str
         answer(xs) -> (
           cut = xs.blocks(3)
           (front, back) = xs.split_at(2)
           [
             xs.take(4).fold(0, |s, x| s * 10 + x),
             xs.take(99).len(),
             front.len() * 10 + back.len(),
             cut.complete.map(|b| b.fold(0, |s, x| s * 10 + x)).fold(0, |s, x| s + x),
             cut.remainder.fold(0, |s, x| s * 10 + x),
           ].map(|n| n.to_str()).join(\",\")
         )",
    );
    for (input, said) in [
        ("12345678", "1234,8,26,579,78"),
        ("", "0,0,0,0,0"),
        ("123456", "1234,6,24,579,0"),
    ] {
        assert_eq!(
            support::run_file(&package.entry(), input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input}"
        );
    }
    let barb = faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64Linux))
        .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64Linux);
    let machine = faun_core::lower_to_machine_ir(&barb, &X86_64Linux.routines()).unwrap();
    assert!(!machine.render().contains("take_into"));
}

/// Pieces worked out only to be joined are joined as each is worked out:
/// `join` is one walk over its list, which fusion reads, so no list of the
/// pieces is built, and what it answers is what joining that list would.
#[test]
fn pieces_made_only_to_be_joined_are_never_held_as_a_list() {
    let package = Package::new(
        "joined",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> List.range(input.stdin.len()).map(|i| \"${i * 7}\").join(\", \")",
    );
    for (input, said) in [("", ""), ("a", "0"), ("abcd", "0, 7, 14, 21")] {
        assert_eq!(
            support::run_file(&package.entry(), input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
    let barb = faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64Linux))
        .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64Linux);
    let rendered = barb.program().render();
    assert!(!rendered.contains("-> List<Str>"), "{rendered}");
}

/// A list taken apart once, its first element taken and the rest folded
/// onto it, as `max` and `min` take it, is read as it is made: the match
/// on it is a walk of its own, which fusion reads as any walk, so no list
/// of the values is built, and the first is the fold's start.
#[test]
fn the_first_element_and_a_fold_of_the_rest_build_no_list() {
    let package = Package::new(
        "extremes",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> (
           n = input.stdin.len()
           most = List.range(n).map(|i| (i * 7) % 11).max().ok_or(99)
           least = List.range(n).map(|i| (i * 5 + 3) % 13).min().ok_or(99)
           \"${most} ${least} ${spelled(List.range(n).map(|i| i * i))}\"
         )

         spelled : List(Nat) -> Str
         spelled([]) -> \"-\"
         spelled([first, *rest]) -> rest.fold(\"${first}\", |text, x| \"${text}+${x}\")",
    );
    for (input, said) in [
        ("", "99 99 -"),
        ("a", "0 3 0"),
        ("abcd", "10 0 0+1+4+9"),
        ("abcdefgh", "10 0 0+1+4+9+16+25+36+49"),
    ] {
        assert_eq!(
            support::run_file(&package.entry(), input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
    let barb = faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64Linux))
        .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64Linux);
    let rendered = barb.program().render();
    assert!(!rendered.contains("-> List<Nat>"), "{rendered}");
}
