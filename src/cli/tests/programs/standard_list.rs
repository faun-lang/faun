//! Tests that the standard list gives the same results as Ori's.
//!
//! Each case is lowered for x86-64 and run on the reference interpreter. That
//! checks the library and every tier above a target, including lists of lists
//! and counts without a bound, even where a target can't store them yet.

use crate::support::{Exited, Package};
use faun_machine::targets::Target;
use faun_x86_64::X86_64_LINUX;

struct Case {
    name: &'static str,
    expression: &'static str,
    expected: u32,
}

/// The expected statuses are for `xs = [0, 1, 2, 3, 4]` and `n = 5`, its
/// length.
const CASES: &[Case] = &[
    Case {
        name: "size",
        expression: "xs.size() + xs.keep(0).size()",
        expected: 5,
    },
    Case {
        name: "is_empty",
        expression: "xs.is_empty().to_nat() + xs.keep(0).is_empty().to_nat() * 2",
        expected: 2,
    },
    Case {
        name: "append",
        expression: "xs.append(9).get(5).ok_or(0)",
        expected: 9,
    },
    // Dropping more elements than a list has gives an empty list, whatever the
    // list's start in its buffer.
    Case {
        name: "drop past the end",
        expression: "xs.drop(7).size() + xs.drop(7).append(9).get(0).ok_or(0) * 10 + xs.drop(9).concat([4]).size() * 100",
        expected: 190,
    },
    Case {
        name: "taken and dropped past the end",
        expression: "xs.drop(6).keep(3).size() + xs.drop(6).drop(2).size() * 10 + xs.drop(5).append(7).append(8).get(1).ok_or(0) * 20",
        expected: 160,
    },
    Case {
        name: "concat",
        expression: "xs.concat([7, 8]).get(6).ok_or(0) + xs.concat([7, 8]).size() * 10",
        expected: 78,
    },
    Case {
        name: "prepend",
        expression: "xs.prepend(9).get(0).ok_or(0) + xs.prepend(9).size() * 10",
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
        expression: "xs.flat_map(|x| [x, x]).size()",
        expected: 10,
    },
    Case {
        name: "flatten",
        expression: "[[1, 2], [], [3]].flatten().size()",
        expected: 3,
    },
    Case {
        name: "join",
        expression: "[[1], [2, 3], [4]].join([0, 0]).size() + [[7]].join([0]).size() * 10",
        expected: 18,
    },
    Case {
        name: "keep_if",
        expression: "xs.keep_if(|x| x % 2 == 1).fold(0, |s, x| s + x)",
        expected: 4,
    },
    Case {
        name: "drop_if",
        expression: "xs.drop_if(|x| x % 2 == 1).fold(0, |s, x| s * 10 + x)",
        expected: 24,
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
        name: "running_fold",
        expression: "xs.running_fold(0, |s, x| s + x).get(4).ok_or(0) + xs.running_fold(0, |s, x| s + x).size() * 20",
        expected: 110,
    },
    Case {
        name: "reverse",
        expression: "xs.reverse().get(0).ok_or(9) + xs.reverse().size() * 10",
        expected: 54,
    },
    Case {
        name: "first",
        expression: "xs.first().ok_or(9) + xs.keep(0).first().ok_or(9) * 10",
        expected: 90,
    },
    Case {
        name: "last",
        expression: "xs.last().ok_or(9) + xs.keep(0).last().ok_or(9) * 10",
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
        name: "set",
        expression: "xs.set(1, 7).get(1).ok_or(0) + xs.set(n, 7).size() * 10 + xs.set(n, 7).get(4).ok_or(0) * 100",
        expected: (7 + 50 + 400) % 256,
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
        name: "swap",
        expression: "xs.swap(0, 4).get(0).ok_or(9) + xs.swap(n, 0).get(0).ok_or(9) * 10 + xs.swap(2, 2).get(2).ok_or(9) * 100",
        expected: 4 + 2 * 100,
    },
    Case {
        name: "keep",
        expression: "xs.keep(2).size() + xs.keep(9).size() * 10",
        expected: 52,
    },
    Case {
        name: "drop",
        expression: "xs.drop(1).get(0).ok_or(9) + xs.drop(9).size() * 10",
        expected: 1,
    },
    Case {
        name: "keep_while",
        expression: "xs.keep_while(|x| x % 4 == x).size()",
        expected: 4,
    },
    Case {
        name: "drop_while",
        expression: "xs.drop_while(|x| x % 4 == x).get(0).ok_or(9)",
        expected: 4,
    },
    Case {
        name: "range",
        expression: "List.range(n).fold(0, |s, x| s + x) + List.range(0).size()",
        expected: 10,
    },
    Case {
        name: "repeat",
        expression: "List.repeat(7, 3).fold(0, |s, x| s + x) + List.repeat(7, 0).size()",
        expected: 21,
    },
];

#[test]
fn functions_match_ori() {
    for Case {
        name,
        expression,
        expected,
    } in CASES
    {
        let package = Package::new(
            name,
            &format!(
                "import faun {{Succ}}

                 small : Nat -> Nat
                 small(0) -> 0
                 small(Succ(_)) -> 1

                 main!(host) -> (
                   args = host.args!()
                   n = 4 + small(args.size())
                   xs = [0, 1, 2, 3, n - 1]
                   host.exit!(U8.wrap({expression}))
                 )"
            ),
        );
        assert_eq!(package.run(), *expected, "`{name}`: {expression}");
    }
}

/// The first elements of a list can share its buffer, so taking them, splitting
/// a list and cutting it into blocks need no copy. The compiler turns the
/// standard library's loop for `keep` into such a view.
#[test]
fn keep_is_view() {
    let package = Package::new(
        "keep-view",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> answer(input.stdin.map(|b| b.to_nat() - 48))

         answer : List(Nat) -> Str
         answer(xs) -> (
           cut = xs.blocks(3)
           (front, back) = xs.split_at(2)
           [
             xs.keep(4).fold(0, |s, x| s * 10 + x),
             xs.keep(99).size(),
             front.size() * 10 + back.size(),
             cut.complete.map(|b| b.fold(0, |s, x| s * 10 + x)).fold(0, |s, x| s + x),
             cut.remainder.fold(0, |s, x| s * 10 + x),
           ].map(|n| n.inspect()).join(\",\")
         )",
    );
    let program = package.compile();
    for (input, said) in [
        ("12345678", "1234,8,26,579,78"),
        ("", "0,0,0,0,0"),
        ("123456", "1234,6,24,579,0"),
    ] {
        assert_eq!(
            program.run(input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input}"
        );
    }
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let machine = faun_machine::lower_to_machine_ir(&barb, &X86_64_LINUX.routines()).unwrap();
    assert!(!machine.render().contains("take_into"));
}

/// An emptied list keeps its buffer but has no room before its start. A prepend
/// must allocate a different buffer. If it got the old address back, the list
/// would seem to have the room already.
#[test]
fn prepends_to_an_emptied_list() {
    let package = Package::new(
        "emptied",
        "main!(host) -> (
           count = host.stdin.read_all!().ok_or([]).size()
           none = List.range(count).map(|i| \"${i}\").keep(0)
           names = [\"a\", \"b\", \"c\"].fold(none, |list, name| list.prepend(\"${name}${count}\"))
           host.println!(names.join(\",\"))
           host.exit!(0)
         )",
    );
    let program = package.compile();
    for (input, said) in [
        ("", "c0,b0,a0"),
        ("x", "c1,b1,a1"),
        ("eight...", "c8,b8,a8"),
    ] {
        assert_eq!(
            program.run(input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
}

/// `join` is a single loop over its list, so fusion can combine it with the
/// code that makes the pieces. The list of pieces is never built.
#[test]
fn join_builds_no_list() {
    let package = Package::new(
        "joined",
        "main!(host) -> (
           read = host.stdin.read_all!()
           host.println!(sevens(read.ok_or([]).size()))
           host.exit!(0)
         )

         sevens : Nat -> Str
         sevens(count) -> List.range(count).map(|i| \"${i * 7}\").join(\", \")",
    );
    let program = package.compile();
    for (input, said) in [("", ""), ("a", "0"), ("abcd", "0, 7, 14, 21")] {
        assert_eq!(
            program.run(input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let rendered = barb.program().render();
    assert!(!rendered.contains("-> List<Str>"), "{rendered}");
}

/// `max` and `min` match on a list's first element and fold the rest. Fusion
/// treats that match as a loop over the list, so the list of values is never
/// built.
#[test]
fn head_and_fold_build_no_list() {
    let package = Package::new(
        "extremes",
        "main!(host) -> host.run_stdin!(app)

         app : {stdin: List(U8), *} -> Str
         app(input) -> (
           n = input.stdin.size()
           most = List.range(n).map(|i| (i * 7) % 11).max().ok_or(99)
           least = List.range(n).map(|i| (i * 5 + 3) % 13).min().ok_or(99)
           \"${most} ${least} ${spelled(List.range(n).map(|i| i * i))}\"
         )

         spelled : List(Nat) -> Str
         spelled([]) -> \"-\"
         spelled([first, *rest]) -> rest.fold(\"${first}\", |text, x| \"${text}+${x}\")",
    );
    let program = package.compile();
    for (input, said) in [
        ("", "99 99 -"),
        ("a", "0 3 0"),
        ("abcd", "10 0 0+1+4+9"),
        ("abcdefgh", "10 0 0+1+4+9+16+25+36+49"),
    ] {
        assert_eq!(
            program.run(input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let rendered = barb.program().render();
    assert!(!rendered.contains("-> List<Nat>"), "{rendered}");
}

/// Runs `package` on each input in `cases` and compares the line it prints.
/// Then checks whether the optimized Barb contains `builds`, the text of a
/// definition that builds a list.
fn check_built(package: &Package, cases: &[(&str, &str)], builds: &str, built: bool) {
    let program = package.compile();
    for &(input, said) in cases {
        assert_eq!(
            program.run(input.as_bytes()),
            Exited {
                status: 0,
                written: format!("{said}\n")
            },
            "{input:?}"
        );
    }
    let barb =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let barb = faun_driver::optimize(barb, &X86_64_LINUX);
    let rendered = barb.program().render();
    assert_eq!(rendered.contains(builds), built, "{rendered}");
}

/// A fold over the result of `flat_map` or `flatten` can visit each inner list
/// in turn without joining them. A search may stop inside an inner list, so it
/// still builds the joined list.
#[test]
fn a_fold_over_joined_lists_builds_no_list() {
    let joined = |read: &str| {
        Package::new(
            "joined",
            &format!(
                "main!(host) -> host.run_stdin!(app)

                 app : {{stdin: List(U8), *}} -> Str
                 app(input) -> (
                   rows = input.stdin.map(|b| List.repeat(U16.wrap(b.to_nat()), (b % 4).to_nat()))
                   order = List.range(rows.size() + 1).map(|i| i * 5 % 7)
                   picked = order.flat_map(|i| rows.get(i).ok_or([]))
                   \"${{{read}}}\"
                 )"
            ),
        )
    };
    let folded = joined("picked.fold(7, |sum, x| (sum * 31 + x.to_nat()) % 65521)");
    let cases = [
        ("", "7"),
        ("a", "314"),
        ("abc", "42806"),
        ("abcdefg", "21579"),
    ];
    check_built(&folded, &cases, "flat_map_into(v", false);
    let searched = joined("picked.find_index(|x| x == 99).ok_or(50)");
    let cases = [("", "50"), ("abc", "50"), ("abcdefg", "9")];
    check_built(&searched, &cases, "flat_map_into(v", true);
}

/// The list is only built to have its first elements folded, so the fold counts
/// elements and builds nothing. If a second expression reads the taken
/// elements, the list is needed.
#[test]
fn a_fold_over_the_first_elements_builds_no_list() {
    let kept = |read: &str| {
        Package::new(
            "kept",
            &format!(
                "main!(host) -> host.run_stdin!(app)

                 digest : List(U16) -> Nat
                 digest(values) -> values.fold(7, |sum, x| (sum * 31 + x.to_nat()) % 65521)

                 squares : (Nat, Nat) -> List(U16)
                 squares(n, k) -> List.range(n).map(|i| U16.wrap((i * i + 3) % 50)).keep(k)

                 thrice : (Nat, Nat) -> List(U16)
                 thrice(n, k) ->
                   List.range(n).flat_map(|i| List.range(3).map(|j| U16.wrap(i * 3 + j))).keep(k)

                 app : {{stdin: List(U8), *}} -> Str
                 app(input) -> (
                   n = input.stdin.size()
                   {read}
                 )"
            ),
        )
    };
    let folded = kept(
        "none = digest(squares(n, 0))
                   two = digest(squares(n, 2))
                   all = digest(squares(n, n + 5))
                   across = digest(thrice(n, 4))
                   \"${none} ${two} ${all} ${across}\"",
    );
    let cases = [
        ("", "7 7 7 7"),
        ("a", "7 220 220 12007"),
        ("abc", "7 6824 14988 44615"),
        ("abcdefghij", "7 6824 34895 44615"),
    ];
    check_built(&folded, &cases, "-> List<U16> =", false);
    let shared = kept(
        "few = thrice(n, 4)
                   \"${digest(few)} ${few.get(n).ok_or(0)}\"",
    );
    let cases = [("", "7 0"), ("a", "12007 1"), ("abc", "44615 3")];
    check_built(&shared, &cases, "-> List<U16> =", true);
}

/// The loop returns a list and a state, but the caller reads only the list, so
/// the loop fuses like any other. A caller that reads both needs the list
/// built.
#[test]
fn a_list_returned_beside_an_unread_state_is_not_built() {
    let generated = |ending: &str| {
        Package::new(
            "generated",
            &format!(
                "main!(host) -> host.run_stdin!(app)

                 next : U64 -> (U64, U64)
                 next(state) -> (
                   state = state * 6364136223846793005 + 1442695040888963407
                   (state, state >> 33)
                 )

                 app : {{stdin: List(U8), *}} -> Str
                 app(input) -> (
                   n = input.stdin.size()
                   (state, words) = List.range((n + 3) / 4).map_with_state(U64.wrap(n), |state, _| next(state))
                   bytes = words.flat_map(|r| List.range(4).map(|i| U8.wrap((r >> (8 * i)) & 255)))
                   sum = bytes.keep(n).fold(7, |sum, x| (sum * 31 + x.to_nat()) % 65521)
                   \"${{sum}}{ending}\"
                 )"
            ),
        )
    };
    let alone = generated("");
    let cases = [
        ("", "7"),
        ("a", "431"),
        ("abc", "20314"),
        ("abcdefghij", "38010"),
    ];
    check_built(&alone, &cases, "-> List<U64> =", false);
    let both = generated(" ${state % 10}");
    let cases = [
        ("", "7 0"),
        ("a", "431 2"),
        ("abc", "20314 6"),
        ("abcdefghij", "38010 7"),
    ];
    check_built(&both, &cases, "-> (U64, List<U64>) =", true);
}

/// `Map.values` matches on the map in a single arm and builds its list there.
/// The code that reads the list moves into the arm and fuses with it, unless
/// other code reads the list too.
#[test]
fn a_fold_over_the_values_of_a_map_builds_no_list() {
    let valued = |read: &str| {
        Package::new(
            "valued",
            &format!(
                "main!(host) -> host.run_stdin!(app)

                 app : {{stdin: List(U8), *}} -> Str
                 app(input) -> (
                   values = Map.counted(input.stdin).remove(98).values()
                   \"${{values.map(|n| n * 3).fold(1, |sum, n| sum * 5 + n)}}{read}\"
                 )"
            ),
        )
    };
    let cases = [("", "1"), ("aab", "11"), ("abca", "58"), ("bb", "1")];
    check_built(&valued(""), &cases, "-> List<Nat> =", false);
    let cases = [("", "1 0"), ("aab", "11 0"), ("abca", "58 1")];
    let shared = valued(" ${values.get(1).ok_or(0)}");
    check_built(&shared, &cases, "-> List<Nat> =", true);
}
