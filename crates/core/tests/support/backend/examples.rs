use super::faun_core::targets::Target as _;
use super::{
    Binary, EXAMPLES, LADDER, SIZES, TARGET, bytes, corpus, crates, execute, execute_counts,
    execute_with_input, faun, fs, programs, read, status, written,
};

/// Lists of every kind of element, built from a number the program is
/// passed so nothing is evaluated before it runs, then joined, reversed,
/// mapped and compared: bools, bytes, pairs of a small number and a wider
/// one, strings, lists of lists, and records holding strings. Each element
/// is laid out as it is, so each kind is its own layout. Two at a time, so
/// each program is small enough for every machine.
#[test]
fn preserves_values_across_list_layouts() {
    const KINDS: &str = "held : Bool -> Nat
         held(True) -> 1
         held(False) -> 0

         bools : Nat -> Bool
         bools(n) -> [n == 1, n == 2, True].reverse() == [True, False, True]

         bytes : Nat -> Bool
         bytes(n) -> \"xy${n}\".to_utf8().reverse() == \"1yx\".to_utf8()

         pairs : Nat -> Bool
         pairs(n) -> [(n, 300 + n), (2, 5)].map(|(small, wide)| small + wide) == [302, 7]

         strings : Nat -> Bool
         strings(n) -> [\"a${n}\", \"bb\", \"c\"].concat([\"d\"]).reverse() == [\"d\", \"c\", \"bb\", \"a1\"]

         nested : Nat -> Bool
         nested(n) -> [[n, 2], [3]].concat([[4, 5, 6]]).map(|xs| xs.len()) == [2, 1, 3]

         records : Nat -> Bool
         records(n) -> named([{name: \"a${n}\", size: n}, {name: \"b\", size: 2}])

         named : List({name: Str, size: Nat}) -> Bool
         named(held) -> held.map(|r| r.name) == [\"a1\", \"b\"] & held.map(|r| r.size) == [1, 2]";
    for (first, second) in [
        ("bools", "bytes"),
        ("pairs", "nested"),
        ("strings", "records"),
    ] {
        let text = format!(
            "import std.host {{Host}}

             main! : Host -> []
             main!(host) -> (
               n = host.passed.count() % 4
               host.exit!(U8.of_nat(held({first}(n)) + held({second}(n)) * 2))
             )

             {KINDS}"
        );
        let program = read(&text).unwrap_or_else(|e| panic!("{first}: {e}"));
        let program = TARGET
            .prepare(&program)
            .unwrap_or_else(|e| panic!("{first}: {e}"));
        assert_eq!(status(&program), 3, "{first} and {second}");
    }
}

#[test]
fn stores_subword_values_without_clobbering_neighbors() {
    let program = programs::stores_narrower_than_a_word(TARGET.word());
    assert_eq!(status(&program), 6);
}

#[test]
fn reads_bytes_and_eof_from_stdin() {
    // The primitive a program's reading is built on, one byte at a time.
    let program = programs::external::reads_bytes();
    assert_eq!(
        execute_with_input(&program, &[0, 127, 255]),
        (0, String::new())
    );

    // All of it, as a program asks: what goes to standard error is not
    // what goes to standard output.
    let text = fs::read_to_string(written().join("stdin.fn")).expect("the stdin example");
    let source = read(&text).expect("a source program that reads its input");
    let source = TARGET
        .prepare(&source)
        .expect("this target must support the test program");
    assert_eq!(execute_with_input(&source, b"AB"), (6, "AB".to_owned()));
    assert_eq!(execute_with_input(&source, b""), (4, String::new()));

    // Far more than the heap a program starts with holds: where a target
    // has more to give, the heap grows into it.
    if TARGET.word() > 16 {
        // A status a WASI runner passes on, which is below 126.
        let long = vec![b'x'; 100_100];
        let (status, echoed) = execute_with_input(&source, &long);
        assert_eq!(status, (100_100 + 4) % 256);
        assert_eq!(echoed.len(), long.len());
    }
}

/// A walk calling itself runs once for each element, handing on what it
/// carries; an effect in it happens each time, in order; a clause passes
/// over an element, or ends the walk, and `return` leaves the clause.
#[test]
fn preserves_effect_order_in_recursive_walks() {
    let program = read(
        "import std.host {Host, Stdout, IoError}

         summed! : (Stdout, List(Nat), Nat) -> Result(Nat, IoError)
         summed!(_, [], total) -> Ok(total)
         summed!(_, [4, *_], total) -> Ok(total)
         summed!(out, [x, *xs], total) if x % 2 == 0 -> summed!(out, xs, total)
         summed!(out, [x, *xs], total) -> (
           written = out.write_all!(\"${x};\".to_utf8())?
           summed!(out, xs, total + x)
         )

         counted! : (Stdout, Nat) -> Result(Nat, IoError)
         counted!(out, n) -> (
           total = summed!(out, List.range(n + 3), 0)?
           found = [5, 6].find(|head| head > 5)
           if found is Ok(head) return Ok(total * 10 + head)
           Ok(total)
         )

         main! : Host -> []
         main!(host) -> (
           tried = counted!(host.stdout, host.passed.count())
           answer = tried.ok_or(99)
           host.exit!(U8.of_nat(answer))
         )",
    )
    .expect("a program walking by recursion");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let results = execute_counts(&program, &[1, 2]);
    assert_eq!(results, [(46, "1;3;".to_owned()), (46, "1;3;".to_owned())]);
}

/// The arguments a program is run with are a list of strings, its own name
/// first: a greeting names the first after it, or the world where there is
/// none, and the count is how many there are.
#[test]
fn reads_optional_greeting_argument() {
    let program = read(
        "import std.host {Host}

         main! : Host -> []
         main!(host) -> (
           name = host.args.get(1).ok_or(\"world\")
           host.println!(\"Hello, ${name}!\")
           host.exit!(U8.of_nat(host.passed.count()))
         )",
    )
    .expect("a program reading its arguments");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let counts = [1, 2, 3];
    let greeted: Vec<_> = counts
        .iter()
        .map(|&count| (i32::from(count), if count == 1 { "world" } else { "dummy" }))
        .map(|(count, name)| (count, format!("Hello, {name}!\n")))
        .collect();
    assert_eq!(execute_counts(&program, &counts), greeted);
}

/// The wall clock says the time of day, on a target that reads clocks: the
/// seconds after the epoch a program prints lie between those read either
/// side of it, give or take a few for a program run on another machine.
#[test]
fn reads_wall_clock_epoch_seconds() {
    if !TARGET.provides().contains(&"clock_now!") {
        return;
    }
    let program = read(
        "import std.host {Host}

         main! : Host -> []
         main!(host) -> (
           now = host.wall_clock.now!()
           told = host.println!(\"${now.unix_secs()}\")
           host.exit!(0)
         )",
    )
    .expect("a program reading the wall clock");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let seconds = || {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("a clock after the epoch")
            .as_secs()
    };
    let before = seconds();
    let (code, printed) = execute_with_input(&program, b"");
    let after = seconds();
    assert_eq!(code, 0, "{printed}");
    let read: u64 = printed.trim().parse().expect("whole seconds");
    assert!(
        (before - 5..=after + 5).contains(&read),
        "{read} outside {before}..={after}"
    );
}

/// The strings a program is passed are byte strings whatever else it holds:
/// a list of numbers built beside them is not taken for their type.
#[test]
fn keeps_argument_strings_distinct_from_number_lists() {
    let program = read(
        "import std.host {Host}

         main! : Host -> []
         main!(host) -> (
           name = host.args.get(1).ok_or(\"world\")
           sizes = [name.len(), host.passed.count()]
           host.println!(\"Hello, ${name}!\")
           host.exit!(U8.of_nat((sizes.len() + sizes.sum()) % 8))
         )",
    )
    .expect("a program reading its arguments");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute_counts(&program, &[2]),
        [((2 + 5 + 2) % 8, "Hello, dummy!\n".to_owned())]
    );
}

/// Advent of Code 2015, day one, on an input far longer than a stack of
/// frames goes: each step calls the next in tail position, which is a loop.
/// A 16-bit machine's heap holds a shorter walk, still past its frames.
#[test]
fn runs_tail_recursion_in_constant_stack() {
    let steps = if TARGET.word() == 16 { 300 } else { 20_000 };
    let path = crates().join("frontend/examples/aoc/201501.fn");
    let text = fs::read_to_string(&path).expect("the day one example");
    let program = read(&text).expect("the day one example compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let input = "(()".repeat(steps);
    assert_eq!(
        execute_with_input(&program, input.as_bytes()),
        (0, format!("Ok({{part1: {steps}, part2: 0}})\n"))
    );
}

/// Walks building a list on the way out, `[f(x), *walk(rest)]`, on a list
/// far longer than a stack of frames goes: each is built front to back in a
/// loop, a filter skipping elements and a walk answering its list beside a
/// state as well.
#[test]
fn builds_recursive_lists_in_constant_stack() {
    let length: u64 = if TARGET.word() == 16 { 300 } else { 200_000 };
    let text = format!(
        "import std.host {{Host}}

         doubled : List(Nat) -> List(Nat)
         doubled([]) -> []
         doubled([x, *rest]) -> [x + x, *doubled(rest)]

         odd : List(Nat) -> List(Nat)
         odd([]) -> []
         odd([x, *rest]) if x % 2 == 1 -> [x, *odd(rest)]
         odd([_, *rest]) -> odd(rest)

         running : (List(Nat), Nat) -> (Nat, List(Nat))
         running([], total) -> (total, [])
         running([x, *rest], total) -> (
           (last, totals) = running(rest, total + x)
           (last, [total, *totals])
         )

         main! : Host -> []
         main!(host) -> (
           xs = List.range({length} + host.passed.count() - 1)
           (last, totals) = running(odd(xs), 0)
           both = doubled(xs).len() + totals.len()
           host.exit!(U8.of_nat((both + last) % 100))
         )"
    );
    let program = read(&text).expect("the walks compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    // Every element doubled, the odd half, and the odd ones summed, kept
    // below the statuses WASI rejects.
    let half = length / 2;
    let odd_sum = half.pow(2);
    let status = (length + half + odd_sum) % 100;
    assert_eq!(
        execute(&program),
        (i32::try_from(status).expect("a byte"), String::new())
    );
}

/// A walk inside another, for more steps of the outer than a stack of
/// frames goes: where the inner one ends, the outer continues by calling
/// itself in tail position, and an inner one finding its answer ends both.
/// Each iterates in constant stack; three deep too, passing over
/// elements at every depth or at none.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one program's four nests of walks, each a shape that must go round"
)]
fn runs_nested_walks_in_constant_stack() {
    let rounds: u64 = if TARGET.word() == 16 { 300 } else { 200_000 };
    let text = format!(
        "import std.host {{Host}}

         marked : Nat -> Nat
         marked(count) -> (
           (seen, groups) = marking(List.range(count), List.repeat(False, count), 0)
           groups + seen.count(|mark| mark)
         )

         marking : (List(Nat), List(Bool), Nat) -> (List(Bool), Nat)
         marking([], seen, groups) -> (seen, groups)
         marking([start, *starts], seen, groups) if start % 2 == 1 -> marking(starts, seen, groups)
         marking([start, *starts], seen, groups) -> marking(starts, walked([start], seen), groups + 1)

         walked : (List(Nat), List(Bool)) -> List(Bool)
         walked([], seen) -> seen
         walked([*stack, node], seen) -> walked(stack, seen.put(node, True))

         first_past : (Nat, Nat) -> Nat
         first_past(count, limit) -> past(List.range(count), limit)

         past : (List(Nat), Nat) -> Nat
         past([], _) -> 0
         past([start, *starts], limit) if start % 2 == 1 -> past(starts, limit)
         past([start, *starts], limit) -> (
           found = beyond([start], limit)
           if found is Ok(node) return node
           past(starts, limit)
         )

         beyond : (List(Nat), Nat) -> Result(Nat, [Missing])
         beyond([], _) -> Err(Missing)
         beyond([*_, node], limit) if node >= limit -> Ok(node)
         beyond([*stack, _], limit) -> beyond(stack, limit)

         nested : Nat -> Nat
         nested(count) -> outer(List.range(count), 0)

         outer : (List(Nat), Nat) -> Nat
         outer([], total) -> total
         outer([a, *rest], total) -> outer(rest, inner([a, a + 1], total))

         inner : (List(Nat), Nat) -> Nat
         inner([], total) -> total
         inner([b, *rest], total) -> inner(rest, innermost([b], total))

         innermost : (List(Nat), Nat) -> Nat
         innermost([], total) -> total
         innermost([*stack, _], total) -> innermost(stack, total + 1)

         skipping : Nat -> Nat
         skipping(count) -> skip_outer(List.range(count), 0)

         skip_outer : (List(Nat), Nat) -> Nat
         skip_outer([], total) -> total
         skip_outer([a, *rest], total) if a % 2 == 1 -> skip_outer(rest, total)
         skip_outer([a, *rest], total) -> skip_outer(rest, skip_inner([a, a], total))

         skip_inner : (List(Nat), Nat) -> Nat
         skip_inner([], total) -> total
         skip_inner([b, *rest], total) if b % 4 == 2 -> skip_inner(rest, total)
         skip_inner([b, *rest], total) -> skip_inner(rest, skip_innermost([b], total))

         skip_innermost : (List(Nat), Nat) -> Nat
         skip_innermost([], total) -> total
         skip_innermost([*stack, node], total) if node % 8 == 4 -> skip_innermost(stack, total)
         skip_innermost([*stack, _], total) -> skip_innermost(stack, total + 1)

         main! : Host -> []
         main!(host) -> (
           count = {rounds} + host.passed.count() - 1
           two = marked(count) + first_past(count, count - 2)
           three = nested(count) + skipping(count)
           host.exit!(U8.of_nat((two + three) % 100))
         )"
    );
    let program = read(&text).expect("the walks compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    // Every other start marks one node and adds a group, and the last even
    // start is the first past the limit. Three deep, every start counts
    // twice, or, skipping, only every eighth does.
    let two = rounds + rounds - 2;
    let three = 2 * rounds + 2 * ((rounds - 1) / 8 + 1);
    let status = (two + three) % 100;
    assert_eq!(
        execute(&program),
        (i32::try_from(status).expect("a byte"), String::new())
    );
}

/// Counted walks, a count taken down and a position below a bound kept,
/// each evaluating a product of what it counts up, passed counts on
/// either side of where a 32-bit target's copy of them takes over: half a
/// word, 65,535. Every count answers what the walk answers, the copy's or
/// the walk's own.
#[test]
fn preserves_sums_across_loop_specialization_threshold() {
    let base: u64 = if TARGET.word() == 16 { 254 } else { 65_534 };
    let text = format!(
        "import std.host {{Host}}

         summed : (List(Nat), Nat) -> Nat
         summed([], total) -> total
         summed([x, *xs], total) -> summed(xs, total + x)

         below : (Nat, Nat, Nat) -> Nat
         below(i, n, total) -> (
           if i >= n return total
           below(i + 1, n, total + i * 7919 % 251)
         )

         main! : Host -> []
         main!(host) -> (
           n = {base} + host.passed.count()
           down = summed(List.range(n).map(|i| i * 7919 % 251), 0)
           printed = host.println!(\"${{down}} ${{below(0, n, 0)}}\")
           host.exit!(0)
         )"
    );
    let program = read(&text).expect("the walks compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let counts = [1, 2, 3];
    let expected: Vec<(i32, String)> = counts
        .iter()
        .map(|&count| {
            let n = base + u64::from(count);
            let total: u64 = (0..n).map(|i| i * 7919 % 251).sum();
            (0, format!("{total} {total}\n"))
        })
        .collect();
    assert_eq!(execute_counts(&program, &counts), expected);
}

/// Lists of `List.range(n).map(f)` read by position: past their end, which
/// finds nothing as it does in a list built, two positions a step, one
/// position once without iterating, and the same list also passed to
/// something else, or read at a position not counted up, which keeps it
/// built. Every one answers what the list built answers.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "five readers, each beside what the list built answers"
)]
fn indexes_mapped_ranges_and_checks_bounds() {
    // Each reader, how it is passed its list, and what the list built
    // answers for `n` elements. The 6502 holds two of them at a time.
    type Reference = fn(u64) -> u64;
    fn get(xs: &[u64], i: u64, or: u64) -> u64 {
        usize::try_from(i)
            .ok()
            .and_then(|i| xs.get(i))
            .copied()
            .unwrap_or(or)
    }
    let readers: [(&str, &str, Reference); 5] = [
        (
            "past : (List(Nat), Nat, Nat) -> Nat
             past(xs, i, sum) -> (
               if i >= xs.len() + 3 return sum
               past(xs, i + 1, sum + xs.get(i).ok_or(1000))
             )",
            "past(List.range(n).map(|i| i * i + 1), 0, 0)",
            |n| {
                let xs: Vec<u64> = (0..n).map(|i| i * i + 1).collect();
                (0..n + 3).map(|i| get(&xs, i, 1000)).sum()
            },
        ),
        (
            "pairs : (List(Nat), Nat, Nat) -> Nat
             pairs(xs, i, sum) -> (
               if i > xs.len() return sum
               pairs(xs, i + 2, sum * 3 + xs.get(i).ok_or(5))
             )",
            "pairs(List.range(n).map(|i| i * 11 % 7), 0, 0)",
            |n| {
                let xs: Vec<u64> = (0..n).map(|i| i * 11 % 7).collect();
                (0..=n)
                    .step_by(2)
                    .fold(0, |sum, i| sum * 3 + get(&xs, i, 5))
            },
        ),
        (
            "fifth : List(Nat) -> Nat
             fifth(xs) -> xs.get(5).ok_or(77)",
            "fifth(List.range(n).map(|i| i + 40))",
            |n| if n > 5 { 45 } else { 77 },
        ),
        (
            "kept : (List(Nat), Nat, Nat) -> Nat
             kept(xs, i, sum) -> (
               if i >= xs.len() + 3 return sum
               kept(xs, i + 1, sum + xs.get(i).ok_or(1000))
             )

             both : List(Nat) -> Nat
             both(xs) -> kept(xs, 0, 0) + xs.sum()",
            "both(List.range(n).map(|i| i * 3))",
            |n| {
                let xs: Vec<u64> = (0..n).map(|i| i * 3).collect();
                (0..n + 3).map(|i| get(&xs, i, 1000)).sum::<u64>() + xs.iter().sum::<u64>()
            },
        ),
        (
            "back : (List(Nat), Nat, Nat) -> Nat
             back(xs, i, sum) -> (
               if i >= xs.len() return sum
               back(xs, i + 1, sum * 7 % 1000003 + xs.get(xs.len() - 1 - i).ok_or(0))
             )",
            "back(List.range(n).map(|i| i + 2), 0, 0)",
            |n| (0..n).fold(0, |sum, i| sum * 7 % 1_000_003 + (n - 1 - i) + 2),
        ),
    ];
    let at_once = if TARGET.word() == 16 {
        1
    } else {
        readers.len()
    };
    for some in readers.chunks(at_once) {
        let definitions: Vec<&str> = some.iter().map(|(definition, _, _)| *definition).collect();
        let calls: Vec<String> = some
            .iter()
            .map(|(_, call, _)| format!("${{{call}}}"))
            .collect();
        let text = format!(
            "import std.host {{Host}}

             {}

             main! : Host -> []
             main!(host) -> (
               n = 3 + host.passed.count()
               printed = host.println!(\"{}\")
               host.exit!(0)
             )",
            definitions.join("\n\n"),
            calls.join(" ")
        );
        let program = read(&text).expect("the readers compile");
        let program = TARGET
            .prepare(&program)
            .expect("this target must support the test program");
        let counts = [1, 2, 3];
        let expected: Vec<(i32, String)> = counts
            .iter()
            .map(|&count| {
                let n = 3 + u64::from(count);
                let results: Vec<String> = some
                    .iter()
                    .map(|(_, _, expected)| expected(n).to_string())
                    .collect();
                (0, format!("{}\n", results.join(" ")))
            })
            .collect();
        assert_eq!(execute_counts(&program, &counts), expected, "{text}");
    }
}

/// Exercise day 18's row kernel with runtime cells on every target. The
/// complete application exceeds sim65's 64 KiB code space; the larger
/// targets also run its expectations and both hundred-step stdin solvers.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one example's kernel, expectations and stdin cases, with a smaller fixture for sim65"
)]
fn runs_animated_lights_example() {
    let text = include_str!("../../../../frontend/examples/aoc/201518.fn");
    let kernel = text.replace(
        "main!(host) -> host.run_stdin!(app)",
        "main!(host) -> (
           cell = U8.of_nat(host.passed.count() % 2)
           row = [cell, 1, cell]
           next = row.map2(row_sums(row), |current, total| next_light(current, total - current))
           ordinary = next.count(|light| light == 1)
           stuck = corner_row(next, True).count(|light| light == 1)
           host.exit!(U8.of_nat(ordinary * 10 + stuck))
    )",
    );
    let program = read(&kernel).expect("the day 18 row kernel compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute_counts(&program, &[1, 2, 3, 4]),
        [13, 2, 13, 2].map(|status| (status, String::new()))
    );
    if TARGET.word() == 16 {
        return;
    }

    let path = crates().join("frontend/examples/aoc/201518.fn");
    let program = faun::expectations_at(&path, &TARGET).expect("the day 18 expectations compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(execute(&program), (0, String::new()));

    let program = read(text).expect("the day 18 example compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    for (input, expected) in [
        ("##\n##\n", "Ok({part1: 4, part2: 4})\n"),
        ("..\n..\n", "Ok({part1: 0, part2: 4})\n"),
        ("#\n", "Ok({part1: 0, part2: 1})\n"),
        ("..\n.\n", "Err(UnequalRows)\n"),
    ] {
        assert_eq!(
            execute_with_input(&program, input.as_bytes()),
            (0, expected.to_owned()),
            "{input:?}"
        );
    }
}

/// Exercise day 19's overlapping replacement walk on every target. The
/// full parser and hash set exceed sim65's code space; the larger targets
/// also run all expectations and both parts on input read from stdin.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one example's replacement kernel, expectations and stdin cases, scaled for sim65"
)]
fn replaces_overlapping_molecule_matches() {
    let text = include_str!("../../../../frontend/examples/aoc/201519.fn");
    let kernel = text.replace(
        "main!(host) -> host.run_stdin!(app)",
        "main!(host) -> (
           count = host.passed.count()
           rule = Rule(\"AA\".to_utf8(), \"B\".to_utf8())
           made = replace_each(rule, [], List.repeat('A', count), [])
           valid = made.all(|molecule| molecule.len() == count - 1 & molecule.count(|byte| byte == 'B') == 1)
           host.exit!(U8.of_nat(valid.select(made.len(), 99) % 256))
    )",
    );
    let program = read(&kernel).expect("the day 19 replacement kernel compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute_counts(&program, &[1, 2, 3, 4]),
        [0, 1, 2, 3].map(|status| (status, String::new()))
    );
    if TARGET.word() == 16 {
        return;
    }

    let path = crates().join("frontend/examples/aoc/201519.fn");
    let program = faun::expectations_at(&path, &TARGET).expect("the day 19 expectations compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(execute(&program), (0, String::new()));

    let program = read(text).expect("the day 19 example compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    for (input, expected) in [
        (
            "e => H\ne => O\nH => HO\nH => OH\nO => HH\n\nHOH\n",
            "Ok({part1: 4, part2: 3})\n",
        ),
        (
            "e => H\ne => O\nH => HO\nH => OH\nO => HH\n\nHOHOHO\n",
            "Ok({part1: 7, part2: 6})\n",
        ),
        ("e => AAA\nAA => B\n\nAAA", "Ok({part1: 2, part2: 1})\n"),
        (
            "e => H\nH => HH\nH => HH\n\nHH",
            "Ok({part1: 1, part2: 2})\n",
        ),
        ("e => AB\nAB => C\n\nC", "Ok({part1: 0, part2: 2})\n"),
        (
            "e => H\nH => AB\nX => AB\n\nAB",
            "Ok({part1: 0, part2: 2})\n",
        ),
        ("e => A\nA => B\nB => A\n\nC", "Err(Unfabricable)\n"),
        ("H -> O\n\nH", "Err(MalformedRule)\n"),
    ] {
        assert_eq!(
            execute_with_input(&program, input.as_bytes()),
            (0, expected.to_owned()),
            "{input:?}"
        );
    }
    // Every rule raises the additive weight by one, and expanding the
    // leading A forty times constructs this target: 41 is a proven minimum.
    let input = format!("e => AB\nA => ARnBYBAr\n\nA{}B", "RnBYBAr".repeat(40));
    assert_eq!(
        execute_with_input(&program, input.as_bytes()),
        (0, "Ok({part1: 41, part2: 41})\n".to_owned())
    );
}

/// The fabrication search's priority queue orders runtime costs on all
/// three targets, including sim65 where the complete search cannot fit.
#[test]
fn orders_molecule_search_by_estimated_cost() {
    let text = include_str!("../../../../frontend/examples/aoc/201519.fn").replace(
        "main!(host) -> host.run_stdin!(app)",
        "import std {Succ}

         ordered : (Work, Nat, Nat) -> Bool
         ordered(Empty, _, 0) -> True
         ordered(Queued(cost, _, _, left, right), expected, Succ(fuel)) if cost == expected ->
           ordered(merge_work(left, right), expected + 1, fuel)
         ordered(_, _, _) -> False

         main!(host) -> (
           queue = List.range(6).fold(Empty, |queue, at|
             merge_work(Queued((at + host.passed.count()) % 6, at, [], Empty, Empty), queue))
           host.exit!(U8.of_nat(ordered(queue, 0, 6).select(0, 1)))
         )",
    );
    let program = read(&text).expect("the medicine queue compiles");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute_counts(&program, &[1, 2, 3, 4, 5, 6]),
        std::array::from_fn::<_, 6, _>(|_| (0, String::new()))
    );
}

/// A package's expectations, built as `faun test` builds them, say which
/// do not hold, whatever the target: here the third, a comparison, with
/// both its sides.
#[test]
fn reports_failed_package_expectations() {
    let text = "bucket : Nat -> Nat
                bucket(0) -> 0
                bucket(1 | 2) -> 1
                bucket(_) -> 2

                total : Str -> Nat
                total(text) -> text.split(\",\").map(|piece| Nat.from_str(piece.trim()).ok_or(0)).sum()

                expect bucket(2) == 1 & bucket(7) == 2
                expect total(\"3, 4,5\") == 12
                expect [3, 1, 2].sort() == [3, 2, 1]
                expect \"b\\na\".lines().sort() == [\"a\", \"b\"]

                main!(host) -> host.exit!(9)";
    let program = faun::expectations(text, &TARGET).expect("the expectations compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(
        execute(&program),
        (0, "3-\u{1f}[1, 2, 3]\u{1f}[3, 2, 1]\u{1e}".to_owned())
    );
}

/// Generated builder lambdas share a span but keep their own identities,
/// including when their arguments contain callbacks capturing runtime data.
#[test]
fn preserves_distinct_generated_callbacks() {
    let text = r#"both : (Result(a, e), Result(b, e), (a, b) -> c) -> Result(c, e)
                  both(Ok(x), Ok(y), f) -> Ok(f(x, y))
                  both(Err(e), _, _) -> Err(e)
                  both(_, Err(e), _) -> Err(e)

                  built : Nat -> Result({a: Nat, b: Nat, c: Bool}, [Malformed])
                  built(n) -> both({a: Ok([n, 2].map(|x| x + n).sum()), b: Ok(n + 3), c: Ok(True)})

                  show(x) -> "${x}"

                  main!(host) -> (
                    n = host.passed.count()
                    r = built(n).ok_or({a: 0, b: 0, c: False})
                    host.println!("${show(r.a)} ${r.b.to_str()} ${r.c}")
                    host.exit!(0)
                  )"#;
    let program = read(text).expect("generated callbacks lower to first-order IR");
    let program = TARGET
        .prepare(&program)
        .expect("the target must support the test program");
    assert_eq!(
        execute_counts(&program, &[1, 3]),
        [(0, "5 4 True\n".to_owned()), (0, "11 6 True\n".to_owned())]
    );
}

/// The standard library holds every expectation it has of itself, whatever
/// the target.
#[test]
fn passes_standard_library_expectations() {
    let program = faun::expectations_at(::faun_frontend::standard_path(), &TARGET)
        .expect("the standard expectations compile");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(execute(&program), (0, String::new()));
}

#[test]
fn runs_written_examples() {
    for entry in fs::read_dir(written()).expect("the examples") {
        let path = entry.expect("an example").path();
        let text = fs::read_to_string(&path).expect("an example to read");
        let program = read(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let program = TARGET
            .prepare(&program)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if path.file_stem().and_then(|name| name.to_str()) == Some("hello") {
            assert_eq!(execute(&program), (0, "Hello, world!\n".to_owned()));
        } else {
            assert_eq!(status(&program), 4, "{}", path.display());
        }
    }
}

/// Every program whose size is recorded, in the order `SIZES` holds them.
/// The ladder says what the whole compiler does, so it is measured as the
/// compiler builds it; the rest as a target favouring size writes them.
#[test]
fn matches_recorded_image_sizes() {
    let column = match TARGET.name() {
        "x86_64-linux" => 0,
        "mos6502-sim65" => 1,
        // A Mach-O's segments lie on 16 KiB pages, so every image here is
        // the same few pages long whatever its code: no size says anything.
        "aarch64-macos" => return,
        _ => 2,
    };
    let ladder = LADDER.iter().map(|&(name, text)| {
        let program = read(text).unwrap_or_else(|e| panic!("{name}: {e}"));
        let image = TARGET.compile_machine_ir(&program).expect("compilation");
        (name, image.len())
    });
    let corpus = corpus()
        .into_iter()
        .map(|(name, program)| (name, bytes(&program).len()));
    let examples = EXAMPLES.iter().map(|&name| {
        let text = fs::read_to_string(written().join(format!("{name}.fn"))).expect("an example");
        let program = read(&text).unwrap_or_else(|e| panic!("{name}: {e}"));
        (name, bytes(&program).len())
    });
    let arithmetic = [
        ("runtime Mul", Binary::Mul),
        ("runtime Div", Binary::Div),
        ("runtime Mod", Binary::Mod),
    ]
    .map(|(name, op)| {
        let program = programs::arithmetic::cases(16, op, &[(65535, 1)]);
        (name, bytes(&program).len())
    });
    let measured: Vec<_> = ladder
        .chain(corpus)
        .chain(examples)
        .chain(arithmetic)
        .collect();
    let recorded: Vec<_> = SIZES
        .iter()
        .map(|&(name, sizes)| (name, sizes[column]))
        .collect();
    assert_eq!(measured, recorded, "(program, size)");
}

#[test]
fn declares_every_provided_routine() {
    let routines = TARGET.routines();
    for export in TARGET.provides() {
        assert!(
            routines.get(export).is_some() || routines.startup(export).is_some(),
            "it answers for `{export}`, which is neither a routine nor a startup value"
        );
    }
}
