//! Tests that a buffer with no other owner is written in place, even where
//! the program reads it around the write.
//!
//! A step then costs what it writes, not the whole list.

use crate::support::{Counted, MACHINES, Package, Ran, faun, run_counting_fuel};

struct Measured {
    printed: String,
    fuel: u64,
}

/// The program takes the length of its input as the number of steps.
fn measure_fuel(package: &Package, steps: usize) -> Measured {
    let Counted {
        status,
        written,
        fuel,
    } = run_counting_fuel(&package.entry(), &vec![0; steps]);
    assert_eq!(status, 0);
    Measured {
        printed: written.trim().to_owned(),
        fuel,
    }
}

struct Stepped {
    few: String,
    many: String,
}

fn measure_step_cost(package: &Package, len: u64) -> Stepped {
    let Measured {
        printed: few,
        fuel: first,
    } = measure_fuel(package, 100);
    let Measured {
        printed: many,
        fuel: second,
    } = measure_fuel(package, 200);
    let step = (second - first) / 100;
    assert!(
        step * 4 < len,
        "a step cost {step} fuel, as if the {len} elements were copied"
    );
    Stepped { few, many }
}

#[test]
fn self_join_grows_in_place() {
    // LZ77's copy: three bytes from a distance back.
    let package = Package::new(
        "in-place-run",
        r#"
        import faun {Succ}

        grow : (List(U8), Nat, Nat) -> List(U8)
        grow(out, _, 0) -> out
        grow(out, back, Succ(left)) ->
          grow(out.concat(out.drop(out.size() - back).keep(3)), back % 7 + 3, left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          out = grow(List.range(2000).map(|n| U8.wrap(n % 251)), 3, input.stdin.size())
          "${out.size()} ${out.fold(0, |sum, byte| sum + byte.to_nat())} ${out.drop(out.size() - 6)}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |steps: usize| {
        let mut out: Vec<u8> = (0..2000u32)
            .map(|n| u8::try_from(n % 251).unwrap())
            .collect();
        let mut back = 3;
        for _ in 0..steps {
            let from = out.len() - back;
            out.extend_from_within(from..from + 3);
            back = back % 7 + 3;
        }
        let sum: u64 = out.iter().map(|&byte| u64::from(byte)).sum();
        let last: Vec<String> = out[out.len() - 6..].iter().map(u8::to_string).collect();
        format!("{} {sum} [{}]", out.len(), last.join(", "))
    };
    let Stepped { few, many } = measure_step_cost(&package, 2000);
    assert_eq!(few, expected(100));
    assert_eq!(many, expected(200));
}

#[test]
fn word_run_join_keeps_claims() {
    // The elements are counted, so each copied word is claimed again.
    let package = Package::new(
        "in-place-words",
        r#"
        import faun {Succ}

        grow : (List(Str), Nat) -> List(Str)
        grow(out, 0) -> out
        grow(out, Succ(left)) -> grow(out.concat(out.drop(left % out.size()).keep(2)), left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          words = ["a", "bb", "ccc"].map(|word| word.concat("!"))
          doubled = words.concat(words)
          front = words.drop(1).concat(words.keep(2))
          grown = grow(words, input.stdin.size())
          joined = [doubled, front, grown].map(|run| run.join(","))
          joined.join(" ")
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let Measured {
        printed: written, ..
    } = measure_fuel(&package, 3);
    assert_eq!(
        written,
        "a!,bb!,ccc!,a!,bb!,ccc! bb!,ccc!,a!,bb! a!,bb!,ccc!,ccc!,bb!,ccc!,a!,bb!"
    );
}

#[test]
fn reads_before_write() {
    // Hash chains' insert: the second field reads the head that the first
    // field writes over, so the read is evaluated first.
    let package = Package::new(
        "in-place-record",
        r#"
        Chains = {head: List(Nat), prev: List(Nat)}

        insert : (Chains, Nat) -> Chains
        insert({head, prev}, at) ->
          {head: head.set(at * 7 % 1024, at + 1), prev: prev.set(at, head.get(at * 7 % 1024).ok_or(0))}

        walk : (Chains, Nat, Nat) -> Chains
        walk(chains, at, end) if at >= end then chains
        walk(chains, at, end) -> walk(insert(chains, at), at + 1, end)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          {head, prev} = walk({head: List.repeat(0, 1024), prev: List.repeat(0, 256)}, 0, input.stdin.size())
          "${head.sum()} ${prev.sum()}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |steps: usize| {
        let mut head = vec![0usize; 1024];
        let mut prev = vec![0usize; 256];
        for (at, slot) in prev.iter_mut().enumerate().take(steps) {
            let key = at * 7 % 1024;
            *slot = head[key];
            head[key] = at + 1;
        }
        format!(
            "{} {}",
            head.iter().sum::<usize>(),
            prev.iter().sum::<usize>()
        )
    };
    let Stepped { few, many } = measure_step_cost(&package, 1024);
    assert_eq!(few, expected(100));
    assert_eq!(many, expected(200));
}

#[test]
fn reads_for_one_branch_before_write() {
    // A match finder's table: only some steps use the position that the write
    // replaces, and it is still read first.
    let package = Package::new(
        "in-place-branch",
        r#"
        search : (List(Nat), Nat, Nat, Nat) -> Nat
        search(table, at, end, sum) -> (
          if at >= end return sum
          key = at * 7 % 1024
          from = table.get(key).ok_or(0)
          table = table.set(key, at)
          if at % 5 == 0 return search(table, at + 1, end, sum + 1)
          if at % 3 == 0 return search(table, at + 1, end, sum + from)
          search(table, at + 1, end, sum)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> "${search(List.repeat(9, 1024), 0, input.stdin.size(), 0)}"

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |steps: usize| {
        let sum: usize = (0..steps)
            .map(|at| match at {
                _ if at % 5 == 0 => 1,
                _ if at % 3 == 0 => 9,
                _ => 0,
            })
            .sum();
        sum.to_string()
    };
    let Stepped { few, many } = measure_step_cost(&package, 1024);
    assert_eq!(few, expected(100));
    assert_eq!(many, expected(200));
}

#[test]
fn element_write_back_in_place() {
    // Radix sort's buckets. Every bucket starts as one list shared four
    // times, so its first append copies it and later appends grow it in place.
    let package = Package::new(
        "in-place-element",
        r#"
        import faun {Succ}

        deal : (List(List(Nat)), Nat) -> List(List(Nat))
        deal(buckets, 0) -> buckets
        deal(buckets, Succ(left)) -> (
          at = left * 7 % 5
          put = buckets.set(at, buckets.get(at).ok_or([]).append(left))
          matched = if put.get(left % 3) is Ok(bucket) then put.set(left % 3, bucket.append(left)) else put
          deal(dealt(matched, left % 9, left), left)
        )

        dealt : (List(List(Nat)), Nat, Nat) -> List(List(Nat))
        dealt(buckets, at, value) if at >= 6 then dealt(buckets, at - 6, value)
        dealt(buckets, at, value) -> buckets.set(at, buckets.get(at).ok_or([]).append(value))

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          start = List.repeat(List.range(8000), 4)
          dealt = deal(start, input.stdin.size())
          "${start.map(|b| b.size())} ${dealt.map(|b| b.size())} ${dealt.map(|b| b.sum())}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |steps: usize| {
        let mut buckets = vec![(0..8000).collect::<Vec<usize>>(); 4];
        for left in (0..steps).rev() {
            for at in [left * 7 % 5, left % 3, left % 9 % 6] {
                if let Some(bucket) = buckets.get_mut(at) {
                    bucket.push(left);
                }
            }
        }
        let lens: Vec<usize> = buckets.iter().map(Vec::len).collect();
        let sums: Vec<usize> = buckets.iter().map(|b| b.iter().sum()).collect();
        format!("[8000, 8000, 8000, 8000] {lens:?} {sums:?}")
    };
    let Stepped { few, many } = measure_step_cost(&package, 8000);
    assert_eq!(few, expected(100));
    assert_eq!(many, expected(200));
}

#[test]
fn element_emptied_before_it_is_written_over_in_place() {
    // Two kinds of step write the emptied slot in a call, and one here. If
    // that one wrote to the list before the slot was emptied, emptying it
    // would copy the list in every step.
    let package = Package::new(
        "in-place-emptied",
        r#"
        Kind : [Full, Part, Open]

        Slot = {names: List(Nat), kind: Kind, uses: Nat}

        fill : (List(Slot), Nat, List(Nat), Nat) -> List(Slot)
        fill(slots, at, names, 0) -> slots.set(at, {names, kind: Open, uses: 0})
        fill(slots, at, names, left) -> fill(slots, at, names.append(left), left - 1)

        kind : Nat -> Kind
        kind(0) -> Full
        kind(1) -> Part
        kind(_) -> Open

        turn : (List(Slot), Nat, Nat) -> List(Slot)
        turn(slots, _, 0) -> slots
        turn(slots, at, left) -> (
          slots.get(at) is Ok(slot) else return slots
          emptied = slots.set(at, {names: [], kind: Open, uses: 0})
          next = slot.kind is (
            Full then fill(emptied, at, slot.names, 2)
            Part then fill(emptied, at, [], 1)
            Open then emptied.set(at, {uses: slot.uses + 1, kind: kind(left % 9), *slot})
          )
          turn(next, (at + 1) % slots.size(), left - 1)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          slots = List.repeat({names: [1], kind: Open, uses: 0}, 8000)
          turned = turn(slots, 0, input.stdin.size())
          "${turned.map(.uses).sum()} ${turned.map(|slot| slot.names.size()).sum()}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let Stepped { few, many } = measure_step_cost(&package, 8000);
    assert_eq!(few, "100 8000");
    assert_eq!(many, "200 8000");
}

#[test]
fn write_back_keeps_old_lists() {
    let package = Package::new(
        "in-place-kept",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          rows = List.range(3).map(|r| List.range(r + 1))
          kept = rows
          row = rows.get(1).ok_or([])
          grown = rows.set(1, rows.get(1).ok_or([]).append(9))
          missed = grown.set(7, grown.get(7).ok_or([]).append(9))
          empty = List.repeat(List.repeat([], 2), 2)
          cells = List.range(input.stdin.size()).fold(empty, |grid, n| (
            r = n % 3
            c = n / 3 % 2
            line = grid.get(r).ok_or([])
            grid.set(r, line.set(c, line.get(c).ok_or([]).append(n)))
          ))
          words = List.range(2).map(|n| n.inspect())
          said = words.set(0, words.get(0).ok_or("").concat("!"))
          "${kept} ${row} ${grown} ${missed} ${cells} ${words} ${said}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let Measured {
        printed: written, ..
    } = measure_fuel(&package, 7);
    assert_eq!(
        written,
        "[[0], [0, 1], [0, 1, 2]] [0, 1] [[0], [0, 1, 9], [0, 1, 2]] [[0], [0, 1, 9], [0, 1, 2]] \
         [[[0, 6], [3]], [[1], [4]]] [\"0\", \"1\"] [\"0!\", \"1\"]"
    );
}

#[test]
fn rebuilt_front_in_place() {
    let package = Package::new(
        "in-place-front",
        r#"
        import faun {Succ}

        turned : (List(Nat), Nat) -> List(Nat)
        turned(list, k) -> list.keep(k) is (
          [first, *rest] then rest.append(first).concat(list.drop(k))
          [] then list
        )

        replaced : (List(Nat), Nat, Nat) -> List(Nat)
        replaced(list, k, x) -> list.keep(k) is (
          [_, *rest] then [x, *rest].concat(list.drop(k))
          [] then list
        )

        steps : (List(Nat), Nat) -> List(Nat)
        steps(list, 0) -> list
        steps(list, Succ(left)) -> steps(replaced(turned(list, left % 5 + 2), left % 3 + 1, left), left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          out = steps(List.range(4000), input.stdin.size())
          "${out.size()} ${out.fold(0, |sum, n| sum + n)} ${out.keep(6)}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |steps: u64| {
        let mut out: Vec<u64> = (0..4000).collect();
        for left in (0..steps).rev() {
            out[..usize::try_from(left % 5 + 2).unwrap()].rotate_left(1);
            out[0] = left;
        }
        let sum: u64 = out.iter().sum();
        let first: Vec<String> = out[..6].iter().map(u64::to_string).collect();
        format!("{} {sum} [{}]", out.len(), first.join(", "))
    };
    let Stepped { few, many } = measure_step_cost(&package, 4000);
    assert_eq!(few, expected(100));
    assert_eq!(many, expected(200));
}

#[test]
fn zip_reads_overlapping_slices_before_replacing_elements() {
    let package = Package::new(
        "overlapping-zip",
        r#"
        combine : (List(Nat), List(Nat)) -> List(Nat)
        combine(a, b) -> a.zip(b).map(|(x, y)| x + y)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          xs = List.range(input.stdin.size())
          a = combine(xs.drop(1), xs)
          b = combine(xs, xs.drop(2))
          "${a} ${b} ${xs}"
        )

        main!(host) -> host.run_stdin!(app)
        "#,
    );
    assert_eq!(
        measure_fuel(&package, 6).printed,
        "[1, 3, 5, 7, 9] [2, 4, 6, 8] [0, 1, 2, 3, 4, 5]"
    );
}

#[test]
fn appends_after_a_tail_call_keep_a_shared_list() {
    // `fill` gets the empty list from one call and a shared one from another.
    let package = Package::new(
        "in-place-tail-call",
        r#"
        fill : (List(U64), U64) -> List(U64)
        fill(out, n) if n == 0 then out
        fill(out, n) if n % 7 == 3 then fill(out.append(n * 3), n - 1)
        fill(out, n) -> fill(out.append(n), n - 1)

        pick : (List(U64), U64) -> List(U64)
        pick(xs, n) if n % 2 == 0 then fill(xs, n + 1)
        pick(xs, n) if n > 100 then pick(xs, n / 3)
        pick(xs, n) -> fill(xs, n)

        main!(host) -> (
          n = U64.wrap(host.args!().size() + 4)
          base = fill([], n)
          first = pick(base, n)
          second = pick(base, n + 3)
          host.println!("${base.sum()} ${first.sum()} ${second.sum()}")
          host.exit!(0)
        )
    "#,
    );
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), "21 42 72"),
            "{target}: {stderr}"
        );
    }
}
