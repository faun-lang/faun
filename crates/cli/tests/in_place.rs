//! A buffer nothing else holds is written where it lies, even where the
//! program reads it around the write: a run of a list joined to it, a read
//! of a list written beside it in the same record, and an element read out
//! of a list and written back grown, each leave the list held once when it
//! is written, so a step costs what it writes and not the whole list.
mod support;

use faun_core::targets::Target;
use faun_mos6502_sim65::Mos6502Sim65;
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64Linux;
use support::{Counted, Package, run_counting_fuel};

/// What a program printed, and the fuel it spent.
struct Measured {
    printed: String,
    fuel: u64,
}

/// The fuel a program spends on `steps` bytes of input, which it takes as
/// how many steps to make, and what it prints.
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

/// What a program printed after few steps and after many.
struct Stepped {
    few: String,
    many: String,
}

/// Whether 100 steps more cost far less, a step, than the `len` elements of
/// the list a copy would move.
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
fn a_list_joined_to_a_run_of_itself_grows_where_it_lies() {
    // LZ77's copy: three bytes from a distance back, joined to the window.
    let package = Package::new(
        "in-place-run",
        r#"
        grow : (List(U8), Nat, Nat) -> List(U8)
        grow(out, _, 0) -> out
        grow(out, back, Succ(left)) ->
          grow(out.concat(out.drop(out.len() - back).take(3)), back % 7 + 3, left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          out = grow(List.range(2000).map(|n| U8.of_nat(n % 251)), 3, input.stdin.len())
          "${out.len()} ${out.fold(0, |sum, byte| sum + byte.to_nat())} ${out.drop(out.len() - 6)}"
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
fn a_run_of_words_joined_to_its_list_keeps_every_claim() {
    // Elements holding counts: each copied word is claimed again, and the
    // runs taken from inside, before and across the list are each what
    // they were before the join.
    let package = Package::new(
        "in-place-words",
        r#"
        grow : (List(Str), Nat) -> List(Str)
        grow(out, 0) -> out
        grow(out, Succ(left)) -> grow(out.concat(out.drop(left % out.len()).take(2)), left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          words = ["a", "bb", "ccc"].map(|word| word.concat("!"))
          doubled = words.concat(words)
          front = words.drop(1).concat(words.take(2))
          grown = grow(words, input.stdin.len())
          "${doubled.join(",")} ${front.join(",")} ${grown.join(",")}"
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
fn a_read_beside_a_write_of_the_same_list_is_made_before_it() {
    // Hash chains' insert: the second field reads the head the first
    // writes over, so the read is worked out first.
    let package = Package::new(
        "in-place-record",
        r#"
        Chains = {head: List(Nat), prev: List(Nat)}

        insert : (Chains, Nat) -> Chains
        insert({head, prev}, at) ->
          {head: head.put(at * 7 % 1024, at + 1), prev: prev.put(at, head.get(at * 7 % 1024).ok_or(0))}

        walk : (Chains, Nat, Nat) -> Chains
        walk(chains, at, end) if at >= end -> chains
        walk(chains, at, end) -> walk(insert(chains, at), at + 1, end)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          {head, prev} = walk({head: List.repeat(0, 1024), prev: List.repeat(0, 256)}, 0, input.stdin.len())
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
fn an_element_read_out_and_written_back_grows_where_it_lies() {
    // Buckets of a radix sort: each step appends to the bucket it reads,
    // in a binding, in an arm of a match on the read, and in a definition
    // answering the write, and a step past the last bucket changes nothing. Every bucket starts as one list,
    // held four times, so each is copied once, by its first append, and
    // grows where it lies after.
    let package = Package::new(
        "in-place-element",
        r#"
        deal : (List(List(Nat)), Nat) -> List(List(Nat))
        deal(buckets, 0) -> buckets
        deal(buckets, Succ(left)) -> (
          at = left * 7 % 5
          put = buckets.put(at, buckets.get(at).ok_or([]).append(left))
          matched = if put.get(left % 3) is Ok(bucket) then put.put(left % 3, bucket.append(left)) else put
          deal(dealt(matched, left % 9, left), left)
        )

        dealt : (List(List(Nat)), Nat, Nat) -> List(List(Nat))
        dealt(buckets, at, value) if at >= 6 -> dealt(buckets, at - 6, value)
        dealt(buckets, at, value) -> buckets.put(at, buckets.get(at).ok_or([]).append(value))

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          start = List.repeat(List.range(8000), 4)
          dealt = deal(start, input.stdin.len())
          "${start.map(|b| b.len())} ${dealt.map(|b| b.len())} ${dealt.map(|b| b.sum())}"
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
fn an_element_written_back_leaves_every_kept_list_as_it_was() {
    // The list of rows kept beside the one written, a row read out and
    // kept, a write past the end, rows of cells each grown where it is
    // read, and words, each a wrapped list.
    let package = Package::new(
        "in-place-kept",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          rows = List.range(3).map(|r| List.range(r + 1))
          kept = rows
          row = rows.get(1).ok_or([])
          grown = rows.put(1, rows.get(1).ok_or([]).append(9))
          missed = grown.put(7, grown.get(7).ok_or([]).append(9))
          grid = List.repeat(List.repeat([], 2), 2)
          cells = List.range(input.stdin.len()).fold(grid, |grid, n| (
            r = n % 3
            c = n / 3 % 2
            row = grid.get(r).ok_or([])
            grid.put(r, row.put(c, row.get(c).ok_or([]).append(n)))
          ))
          words = List.range(2).map(|n| n.to_str())
          said = words.put(0, words.get(0).ok_or("").concat("!"))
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

/// A front of a list built again from its own pieces -- its first put after
/// the rest of it, or something else put in front of that rest -- and the
/// list behind it put back is written where it lies: a step costs the front
/// it moves, not the whole list.
#[test]
fn a_front_built_again_from_its_own_pieces_is_written_where_it_lies() {
    let package = Package::new(
        "in-place-front",
        r#"
        turned : (List(Nat), Nat) -> List(Nat)
        turned(list, k) -> list.take(k) is (
          [first, *rest] then rest.append(first).concat(list.drop(k))
          [] then list
        )

        replaced : (List(Nat), Nat, Nat) -> List(Nat)
        replaced(list, k, x) -> list.take(k) is (
          [_, *rest] then [x, *rest].concat(list.drop(k))
          [] then list
        )

        steps : (List(Nat), Nat) -> List(Nat)
        steps(list, 0) -> list
        steps(list, Succ(left)) -> steps(replaced(turned(list, left % 5 + 2), left % 3 + 1, left), left)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          out = steps(List.range(4000), input.stdin.len())
          "${out.len()} ${out.fold(0, |sum, n| sum + n)} ${out.take(6)}"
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

/// `reset` as the program below writes it: each step puts the first
/// `left % 5` numbers counted from `left` before what follows as many.
fn reset(mut out: Vec<u64>, steps: u64) -> Vec<u64> {
    for left in (0..steps).rev() {
        let k = left % 5;
        let rest = out
            .get(usize::try_from(k).unwrap()..)
            .unwrap_or_default()
            .to_vec();
        out = (0..k).map(|i| i + left).chain(rest).collect();
    }
    out
}

/// A list as Faun shows it.
fn format_list(list: &[u64]) -> String {
    let shown: Vec<String> = list.iter().map(u64::to_string).collect();
    format!("[{}]", shown.join(", "))
}

/// Whether `package` writes a front over its list on wide targets alone.
fn assert_written_over(package: &Package) {
    let platform = faun_driver::platform(&X86_64Linux);
    let barb = faun_frontend::lower_to_barb(&package.entry(), &platform).unwrap();
    let written = |routines| {
        faun_core::lower_to_machine_ir(&faun_core::optimize(barb.clone(), &routines), &routines)
            .unwrap()
            .render()
    };
    for routines in [X86_64Linux.routines(), Wasm32Wasi.routines()] {
        assert!(written(routines).contains(".place"));
    }
    assert!(!written(Mos6502Sim65.routines()).contains(".place"));
}

/// A front a walk counts out, as `List.range(k).map(f)` does, joined to the
/// list behind as many of its elements is written over that list, by a
/// walk replacing them, on a target of 32 bits or more, where before the
/// front was built and what follows it copied after. Where the list is
/// shorter than the front, the front is all there is, and a list something
/// else still holds is as it was. A 16-bit target, short of room, builds
/// the front.
#[test]
fn a_front_counted_out_over_a_list_is_written_where_it_lies() {
    let package = Package::new(
        "in-place-counted-front",
        r#"
        reset : (List(Nat), Nat) -> List(Nat)
        reset(list, 0) -> list
        reset(list, Succ(left)) -> (
          k = left % 5
          reset(List.range(k).map(|i| i + left).concat(list.drop(k)), left)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          steps = input.stdin.len()
          out = reset(List.repeat(7, 4000), steps)
          kept = List.range(6)
          "${out.len()} ${out.take(6)} ${reset([1, 2], steps)} ${kept} ${reset(kept, steps)}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    for steps in [100, 200] {
        let out = reset(vec![7; 4000], steps);
        let kept: Vec<u64> = (0..6).collect();
        let short = reset(vec![1, 2], steps);
        let over = reset(kept.clone(), steps);
        let expected = format!(
            "{} {} {} {} {}",
            out.len(),
            format_list(&out[..6]),
            format_list(&short),
            format_list(&kept),
            format_list(&over)
        );
        assert_eq!(
            measure_fuel(&package, usize::try_from(steps).unwrap()).printed,
            expected
        );
    }
    assert_written_over(&package);
}
