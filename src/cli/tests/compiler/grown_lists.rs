//! Tests that a list of counted elements grown an element at a time keeps
//! each element's claim exactly once: a claim counted twice would leave its
//! natural allocated, and the 6502's heap would fill; one given up twice
//! would free a natural still read, and the sums would differ.

use crate::support::{Exited, MACHINES, Package, Ran, faun, run_file};

const BIG: u128 = 1 << 70;
const MODULUS: u128 = 1_000_003;
const ROUNDS: u128 = 120;
const LENGTH: u128 = 40;

/// Each element is too large to be held in a word, so it is an allocation.
fn expected(argc: u128) -> u128 {
    let mut sum = 0;
    for round in (1..=ROUNDS).rev() {
        let first = BIG * argc + round;
        let appended: u128 = (0..LENGTH).map(|at| first + at).sum();
        let pushed: u128 = (0..LENGTH).map(|at| first + 2 * at).sum();
        // A front of the appended list, grown again after its rest is dropped.
        let regrown: u128 = (0..10).map(|at| first + at).sum::<u128>() + first;
        sum = (sum + appended + pushed + regrown) % MODULUS;
    }
    sum
}

#[test]
fn grown_lists_keep_each_claim_once() {
    let package = Package::new(
        "grown-lists",
        r"
        import faun {Succ}

        appended : (Nat, Nat, List(Nat)) -> List(Nat)
        appended(0, _, built) -> built
        appended(Succ(left), next, built) -> appended(left, next + 1, built.append(next))

        pushed : (Nat, Nat, List(Nat)) -> List(Nat)
        pushed(0, _, built) -> built
        pushed(Succ(left), next, built) -> pushed(left, next + 2, [next, *built])

        total : List(Nat) -> Nat
        total(list) -> list.fold(0, |sum, each| sum + each)

        rounds : (Nat, Nat, Nat) -> Nat
        rounds(0, _, sum) -> sum
        rounds(Succ(left), big, sum) -> (
          first = big + left + 1
          grown = appended(40, first, [])
          regrown = grown.keep(10).append(first)
          rounds(left, big, (sum + total(grown) + total(pushed(40, first, [])) + total(regrown)) % 1000003)
        )

        main!(host) -> (
          args = host.args!()
          host.println!(rounds(120, 1180591620717411303424 * args.size(), 0).inspect())
          host.exit!(0)
        )
        ",
    );
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected(1).to_string().as_str()),
            "{target}: {stderr}"
        );
    }
}

const STRINGS: &str = r#"
    import faun {Succ}

    word : Nat -> Str
    word(at) -> "w${at % 97}"

    appended : (Nat, Nat, List(Str)) -> List(Str)
    appended(0, _, words) -> words
    appended(Succ(left), at, words) -> appended(left, at + 1, words.append(word(at)))

    pushed : (Nat, Nat, List(Str)) -> List(Str)
    pushed(0, _, words) -> words
    pushed(Succ(left), at, words) -> pushed(left, at + 3, [word(at), *words])

    weight : List(Str) -> Nat
    weight(words) -> words.fold(0, |sum, each| (sum * 31 + each.size() + each.to_utf8().first().ok_or(0).to_nat()) % 1000003)

    rounds : (Nat, Nat) -> Nat
    rounds(0, sum) -> sum
    rounds(Succ(left), sum) -> (
      grown = appended(40, left, [])
      fronted = pushed(40, left, [])
      joined = fronted.concat(grown)
      known = ["a", "bb", "ccc"].concat(grown).concat(["dddd"])
      turned = joined.reverse()
      changed = grown.set(3, word(left + 5))
      regrown = grown.keep(10).append("x")
      rounds(left, (sum + weight(joined) + weight(known) + weight(turned) + weight(changed) + weight(regrown)) % 1000003)
    )

    main!(host) -> (
      args = host.args!()
      host.println!(rounds(120 + args.size(), 0).inspect())
      host.exit!(0)
    )
"#;

/// A list of strings holds a claim to each string's buffer, and a string's
/// own buffer holds none, so the two have different headers. Each is grown
/// at either end, joined, joined to a list in the image, turned round,
/// written over and cut, and every target prints what the interpreter does.
#[test]
fn lists_of_strings_keep_each_claim_once() {
    let package = Package::new("grown-strings", STRINGS);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!((status, expected.trim()), (0, "13212"));
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout),
            (Some(0), expected.clone()),
            "{target}: {stderr}"
        );
    }
}

/// Two loops append to one list, which each is handed while the other and
/// `main!` still hold it, and which has room after it: each must copy it
/// before writing, and every target prints what the interpreter does.
#[test]
fn list_shared_on_entry_to_an_appending_loop_is_copied() {
    let package = Package::new(
        "shared-appended",
        r#"
        grown : (List(U32), U32) -> List(U32)
        grown(list, value) ->
          if value > 100000 then list else grown(list.append(value), value * 3 + 1)

        main!(host) -> (
          args = host.args!()
          base = List.repeat(U32.wrap(args.size()), 5).append(7)
          first = grown(base, 1)
          second = grown(base, 2)
          sums = [base.sum(), first.sum(), second.sum(), U32.wrap(first.size() + second.size())]
          host.println!(sums.map(|sum| sum.inspect()).join(" "))
          host.exit!(0)
        )
        "#,
    );
    assert_targets_agree(&package);
}

/// Lists with room before them, each pushed onto by a loop and by a
/// recursion that is no loop, while something else holds it: a caller, a
/// function made with it, or another list on one path only. Each must be
/// copied, and the lists that nothing else holds stay right without a test.
#[test]
fn list_shared_with_a_pushing_recursion_is_copied() {
    let package = Package::new(
        "shared-pushed",
        r#"
        pushed : (U32, List(U32)) -> List(U32)
        pushed(value, list) -> if value > 100000 then list else pushed(value * 3 + 1, [value, *list])

        dealt : (Nat, List(U32), List(U32)) -> (List(U32), List(U32))
        dealt(0, from, to) -> (to, from)
        dealt(left, from, to) -> (
          (from, to) = dealt(left - 1, from, to)
          from is [first, *rest] else return ([1, *to], from)
          dealt(left - 1, rest, [first + 1, *to])
        )

        weight : List(U32) -> U32
        weight(list) -> list.fold(U32.wrap(list.size()), |sum, each| sum * 31 + each)

        main!(host) -> (
          args = host.args!()
          count = args.size()
          base = pushed(U32.wrap(count), [])
          held = [pushed(2, base), pushed(5, base), base]
          onto = |value| pushed(value, base)
          made = [onto(7), onto(11), onto(7)]
          rounds = List.range(6).map(|round| (
            fresh = pushed(U32.wrap(round), [])
            either = if round % 2 == 0 then base else fresh
            (one, two) = dealt(round, either, pushed(3, either))
            weight(one) + weight(two) + weight(pushed(4, either)) + weight(base)
          ))
          sums = [*held.map(weight), *made.map(weight), *rounds]
          host.println!(sums.map(|sum| sum.inspect()).join(" "))
          host.exit!(0)
        )
        "#,
    );
    assert_targets_agree(&package);
}

const TEXTS: &str = r#"
    import faun {Succ}

    spelled : (List(U8), Nat, Nat) -> List(U8)
    spelled(text, 0, _) -> text
    spelled(text, Succ(left), seed) -> (
      letter = 'a' + U8.wrap(seed % 26)
      spelled(if seed % 5 == 0 then text.append(' ') else text.append(letter), left, (seed * 7 + 3) % 1009)
    )

    named : (List(Str), Nat) -> List(Str)
    named(names, 0) -> names
    named(names, Succ(left)) -> named(names.append(left.inspect()), left)

    weight : List(Str) -> Nat
    weight(words) -> words.fold(0, |sum, each| (sum * 31 + each.size()) % 1000003)

    rounds : (Nat, Nat) -> Nat
    rounds(0, sum) -> sum
    rounds(Succ(left), sum) -> (
      text = Str.from_ascii(spelled([], 600 + left * 37, left)).ok_or("")
      words = text.split(" ").keep_if(|word| !word.is_empty())
      names = named([], 50 + left)
      rounds(left, (sum + weight(words) + weight(names) + text.size()) % 1000003)
    )

    main!(host) -> (
      args = host.args!()
      host.println!(rounds(20 + args.size(), 0).inspect())
      host.exit!(0)
    )
"#;

/// A text built by appends, and the list of its words, are each the last
/// block when full, so where the heap grows they are made larger where they
/// lie; a list of numbers' names is not, and is copied. Each round frees
/// them all before the next builds them longer.
#[test]
fn buffers_grown_where_they_lie_keep_the_heap_whole() {
    let package = Package::new("grown-texts", TEXTS);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!((status, expected.trim()), (0, "469833"));
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout),
            (Some(0), expected.clone()),
            "{target}: {stderr}"
        );
    }
}

/// Every target writes what the interpreter does.
#[track_caller]
fn assert_targets_agree(package: &Package) {
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout),
            (Some(0), expected.clone()),
            "{target}: {stderr}"
        );
    }
}
