//! Tests of the table `faun emit residue` prints: what each machine IR pass
//! left behind in a program, counted by kind.

mod support;

use std::collections::BTreeMap;

use support::{Package, Ran, faun};

const TOTAL: &str = r#"
    total : Nat -> Nat
    total(n) -> List.range(n).fold(0, |sum, i| if i % 3 == 0 | i % 5 == 0 then sum + i else sum)

    main!(host) -> (
      n = Nat.from_str(host.args.get(1).ok_or("1000")).ok_or(1000)
      printed = host.println!("${total(n)}")
      host.exit!(0)
    )
    "#;

/// Each pass's count of each kind, for the x86-64 Linux target.
struct Counted(Vec<(String, BTreeMap<String, usize>)>);

impl Counted {
    fn of(source: &str) -> Self {
        let package = Package::new("residue", source);
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(
            &["emit", "residue", "--target", "x86_64-linux"],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(status, Some(0), "{stderr}");
        let mut lines = stdout.lines().map(|line| line.split('\t'));
        let kinds: Vec<&str> = lines.next().expect("a header").skip(1).collect();
        let rows = lines
            .map(|mut cells| {
                let pass = cells.next().expect("a pass").to_owned();
                let counts = kinds
                    .iter()
                    .zip(cells)
                    .map(|(kind, count)| ((*kind).to_owned(), count.parse().expect("a count")))
                    .collect();
                (pass, counts)
            })
            .collect();
        Self(rows)
    }

    fn after(&self, pass: &str, kind: &str) -> usize {
        let (_, counts) = self
            .0
            .iter()
            .find(|(name, _)| name == pass)
            .unwrap_or_else(|| panic!("no pass named {pass}"));
        counts[kind]
    }
}

#[test]
fn counts_after_every_pass() {
    let counted = Counted::of(TOTAL);
    let passes: Vec<&str> = counted.0.iter().map(|(pass, _)| pass.as_str()).collect();
    assert_eq!(passes.first(), Some(&"lower"));
    assert_eq!(passes.last(), Some(&"rotate"));
    assert_eq!(passes.len(), 22);
    assert!(counted.after("lower", "instructions") > 0);
}

#[test]
fn pruning_leaves_no_unused_value() {
    let counted = Counted::of(TOTAL);
    assert!(counted.after("lower", "unused-values") > 0);
    assert_eq!(counted.after("prune", "unused-values"), 0);
    assert_eq!(counted.after("final-prune", "unused-values"), 0);
}

const SQUARES: &str = r#"
    import std {Succ}

    squares : Nat -> Nat
    squares(0) -> 0
    squares(Succ(left)) -> left * left + squares(left)

    main!(host) -> (
      n = Nat.from_str(host.args.get(1).ok_or("1000")).ok_or(1000)
      printed = host.println!("${squares(n)}")
      host.exit!(0)
    )
    "#;

const WORDS: &str = r#"
    longest : List(Str) -> Nat
    longest(words) -> words.fold(0, |most, word| if word.len() > most then word.len() else most)

    main!(host) -> (
      printed = host.println!("${longest(host.args)}")
      host.exit!(0)
    )
    "#;

/// What a target is given holds few values nothing reads, each a
/// conversion a later conversion read past once pruning had run. A count
/// above these is a pass that began leaving its work behind.
#[test]
fn target_is_given_pinned_unused_values() {
    for (name, source, unused) in [
        ("total", TOTAL, 0),
        ("squares", SQUARES, 0),
        ("words", WORDS, 0),
    ] {
        let counted = Counted::of(source);
        assert_eq!(counted.after("final-prune", "unused-values"), 0, "{name}");
        assert_eq!(counted.after("rotate", "unused-values"), unused, "{name}");
    }
}

#[test]
fn accumulating_leaves_no_unused_value() {
    // The sum's base answer is nothing to add, so the loop that carries the
    // total does not compute it.
    let counted = Counted::of(SQUARES);
    assert_eq!(counted.after("accumulate", "unused-values"), 0);
}
