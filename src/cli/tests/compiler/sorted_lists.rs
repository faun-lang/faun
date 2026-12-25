//! Tests the library's sort by running it. It must put the list in order, keep
//! the order of ties across its merges, and leave a list that is still held
//! elsewhere unchanged.
//!
//! It must also write its lists in place, so that twice the elements cost
//! little more than twice the work. Moving a word that is stored in the list
//! must not copy a list.

use crate::support::{
    Counted, MACHINES, Package, Ran, faun, run_counting_calls, run_counting_fuel,
};

/// Makes each element too large for a word, so that it is an allocation. The
/// sort must claim and give up each one exactly once, wherever it moves it.
const BIG: u128 = 1 << 70;
const LENGTHS: u128 = 40;
const MODULUS: u128 = 65521;

const fn key(at: u128) -> u128 {
    at * 7 % 5
}

const fn mixed(digest: u128, at: u128) -> u128 {
    (digest * 31 + (BIG + at) % 1009 + key(at)) % MODULUS
}

fn sorted(length: u128, digest: u128) -> u128 {
    let mut entries: Vec<u128> = (0..length).collect();
    entries.sort_by_key(|&at| key(at));
    entries.into_iter().fold(digest, mixed)
}

#[test]
fn sort_is_stable_and_leaves_its_argument() {
    let package = Package::new(
        "sorted-lists",
        r#"
        Entry = {key: Nat, big: Nat}

        entries : (Nat, Nat) -> List(Entry)
        entries(length, big) -> List.range(length).map(|at| {key: at * 7 % 5, big: big + at})

        mixed : (Nat, List(Entry)) -> Nat
        mixed(start, list) -> list.fold(start, |digest, entry| (digest * 31 + entry.big % 1009 + entry.key) % 65521)

        main!(host) -> (
          big = 1180591620717411303424 * host.args!().size()
          every = List.range(40).fold(0, |digest, length| mixed(digest, entries(length, big).sort_on(.key)))
          before = entries(39, big)
          after = before.sort_on(.key)
          host.println!("${every} ${mixed(0, after)} ${mixed(0, before)}")
          host.exit!(0)
        )
        "#,
    );
    let every = (0..LENGTHS).fold(0, |digest, length| sorted(length, digest));
    let before = (0..LENGTHS - 1).fold(0, mixed);
    let expected = format!("{every} {} {before}\n", sorted(LENGTHS - 1, 0));
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.as_str()),
            (Some(0), expected.as_str()),
            "{target}: {stderr}"
        );
    }
}

fn fuel_to_sort(package: &Package, length: usize) -> (String, u64) {
    let Counted {
        status,
        written,
        fuel,
    } = run_counting_fuel(&package.entry(), &vec![0; length]);
    assert_eq!(status, 0);
    (written.trim().to_owned(), fuel)
}

#[test]
fn sort_writes_its_lists_in_place() {
    let package = Package::new(
        "sorted-in-place",
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          sorted = List.range(input.stdin.size()).map(|at| at * 7919 % 1009).sort()
          "${sorted.fold(0, |digest, value| (digest * 31 + value) % 65521)}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |length: u64| {
        let mut values: Vec<u64> = (0..length).map(|at| at * 7919 % 1009).collect();
        values.sort_unstable();
        let digest = values
            .iter()
            .fold(0, |digest, value| (digest * 31 + value) % 65521);
        digest.to_string()
    };
    let (few, first) = fuel_to_sort(&package, 2000);
    let (many, second) = fuel_to_sort(&package, 4000);
    assert_eq!((few, many), (expected(2000), expected(4000)));
    // Twice the elements need one more pass. If a list were copied for each
    // element written, they would cost four times as much.
    assert!(
        second * 2 < first * 5,
        "sorting 4000 cost {second} fuel and 2000 cost {first}"
    );
}

/// A word of 3 to 7 letters, short enough to be stored in its list's buffer.
fn word(at: u64) -> Vec<u8> {
    (0..3 + at % 5)
        .map(|letter| b'a' + u8::try_from((at * 31 + letter * 17) % 26).expect("a letter"))
        .collect()
}

#[test]
fn sort_copies_no_list_to_move_a_word_stored_in_it() {
    let package = Package::new(
        "sorted-words",
        r#"
        spelled : Nat -> Str
        spelled(at) -> Str.from_ascii(List.range(3 + at % 5).map(|letter| 'a' + U8.wrap((at * 31 + letter * 17) % 26))).ok_or("")

        weight : Str -> Nat
        weight(word) -> word.size() + word.to_utf8().first().ok_or(0).to_nat()

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          sorted = List.range(input.stdin.size()).map(spelled).sort()
          "${sorted.fold(0, |digest, word| (digest * 31 + weight(word)) % 65521)}"
        )

        main!(host) -> host.run_stdin!(app)
    "#,
    );
    let expected = |length: u64| {
        let mut words: Vec<Vec<u8>> = (0..length).map(word).collect();
        words.sort();
        let digest = words.iter().fold(0, |digest, word| {
            let length = u64::try_from(word.len()).expect("a short word");
            (digest * 31 + length + u64::from(word[0])) % 65521
        });
        digest.to_string()
    };
    let blocks = |length: u32| {
        let input = vec![0; usize::try_from(length).expect("a short input")];
        let called = run_counting_calls(&package.entry(), &input);
        assert_eq!(called.status, 0);
        assert_eq!(called.written.trim(), expected(u64::from(length)));
        assert_eq!(called.calls_to("seq.own"), 0, "{called:?}");
        called.calls_to("nat.allocate")
    };
    // A word read from a list is a view of that list's buffer. Writing to the
    // list while the view is held copies the list. Each merge reads one list
    // and writes the other, so sorting more words doesn't allocate more lists.
    let (few, many) = (blocks(200), blocks(400));
    assert!(
        many <= few + 2,
        "sorting 400 words asked for {many} blocks and 200 asked for {few}"
    );
}
