//! Tests that a map or set returned as a type with more tags still finds its
//! keys. Widening converts each key but keeps the index, so a tag must have the
//! same hash in both types.
//!
//! Each `wide` takes an existing value. If it built the value itself, the
//! compiler could build it with the wider type.

use crate::support::{MACHINES, Package, Ran, faun};

/// The machines with room for the larger programs. A map used in many places
/// compiles to more code than the 6502's 64 KiB.
const ROOMY: [&str; 2] = ["x86_64-linux", "wasm32-wasi"];

const SMALL: &str = r#"
        wide : Map([Beta, Delta], Nat) -> Map([Alpha, Beta, Delta], Nat)
        wide(map) -> map

        main!(host) -> (
          n = host.args!().size()
          map = wide(Map.of_list([(Beta, n), (Delta, n + 1)])).insert(Alpha, 5).remove(Beta)
          host.println!("${[Alpha, Beta, Delta].map(|tag| map.get(tag).ok_or(0))}")
          host.exit!(0)
        )
        "#;

const SMALL_PRINTS: &str = "[5, 0, 2]\n";

/// `Beta` and `Delta` have different positions in the wider row. The map has
/// enough keys that its index has grown.
const MAP: &str = r#"
        Narrow = [Beta, Delta(Nat)]
        Wide = [Alpha, Beta, Charlie, Delta(Nat)]

        wide : Map(Narrow, Nat) -> Map(Wide, Nat)
        wide(map) -> map

        found : (Map(Wide, Nat), Nat) -> List(Nat)
        found(map, last) -> [Alpha, Beta, Charlie, Delta(3), Delta(4), Delta(5), Delta(last)].map(|tag| map.get(tag).ok_or(0))

        main!(host) -> (
          n = host.args!().size()
          narrow = List.range(n + 13).fold(Map.of_list([(Beta, 100)]), |map, at| map.insert(Delta(at), at))
          map = wide(narrow.remove(Delta(3)))
          more = map.insert(Beta, 7).insert(Alpha, 8).remove(Delta(4))
          host.println!("${found(map, n + 12)} ${map.size()}")
          host.println!("${found(more, n + 12)} ${more.size()}")
          host.exit!(0)
        )
        "#;

const MAP_PRINTS: &str = "\
[0, 100, 0, 0, 4, 5, 13] 14
[8, 7, 0, 0, 0, 5, 13] 14
";

/// Widens a set whose type has one tag, and one whose type has none.
const SET: &str = r#"
        wide : Set([Remove]) -> Set([Add, Keep(Bool), Remove])
        wide(set) -> set

        from_empty : Set([]) -> Set([Add])
        from_empty(set) -> set

        main!(host) -> (
          n = host.args!().size()
          set = wide(Set.of_list(List.repeat(Remove, n + 2)))
          more = set.insert(Remove).insert(Keep(n > 9)).insert(Add)
          host.println!("${set.contains(Remove)} ${set.contains(Add)} ${more} ${more.remove(Remove)}")
          none = from_empty(Set.empty)
          host.println!("${none.contains(Add)} ${none.insert(Add).contains(Add)}")
          host.exit!(0)
        )
        "#;

const SET_PRINTS: &str = "\
True False Set.of_list([Remove, Keep(False), Add]) Set.of_list([Keep(False), Add])
False True
";

/// Uses keys of type `KEY`. `BUILT` is the expression that makes a key from a
/// number and a tag.
const PART: &str = r#"
        Cell(a) : [Vacant, Full(Nat, a)].(
          equals : (Cell(a), Cell(a)) -> Bool where Equatable(a)
          hash_into : (Cell(a), h) -> h where Hasher(h) & a.hash_into : (a, h) -> h
        )

        Key(a) = KEY

        key : (Nat, a) -> Key(a)
        key(at, tag) -> BUILT

        wide : Map(Key([Yes]), Nat) -> Map(Key([No(Nat), Yes]), Nat)
        wide(map) -> map

        found : (Map(Key([No(Nat), Yes]), Nat), Nat) -> List(Nat)
        found(map, n) -> [key(n, No(n)), key(n, No(9)), key(n, Yes), key(n + 1, Yes)].map(|sought| map.get(sought).ok_or(0))

        main!(host) -> (
          n = host.args!().size()
          map = wide(Map.of_list([(key(n, Yes), 1), (key(n + 1, Yes), 2)]))
          more = map.insert(key(n, No(n)), 3).insert(key(n, Yes), 4).remove(key(n + 1, Yes))
          host.println!("${found(map, n)} ${found(more, n)}")
          host.exit!(0)
        )
        "#;

const PART_PRINTS: &str = "[0, 0, 1, 2] [3, 0, 4, 0]\n";

const KEYS: [(&str, &str); 6] = [
    ("(Nat, a)", "(at, tag)"),
    ("{at: Nat, tag: a}", "{at, tag}"),
    ("List((Nat, a))", "[(at, tag)]"),
    ("[Bare, Inner(Nat, a)]", "Inner(at, tag)"),
    ("Cell(a)", "Full(at, tag)"),
    ("Result(Nat, (Nat, a))", "Error((at, tag))"),
];

#[test]
fn a_widened_map_finds_its_tags_on_every_target() {
    prints_on(&MACHINES, "widened-small-map", SMALL, SMALL_PRINTS);
}

#[test]
fn a_widened_map_that_has_grown_finds_its_tags() {
    prints_on(&ROOMY, "widened-map", MAP, MAP_PRINTS);
}

#[test]
fn a_widened_set_finds_its_tags() {
    prints_on(&ROOMY, "widened-set", SET, SET_PRINTS);
}

#[test]
fn a_widened_map_finds_keys_that_contain_tags() {
    for (key, built) in KEYS {
        let source = PART.replace("KEY", key).replace("BUILT", built);
        prints_on(&ROOMY, "widened-parts", &source, PART_PRINTS);
    }
}

fn prints_on(machines: &[&str], name: &str, source: &str, expected: &str) {
    let package = Package::new(name, source);
    for target in machines {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.as_str()),
            (Some(0), expected),
            "{target}: {stderr}\n{source}"
        );
    }
}
