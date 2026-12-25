//! Checks that the standard containers, and the hashing that keys them,
//! return what Ori's do. Each package is lowered for x86-64 and run on the
//! reference interpreter. These cases live here, not in the standard
//! library's own expectations that every target runs, because the larger
//! ones exceed what folding may spend and the unfolded code outgrows the
//! 6502's 64 KiB.

use crate::support;
use crate::support::{Checked, Package};

#[test]
fn values_hash_their_parts() {
    let package = Package::new(
        "each-value-feeds-a-hasher-its-parts",
        r#"# What each value feeds a hasher, as the words and byte strings it wrote.
         Trace : List(Nat).(
           write_u64 : (Trace, U64) -> Trace
           write_u64(Trace(seen), word) -> Trace(seen.append(word.to_nat()))

           write_bytes : (Trace, List(U8)) -> Trace
           write_bytes(Trace(seen), bytes) ->
             Trace(seen.append(bytes.size()).concat(bytes.map(|byte| byte.to_nat())))
         )

         traced : Trace -> List(Nat)
         traced(Trace(seen)) -> seen

         fed(value) -> traced(value.hash_into(Trace([])))

         expect fed(7) == [7]
         expect fed(18446744073709551614) == [18446744073709551614]
         expect fed(18446744073709551615) == [18446744073709551615, 18446744073709551615, 0]
         expect fed(18446744073709551616) == [18446744073709551615, 0, 1]
         expect fed(-3) == [1, 3]
         expect fed(-18446744073709551616) == [1, 18446744073709551615, 0, 1]
         expect fed(True) == [1]
         expect fed("hi") == [2, 104, 105]
         expect fed([4, 5]) == [2, 4, 5]
         expect fed((1, "a")) == [1, 1, 97]
         expect fed({x: 2, y: [3]}) == fed({y: [3], x: 2}) & fed({x: 2, y: [3]}).size() == 3
         expect fed(((1, 2), [(3, True)])) == [1, 2, 1, 3, 1]

         # A tag feeds the 64-bit FNV-1a hash of its name, whatever its row.
         only : [B] -> [B]
         only(tag) -> tag

         among : [A(Nat), B, C(Str, Nat)] -> [A(Nat), B, C(Str, Nat)]
         among(tag) -> tag

         expect fed(only(B)) == [0xaf63ff4c86022805]
         expect fed(among(B)) == fed(only(B))
         expect fed(among(A(7))) == [0xaf63fc4c860222ec, 7]
         expect fed(among(C("a", 2))) == [0xaf63fe4c86022652, 1, 97, 2]"#,
    );
    assert_eq!(
        support::test_file(&package.entry()),
        Checked::all_passed(16)
    );
}

#[test]
fn sorted_keep_key_order() {
    let package = Package::new(
        "sorted-containers-keep-their-keys-in-order",
        r#"built : SortedMap(Nat, Str)
         built = SortedMap.of_list([(5, "five"), (1, "one"), (9, "nine"), (3, "three"), (7, "seven"), (1, "uno")])

         expect built.size() == 5
         expect built.keys() == [1, 3, 5, 7, 9]
         expect built.get(1) == Ok("uno")
         expect built.get(4).is_error()
         expect built.remove(5).keys() == [1, 3, 7, 9]
         expect built.remove(4).size() == 5
         expect built.fold(0, |total, key, _| total + key) == 25
         expect List.range(200).fold(SortedMap.empty, |map, n| map.insert(n * 7 % 200, n)).size() == 200
         expect List.range(100).fold(SortedMap.empty, |map, n| map.insert(n, n)).remove(50).remove(3).keys().size() == 98
         expect SortedMap.of_list([((1, 2), "a"), ((0, 5), "b")]).keys() == [(0, 5), (1, 2)]
         expect SortedSet.of_list([1, 2, 3]).intersection(SortedSet.of_list([2, 3, 4])).to_list() == [2, 3]
         expect SortedSet.of_list([1, 2, 3]).difference(SortedSet.of_list([2])).to_list() == [1, 3]
         expect SortedSet.of_list(["b", "a", "c"]).contains("a")
         expect SortedSet.of_list([3, 1, 2, 3, 1]).to_list() == [1, 2, 3]
         expect SortedSet.of_list([1, 2, 3]).union(SortedSet.of_list([3, 4])).to_list() == [1, 2, 3, 4]"#,
    );
    assert_eq!(
        support::test_file(&package.entry()),
        Checked::all_passed(15)
    );
}

/// Changes a map and a sorted list at random, and compares them.
const CHANGES: &str = r"# Keys with one id are equal, whatever their mark.
         Key : {id: Nat, mark: Nat}.(
           compare : (Key, Key) -> Order
           compare(Key({id: a, *}), Key({id: b, *})) -> a.compare(b)

           fields : Key -> (Nat, Nat)
           fields(Key({id, mark})) -> (id, mark)
         )

         Entries = List((Key, List(Nat)))
         Run = {map: SortedMap(Key, List(Nat)), entries: Entries, old: SortedMap(Key, List(Nat)), old_entries: Entries, seed: U64, is_right: Bool}

         same : (Entries, Entries) -> Bool
         same(found, expected) ->
           found.map(|(key, value)| (key.fields(), value)) == expected.map(|(key, value)| (key.fields(), value))

         found : (Entries, Key) -> Result(List(Nat), [Missing])
         found(entries, key) -> entries.find(|(other, _)| other == key).map(|(_, value)| value)

         removed : (Entries, Key) -> Entries
         removed(entries, key) -> entries.drop_if(|(other, _)| other == key)

         set : (Entries, Key, List(Nat)) -> Entries
         set(entries, key, value) -> entries.keep_if(|(other, _)| other < key)
           .append((key, value))
           .concat(entries.keep_if(|(other, _)| other > key))

         updated : (Entries, Key, Nat) -> Entries
         updated(entries, key, value)
           if found(entries, key) is Ok(old) then set(entries, key, old.append(value))
           else entries

         # One of 16 choices, of which the first `inserts` insert.
         changed : (Run, Nat, Nat, Key) -> Run
         changed(run, inserts, choice, key)
           if choice < inserts then {map: run.map.insert(key, [choice]), entries: set(run.entries, key, [choice]), *run}
           if choice == 13 then {map: run.map.update(key, .append(1)), entries: updated(run.entries, key, 1), *run}
           if choice == 14 then {
             map: run.map.update_or(key, [2], .append(3)),
             entries: set(run.entries, key, found(run.entries, key).ok_or([2]).append(3)),
             *run
           }
           else {map: run.map.remove(key), entries: removed(run.entries, key), *run}

         agrees : (Run, Key, Key) -> Bool
         agrees({map, entries, old, old_entries, *}, low, high) ->
           same(map.to_list(), entries)
             & same(old.to_list(), old_entries)
             & map.size() == entries.size()
             & map.get(low) == found(entries, low)
             & map.first().map(|(key, _)| key.fields()) == entries.first().map(|(key, _)| key.fields())
             & same(map.range_from(low), entries.keep_if(|(key, _)| key >= low))
             & same(map.range(low, high), entries.keep_if(|(key, _)| key >= low & key < high))
             & map.fold(0, |sum, key, _| (sum * 7 + key.id) % 1009) == entries.fold(0, |sum, (key, _)| (sum * 7 + key.id) % 1009)

         step : (Run, Nat, Nat) -> Run
         step(run, inserts, at) -> (
           seed = run.seed * 6364136223846793005 + 1442695040888963407
           drawn = (seed >> 33).to_nat()
           run = changed({seed, *run}, inserts, drawn % 16, Key({id: drawn / 16 % 400, mark: at}))
           run = if at % 100 == 50 then {old: run.map, old_entries: run.entries, *run} else run
           low = Key({id: drawn / 8192 % 400, mark: 0})
           high = Key({id: drawn / 65536 % 400, mark: 0})
           {is_right: run.is_right & (at % 20 != 0 | agrees(run, low, high)), *run}
         )

         ran : Run
         ran = [12, 5, 0].fold(
           {map: SortedMap.empty, entries: [], old: SortedMap.empty, old_entries: [], seed: 1, is_right: True},
           |run, inserts| List.range(600).fold(run, |last, at| step(last, inserts, at)),
         )

         expect ran.is_right";

/// A map with several levels of nodes grows, shrinks and empties by random
/// changes, compared with those of a sorted list, while an older version is
/// kept.
#[test]
fn sorted_map_changes_like_a_sorted_list() {
    let package = Package::new("sorted-map-changes-like-a-sorted-list", CHANGES);
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
}

#[test]
fn hashed_keep_insertion_order() {
    let package = Package::new(
        "hashed-containers-keep-insertion-order",
        r#"counts : Map(Str, Nat)
         counts = Map.of_list([("b", 2), ("a", 1), ("c", 3)])

         expect counts.get("a") == Ok(1)
         expect counts.get("z") == Error(Missing)
         expect counts.get("z").ok_or(0) == 0
         expect counts.size() == 3 & !counts.is_empty() & Map.empty.is_empty()
         expect counts.keys() == ["b", "a", "c"]
         expect counts.insert("a", 10).to_list() == [("b", 2), ("a", 10), ("c", 3)]
         expect counts.remove("a").keys() == ["b", "c"] & counts.remove("a").size() == 2
         expect counts.remove("q") == counts
         expect counts.update("c", |n| n * 2).get("c") == Ok(6)
         expect counts.map_values(|n| n + 1).values() == [3, 2, 4]
         expect counts.fold(0, |total, _, n| total + n) == 6
         expect counts == Map.of_list([("c", 3), ("a", 1), ("b", 2)])
         expect counts != counts.insert("a", 5)
         expect Map.of_list(List.range(100).map(|n| (n, n * n))).get(77) == Ok(5929)
         expect Map.of_list(List.range(100).map(|n| (n, n))).size() == 100
         expect Map.of_list([((1, "x"), True)]).contains((1, "x"))
         expect Map.of_list([({a: 1, b: [2]}, 7)]).get({b: [2], a: 1}) == Ok(7)
         expect Map.of_list(List.range(40).map(|n| (n, n))).remove(3).remove(20).insert(3, 9).keys().size() == 39

         expect Map.grouped([1, 2, 3, 4, 5, 6], |n| n % 3).to_list() == [(1, [1, 4]), (2, [2, 5]), (0, [3, 6])]
         expect Map.grouped(["ab", "c", "de", "f"], |word| word.size()).values() == [["ab", "de"], ["c", "f"]]
         expect Map.counted(["b", "a", "b"]).to_list() == [("b", 2), ("a", 1)]

         letters : Set(Str)
         letters = Set.of_list(["x", "y", "x", "z"])

         expect letters.to_list() == ["x", "y", "z"]
         expect letters.contains("y") & !letters.contains("w")
         expect letters.union(Set.of_list(["w"])).size() == 4
         expect letters.intersection(Set.of_list(["z", "x", "q"])).to_list() == ["x", "z"]
         expect letters.difference(Set.of_list(["x"])).to_list() == ["y", "z"]
         expect letters == Set.of_list(["z", "y", "x"])"#,
    );
    assert_eq!(
        support::test_file(&package.entry()),
        Checked::all_passed(27)
    );
}

#[test]
fn counts_repeated_keys_across_index_growth() {
    let package = Package::new(
        "counts-repeated-keys",
        "expect (
           keys = List.range(100)
           counts = Map.counted(keys.concat(keys))
           keys.all(|key| counts.get(key) == Ok(2))
         )",
    );
    assert_eq!(support::test_file(&package.entry()), Checked::all_passed(1));
}
