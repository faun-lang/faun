//! Tests that a value returned by a call is written once, into its final place.
//! A record or a tagged value is returned as its fields.
//!
//! One that is appended to a list is stored directly in the list's slot, with
//! no temporary.
//!
//! Each test uses `StepCost` to measure what 100 more steps of a small program
//! cost. The called function also calls itself outside tail position, to a
//! depth the compiler doesn't know, so it can't be inlined. Each test checks
//! that it was called.
//!
//! A test named `gap_` uses `assert_gap` to record an optimization that the
//! compiler lacks.

use crate::support::emitted::{Emitted, Pattern, Stage, bounded};
use crate::support::step_cost::{STEPS, StepCost};

/// An entry takes 9 bytes in a list. `parse` calls itself twice and builds its
/// entry from the two results.
const ENTRY: &str = "
    Entry = {id: U32, score: U32, flags: U8}

    parse : (U32, Nat) -> Entry
    parse(at, 0) -> {id: at, score: at * 7, flags: U8.wrap(at)}
    parse(at, depth) -> (
      low = parse(at * 3 + 1, depth - 1)
      high = parse(at * 5 + 2, depth - 1)
      {id: low.id + high.id, score: low.score.max(high.score), flags: low.flags + high.flags}
    )

    score : (List(Entry), Nat) -> U32
    score(items, at) ->
      if items.get(at) is Ok(entry) then entry.score + entry.id + U32.wrap(entry.flags) else 0

    app : {stdin: List(U8), *} -> Str
    app(input) -> (
      items = entries([], input.stdin.size())
      \"${score(items, items.size() / 3)} ${score(items, items.size() / 2)} ${score(items, 7)}\"
    )
";

/// A parsed entry takes 10 bytes in a list: a tag, then the entry. `try_parse`
/// calls itself twice and builds its entry from the two results.
const PARSED: &str = "
    Entry = {id: U32, score: U32, flags: U8}

    Parsed = Result(Entry, [Blank, Long(U32)])

    try_parse : (U32, Nat) -> Parsed
    try_parse(at, 0) ->
      if at % 7 == 0 then Error(Blank)
      if at % 11 == 0 then Error(Long(at))
      else Ok({id: at, score: at * 7, flags: U8.wrap(at)})
    try_parse(at, depth) -> try_parse(at * 3 + 1, depth - 1) is (
      Ok(low) then try_parse(at * 5 + 2, depth - 1) is (
        Ok(high) then Ok({
          id: low.id + high.id,
          score: low.score.max(high.score),
          flags: low.flags + high.flags,
        })
        Error(reason) then Error(reason)
      )
      Error(_) then try_parse(at + 1, depth - 1)
    )
";

fn assert_stored_once(cost: &StepCost, element_bytes: u64) {
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert!(
        (element_bytes * STEPS..(element_bytes + 1) * STEPS).contains(&cost.stored_bytes()),
        "{cost:?}"
    );
}

#[test]
fn record_from_a_call_is_stored_once_in_its_slot() {
    let cost = StepCost::of(&format!(
        "{ENTRY}
        entries : (List(Entry), Nat) -> List(Entry)
        entries(items, 0) -> items
        entries(items, left) -> entries(items.append(parse(U32.wrap(left), 1 + left / 4096)), left - 1)
        "
    ));
    assert_eq!(cost.printed(), "5830 4352 8327");
    // The two recursive calls in `parse` are inlined into it.
    assert_eq!(cost.calls_to("parse"), STEPS, "{cost:?}");
    assert_stored_once(&cost, 9);
}

#[test]
fn record_from_three_calls_deep_is_stored_once_in_its_slot() {
    let cost = StepCost::of(&format!(
        "{ENTRY}
        checked : (U32, Nat) -> Entry
        checked(at, 0) -> parse(at, 1 + U32.to_nat(at) / 4194304)
        checked(at, depth) -> (
          low = checked(at + 1, depth - 1)
          high = checked(at + 2, depth - 1)
          {{id: low.id.max(high.id), score: low.score + high.score, flags: high.flags}}
        )

        read : (U32, Nat) -> Entry
        read(at, 0) -> checked(at, 1 + U32.to_nat(at) / 4194304)
        read(at, depth) -> (
          low = read(at * 2, depth - 1)
          high = read(at * 2 + 1, depth - 1)
          {{id: low.id + high.id, score: high.score, flags: low.flags}}
        )

        entries : (List(Entry), Nat) -> List(Entry)
        entries(items, 0) -> items
        entries(items, left) -> entries(items.append(read(U32.wrap(left), 1 + left / 4096)), left - 1)
        "
    ));
    assert_eq!(cost.printed(), "23412 17532 33480");
    for callee in ["read", "checked", "parse"] {
        assert!(cost.calls_to(callee) >= STEPS, "{callee}: {cost:?}");
    }
    assert_stored_once(&cost, 9);
}

#[test]
fn tagged_result_matched_by_its_caller_uses_no_memory() {
    let cost = StepCost::of(&format!(
        "{PARSED}
        walk : (Nat, U32) -> U32
        walk(0, sum) -> sum
        walk(left, sum) -> try_parse(U32.wrap(left), 1) is (
          Ok(entry) then walk(left - 1, sum * 3 + entry.id + entry.score + U32.wrap(entry.flags))
          Error(Blank) then walk(left - 1, sum + 1)
          Error(Long(by)) then walk(left - 1, sum + by)
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> walk(input.stdin.size(), 0).inspect()
        "
    ));
    assert_eq!(cost.printed(), "735094295");
    assert!(cost.calls_to("try_parse") >= STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.stored_bytes(), 0, "{cost:?}");
}

/// Each step allocates one buffer, for the row's list. The `Ok` around the row
/// needs no cell.
#[test]
fn tagged_result_containing_a_list_is_not_allocated() {
    let cost = StepCost::of(
        "
        Row = {id: U32, cells: List(U8)}

        try_row : (U32, Nat) -> Result(Row, [Blank, Long(U32)])
        try_row(at, 0) ->
          if at % 7 == 0 then Error(Blank)
          if at % 11 == 0 then Error(Long(at))
          else Ok({id: at, cells: [U8.wrap(at), U8.wrap(at * 3), U8.wrap(at * 5), U8.wrap(at * 7)]})
        try_row(at, depth) -> try_row(at * 3 + 1, depth - 1) is (
          Ok(row) then Ok({id: row.id + at, *row})
          Error(_) then try_row(at + 1, depth - 1)
        )

        walk : (Nat, U32) -> U32
        walk(0, sum) -> sum
        walk(left, sum) -> try_row(U32.wrap(left), 2) is (
          Ok(row) then walk(left - 1, sum * 3 + row.id + U32.wrap(row.cells.get(left % 4).ok_or(0)))
          Error(Blank) then walk(left - 1, sum + 1)
          Error(Long(by)) then walk(left - 1, sum + by)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk(input.stdin.size(), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "2158002172");
    assert!(cost.calls_to("try_row") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("seq.grow"), 0, "{cost:?}");
    assert_eq!(cost.allocations(), STEPS, "{cost:?}");
}

/// `Halves` is a record of two lists. The tests return one from recursive
/// calls: `halves` returns the record itself, and `try_halves` wraps it in
/// `Ok`.
const HALVES: &str = "
    Halves = {id: U32, evens: List(U8), odds: List(U8)}

    pair : U32 -> Halves
    pair(at) -> {id: at, evens: [U8.wrap(at), U8.wrap(at * 3)], odds: [U8.wrap(at * 5), U8.wrap(at * 7)]}

    weight : (Halves, Nat) -> U32
    weight(each, at) ->
      each.id + U32.wrap(each.evens.get(at % 2).ok_or(0)) + U32.wrap(each.odds.get(at % 2).ok_or(0))
";

/// `Ok` of the halves is eight machine values, counting its tag. That is few
/// enough to return without a cell.
#[test]
fn tagged_result_containing_two_lists_is_not_allocated() {
    let cost = StepCost::of(&format!(
        "{HALVES}
        try_halves : (U32, Nat) -> Result(Halves, [Blank, Long(U32)])
        try_halves(at, 0) ->
          if at % 7 == 0 then Error(Blank)
          if at % 11 == 0 then Error(Long(at))
          else Ok(pair(at))
        try_halves(at, depth) -> try_halves(at * 3 + 1, depth - 1) is (
          Ok(halves) then Ok({{id: halves.id + at, *halves}})
          Error(_) then try_halves(at + 1, depth - 1)
        )

        walk : (Nat, U32) -> U32
        walk(0, sum) -> sum
        walk(left, sum) -> try_halves(U32.wrap(left), 2) is (
          Ok(halves) then walk(left - 1, sum * 3 + weight(halves, left))
          Error(Blank) then walk(left - 1, sum + 1)
          Error(Long(by)) then walk(left - 1, sum + by)
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> walk(input.stdin.size(), 0).inspect()
        "
    ));
    assert_eq!(cost.printed(), "1019243120");
    assert!(cost.calls_to("try_halves") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.allocate"), 0, "{cost:?}");
}

/// Each step allocates two buffers, one for each list in the record. They are
/// built two calls down, and the list stores only their handles.
#[test]
fn two_lists_in_a_record_from_a_call_are_built_once() {
    let cost = StepCost::of(&format!(
        "{HALVES}
        halves : (U32, Nat) -> Halves
        halves(at, 0) -> pair(at)
        halves(at, depth) -> (
          inner = halves(at * 3 + 1, depth - 1)
          {{id: inner.id + at, *inner}}
        )

        roll : (List(Halves), Nat) -> List(Halves)
        roll(items, 0) -> items
        roll(items, left) -> roll(items.append(halves(U32.wrap(left), 2)), left - 1)

        weigh : (List(Halves), Nat) -> U32
        weigh(items, at) -> if items.get(at) is Ok(each) then weight(each, at) else 0

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          items = roll([], input.stdin.size())
          \"${{weigh(items, items.size() / 3)}} ${{weigh(items, items.size() / 2)}} ${{weigh(items, 7)}}\"
        )
        "
    ));
    assert_eq!(cost.printed(), "2095 1609 2772");
    assert_eq!(cost.calls_to("halves"), 3 * STEPS, "{cost:?}");
    let grown_list = 1;
    assert_eq!(cost.calls_to("seq.grow"), grown_list, "{cost:?}");
    assert_eq!(
        cost.calls_to("nat.allocate"),
        2 * STEPS + grown_list,
        "{cost:?}"
    );
    assert_eq!(
        cost.calls_to("seq.own") + cost.calls_to("seq.copy"),
        0,
        "{cost:?}"
    );
}

#[test]
fn tagged_result_from_a_call_is_stored_once_in_its_slot() {
    // The printed numbers have the same width in both runs, so the difference
    // in stores counts only the added slots.
    let cost = StepCost::of(&format!(
        "{PARSED}
        results : (List(Parsed), Nat) -> List(Parsed)
        results(items, 0) -> items
        results(items, left) -> results(items.append(try_parse(U32.wrap(left), 1)), left - 1)

        weigh : (List(Parsed), Nat) -> U32
        weigh(items, at) -> items.get(at) is (
          Ok(Ok(entry)) then entry.id + entry.score + U32.wrap(entry.flags)
          Ok(Error(Long(by))) then by
          _ then 1
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          items = results([], input.stdin.size())
          \"${{100000 + weigh(items, items.size() / 3)}} ${{100000 + weigh(items, items.size() / 2)}} ${{100000 + weigh(items, 7)}}\"
        )
        "
    ));
    assert_eq!(cost.printed(), "100001 100909 108327");
    assert!(cost.calls_to("try_parse") >= STEPS, "{cost:?}");
    assert_stored_once(&cost, 10);
}

/// Each step allocates one buffer, for the name. It is built two calls down,
/// and the list stores only its handle. The buffer must not be copied or built
/// again.
#[test]
fn list_in_a_record_from_a_call_is_built_once() {
    let cost = StepCost::of(
        "
        Named = {id: U32, name: List(U8)}

        named : (U32, Nat) -> Named
        named(at, 0) -> {id: at, name: [U8.wrap(at), U8.wrap(at * 3), U8.wrap(at * 5), U8.wrap(at * 7)]}
        named(at, depth) -> (
          inner = named(at * 3 + 1, depth - 1)
          {id: inner.id + at, *inner}
        )

        roll : (List(Named), Nat) -> List(Named)
        roll(items, 0) -> items
        roll(items, left) -> roll(items.append(named(U32.wrap(left), 2)), left - 1)

        weigh : (List(Named), Nat) -> U32
        weigh(items, at) ->
          if items.get(at) is Ok(each) then each.id + U32.wrap(each.name.get(at % 4).ok_or(0)) else 0

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          items = roll([], input.stdin.size())
          \"${weigh(items, items.size() / 3)} ${weigh(items, items.size() / 2)} ${weigh(items, 7)}\"
        )
        ",
    );
    assert_eq!(cost.printed(), "1909 1441 2669");
    assert_eq!(cost.calls_to("named"), 3 * STEPS, "{cost:?}");
    let grown_list = 1;
    assert_eq!(cost.calls_to("seq.grow"), grown_list, "{cost:?}");
    assert_eq!(
        cost.calls_to("nat.allocate"),
        STEPS + grown_list,
        "{cost:?}"
    );
    assert_eq!(
        cost.calls_to("seq.own") + cost.calls_to("seq.copy"),
        0,
        "{cost:?}"
    );
}

#[test]
fn recursion_returning_a_record_uses_no_memory() {
    let cost = StepCost::of(
        "
        Span = {least: U32, most: U32, count: U32}

        span : (U32, Nat) -> Span
        span(key, 0) -> {least: key, most: key, count: 1}
        span(key, depth) -> (
          below = span(key * 3 + 1, depth - 1)
          above = span(key * 5 + 2, depth - 1)
          {
            least: below.least.min(key).min(above.least),
            most: below.most.max(key).max(above.most),
            count: below.count + above.count + 1,
          }
        )

        walk : (Nat, U32) -> U32
        walk(0, sum) -> sum
        walk(left, sum) -> (
          found = span(U32.wrap(left), 3)
          walk(left - 1, sum * 3 + found.least + found.most + found.count)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk(input.stdin.size(), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "2902608024");
    // The recursive calls, two levels deep, are inlined into `span`.
    assert_eq!(cost.calls_to("span"), STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert!(cost.stored_bytes() < STEPS, "{cost:?}");
}

/// `find` calls itself twice and joins the results. It returns one of three
/// constructors.
const FOUND: &str = "
    Found : [Missing, Low(U32), Pair(U32, U32)]

    join : (Found, Found) -> Found
    join(Missing, other) -> other
    join(other, Missing) -> other
    join(Low(a), Low(b)) -> Pair(a.min(b), a.max(b))
    join(Low(a), Pair(b, c)) -> Pair(a.min(b), c)
    join(Pair(a, b), Low(c)) -> Pair(a.min(c), b)
    join(Pair(a, b), Pair(c, d)) -> Pair(a.min(c), b.max(d))

    find : (U32, Nat) -> Found
    find(key, 0) -> if key % 3 == 0 then Missing else Low(key)
    find(key, depth) -> join(find(key * 3 + 1, depth - 1), find(key * 5 + 2, depth - 1))

    weigh : Found -> U32
    weigh(Missing) -> 1
    weigh(Low(a)) -> a
    weigh(Pair(a, b)) -> a + b
";

#[test]
fn recursion_returning_a_tagged_value_uses_no_memory() {
    let cost = StepCost::of(&format!(
        "{FOUND}
        walk : (Nat, U32) -> U32
        walk(0, sum) -> sum
        walk(left, sum) -> walk(left - 1, sum * 3 + weigh(find(U32.wrap(left), 3)))

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> walk(input.stdin.size(), 0).inspect()
        "
    ));
    assert_eq!(cost.printed(), "3516158227");
    assert_eq!(cost.calls_to("find"), 7 * STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.stored_bytes(), 0, "{cost:?}");
}

/// x86-64 can return six results in registers. The tag and the two numbers need
/// three, so the function uses no memory.
#[test]
fn tagged_value_is_returned_as_its_tag_and_fields() {
    let emitted = Emitted::of(
        Stage::Target,
        &format!(
            "{FOUND}
            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(weigh(find(U32.wrap(args.size()), 3))))
            )
            "
        ),
    );
    let find = emitted.function("find");
    assert_eq!(find.params(), &[bounded(u64::from(u32::MAX)), bounded(3)]);
    assert_eq!(
        find.returns(),
        &[
            bounded(2),
            bounded(u64::from(u32::MAX)),
            bounded(u64::from(u32::MAX))
        ]
    );
    for memory in [
        Pattern::Memory,
        Pattern::CallPrefix("nat."),
        Pattern::CallPrefix("cell."),
    ] {
        assert_eq!(find.count(memory), 0, "{find:?}");
    }
}

/// `find` returns the subtree under a key, wrapped in `Found`. That is three
/// machine values with its tag. For `Missing`, the subtree's slot holds the
/// cell that stands for a constructor without fields.
#[test]
fn tagged_result_containing_a_tree_is_not_allocated() {
    let cost = StepCost::of(
        "
        Tree : [Leaf, Node(Tree, Nat, Tree)]

        Lookup : [Missing, Found(Tree, Nat)]

        grown : (Tree, Nat) -> Tree
        grown(Leaf, key) -> Node(Leaf, key, Leaf)
        grown(Node(left, at, right), key) if key < at then Node(grown(left, key), at, right)
        grown(Node(left, at, right), key) -> Node(left, at, grown(right, key))

        size : Tree -> Nat
        size(Leaf) -> 0
        size(Node(left, _, right)) -> 1 + size(left) + size(right)

        find : (Tree, Nat, Nat) -> Lookup
        find(Leaf, _, _) -> Missing
        find(Node(left, at, _), key, depth) if key == at then Found(left, depth)
        find(Node(left, at, right), key, depth) ->
          find(if key < at then left else right, key, depth + 1) is (
            Found(under, deeper) then Found(under, deeper + depth)
            Missing then Missing
          )

        walk : (Tree, Nat, Nat) -> Nat
        walk(_, 0, sum) -> sum
        walk(tree, left, sum) -> find(tree, left % 9, 0) is (
          Found(under, depth) then walk(tree, left - 1, sum + depth + size(under))
          Missing then walk(tree, left - 1, sum + 1)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk([4, 2, 6, 1, 3, 5, 7].fold(Leaf, grown), input.stdin.size(), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "467");
    assert!(cost.calls_to("find") >= STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

/// Three lists and a tag are ten machine values, which a sum can hold without a
/// cell.
#[test]
fn tagged_result_containing_three_lists_is_not_allocated() {
    let cost = StepCost::of(
        "
        Thirds : [Short(Nat), Wide(List(U8), List(U8), List(U8))]

        thirds : (List(U8), Nat, Nat) -> Thirds
        thirds(all, at, 0) ->
          if at > all.size() then Short(all.size())
          else Wide(all.keep(at), all.drop(at), all)
        thirds(all, at, depth) -> thirds(all, at + 1, depth - 1) is (
          Wide(front, back, whole) then Wide(back, front, whole)
          Short(by) then Short(by + depth)
        )

        walk : (List(U8), Nat, Nat) -> Nat
        walk(_, 0, sum) -> sum
        walk(all, left, sum) -> thirds(all, left % 7, 2) is (
          Wide(front, back, whole) then walk(all, left - 1, sum + front.size() * 3 + back.size() + whole.size())
          Short(by) then walk(all, left - 1, sum + by)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk([1, 2, 3, 4, 5, 6], input.stdin.size(), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "3388");
    assert!(cost.calls_to("thirds") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.allocate"), 0, "{cost:?}");
}

/// The largest state of this scanner is ten numbers and a tag. The loop that
/// steps it makes no calls and keeps every part of the state in a machine
/// value.
#[test]
fn tagged_state_of_ten_numbers_carried_by_a_loop_uses_no_memory() {
    let cost = StepCost::of(
        "
        Scan : [Start, Word(U32, U32, U32, U32), Number(U32, U32, U32, U32, U32, U32, U32, U32, U32, U32)]

        scan : (Nat, Scan, U32) -> U32
        scan(0, _, sum) -> sum
        scan(n, Start, sum) -> scan(n - 1, Word(sum & 7, 1, 2, 3), sum + 1)
        scan(n, Word(0, b, c, d), sum) -> scan(n - 1, Number(b, c, d, sum, 1, 2, 3, 4, 5, 6), sum + 3)
        scan(n, Word(a, b, c, d), sum) -> scan(n - 1, Word(a - 1, c, d, b + 1), sum + b)
        scan(n, Number(a, b, c, d, e, f, g, h, i, j), sum) if (a & 15) == 9 then scan(n - 1, Start, sum + j)
        scan(n, Number(a, b, c, d, e, f, g, h, i, j), sum) -> scan(n - 1, Number(a + 1, c, d, e, f, g, h, i, j, b ^ a), sum + e)

        app : {stdin: List(U8), *} -> Str
        app(input) -> scan(input.stdin.size(), Start, 0).inspect()
        ",
    );
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.stored_bytes(), 0, "{cost:?}");
}

/// `Wide` is thirteen machine values with its tag, and a sum holds at most
/// twelve without a cell. Held by value, every constructor would have to fill
/// all thirteen.
#[test]
fn tagged_result_wider_than_twelve_leaves_is_a_cell() {
    let cost = StepCost::of(
        "
        Fourths : [Short(Nat), Wide(List(U8), List(U8), List(U8), List(U8))]

        fourths : (List(U8), Nat, Nat) -> Fourths
        fourths(all, at, 0) ->
          if at > all.size() then Short(all.size())
          else Wide(all.keep(at), all.drop(at), all, all.drop(1))
        fourths(all, at, depth) -> fourths(all, at + 1, depth - 1) is (
          Wide(front, back, whole, rest) then Wide(back, front, rest, whole)
          Short(by) then Short(by + depth)
        )

        walk : (List(U8), Nat, Nat) -> Nat
        walk(_, 0, sum) -> sum
        walk(all, left, sum) -> fourths(all, left % 7, 2) is (
          Wide(front, back, whole, rest) then walk(all, left - 1, sum + front.size() * 3 + back.size() + whole.size() + rest.size())
          Short(by) then walk(all, left - 1, sum + by)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk([1, 2, 3, 4, 5, 6], input.stdin.size(), 0).inspect()
        ",
    );
    assert!(cost.calls_to("fourths") >= STEPS, "{cost:?}");
    assert!(cost.allocations() >= STEPS, "{cost:?}");
}
