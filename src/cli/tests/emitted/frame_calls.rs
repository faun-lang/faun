//! A function taking more words than a call passes in registers takes them
//! in a block of its caller's frame, and answers in the same block.

use faun_machine::ir::{Class, Width};

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// A record of thirteen words threaded through a recursion that changes
/// one list a step, so every word comes back. `undo` calls it on each turn
/// and then answers either what it answered or the record it was given.
const LEDGER: &str = r#"
Ledger = {a: List(Nat), b: List(Nat), c: List(Nat), d: List(Nat), total: Nat}

fill : (Ledger, Nat) -> Ledger
fill(ledger, 0) -> ledger
fill(ledger, n) -> fill(
  if n % 4 == 0 then {a: ledger.a.append(n), total: ledger.total + n, *ledger}
  if n % 4 == 1 then {b: ledger.b.append(n), total: ledger.total + n, *ledger}
  if n % 4 == 2 then {c: [n, *ledger.c], total: ledger.total + n, *ledger}
  else {d: ledger.d.append(n), total: ledger.total + n, *ledger},
  n - 1,
)

undo : (Ledger, Nat, Nat) -> Ledger
undo(ledger, n, 0) -> (
  changed = fill(ledger, n)
  if changed.total > 29 then ledger else changed
)
undo(ledger, n, more) -> undo({total: ledger.total + 1, *ledger}, n, more - 1)

count : (List(Nat), Nat) -> Nat
count([], sum) -> sum
count([n, *rest], sum) -> count(rest, sum + n)

shown : Ledger -> Str
shown(ledger) -> "${ledger.a.size()} ${ledger.b.size()} ${count(ledger.c, ledger.total)} ${ledger.d.size()}"

main!(host) -> (
  args = host.args!()
  start = {a: [1], b: List.range(args.size() + 2), c: [], d: [], total: args.size()}
  host.println!("${shown(fill(start, 9))} ${shown(undo(start, 9, 1))} ${shown(undo(start, 4, 2))}")
  host.exit!(0)
)
"#;

fn takes_a_block(emitted: &Emitted, name: &str) -> bool {
    emitted
        .function(name)
        .params()
        .iter()
        .any(|class| matches!(class, Class::Frame(_)))
}

#[test]
fn passes_a_wide_record_in_a_frame_block() {
    // Seven words come back, past the six result registers, on each turn
    // of `undo`.
    let emitted = Emitted::of_target(Stage::Target, "x86_64-linux", LEDGER);
    assert!(takes_a_block(&emitted, "fill"));
}

#[test]
fn passes_what_fits_in_registers_as_it_was() {
    let emitted = Emitted::of(Stage::Target, LEDGER);
    assert!(!takes_a_block(&emitted, "count"));
    // Called once, it would copy into a block what it saves on no other call.
    assert!(!takes_a_block(&emitted, "undo"));
    // Eight result registers carry the seven words back.
    let emitted = Emitted::of_target(Stage::Target, "aarch64-macos", LEDGER);
    assert!(!takes_a_block(&emitted, "fill"));
    // A target without frame slots keeps every signature.
    let emitted = Emitted::of_target(Stage::Target, "mos6502-sim65", LEDGER);
    assert!(!takes_a_block(&emitted, "fill"));
}

#[test]
fn a_record_passed_in_a_block_prints_alike_on_every_target() {
    let package = Package::new("ledger", LEDGER);
    for (args, expected) in [
        (&[][..], "3 6 54 2 1 3 2 0 2 4 15 1"),
        (&["a", "b"][..], "3 8 56 2 1 5 4 0 2 6 17 1"),
    ] {
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), args, b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected),
                "{target} {args:?}: {stderr}"
            );
        }
    }
}

/// Eight words turned over by a fold, as a hash's rounds turn its state,
/// in a function called twice that takes them in a block, too long to be
/// written out where it is called.
const ROUNDS: &str = r#"
Words = {a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}

step : (Words, U32, U32) -> Words
step({a, b, c, d, e, f, g, h}, k, w) -> {a: h + ((e & f) ^ g ^ k) + ((a >> 2) ^ (a >> 13)) + w, b: a, c: b, d: c, e: d + ((e >> 6) ^ (e >> 11)) + k, f: e, g: f, h: g}

stir : (Words, List(U32), List(U32)) -> Words
stir(start, keys, values) -> keys.zip(values).fold(start, |words, (k, w)| step(words, k, w))

main!(host) -> (
  n = host.args!().size()
  keys = List.range(16 + n).map(U32.wrap)
  back = keys.reverse()
  start = {a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: U32.wrap(n)}
  {a, b, c, d, e, f, g, h} = n.times(start, |words| stir(stir(words, keys, back), back, keys))
  host.println!("${a} ${b} ${c} ${d} ${e} ${f} ${g} ${h}")
  host.exit!(0)
)
"#;

/// Reads of the block's words on each turn of the fold.
fn block_reads_in_the_fold(source: &str) -> usize {
    Emitted::of_target(Stage::Target, "x86_64-linux", source)
        .function("List.map2.forward+List.fold")
        .count_in_loops(Pattern::Load(Width::Word))
}

#[test]
fn a_loop_keeps_in_registers_what_each_turn_replaces() {
    assert_eq!(block_reads_in_the_fold(ROUNDS), 0);
}

#[test]
fn a_loop_keeps_in_the_block_what_a_turn_passes_on() {
    // `h` comes back as it went, so it stays in its word of the block.
    let kept = ROUNDS.replace("h: g}", "h: h}");
    assert_eq!(block_reads_in_the_fold(&kept), 1);
}

/// The fold steps the words only where the key is odd, and passes them on
/// as they were where it is even.
fn skipping(source: &str) -> String {
    source.replace(
        "|words, (k, w)| step(words, k, w)",
        "|words, (k, w)| if k % 2 == 0 then words else step(words, k, w)",
    )
}

#[test]
fn a_loop_keeps_in_the_block_what_a_branch_passes_on() {
    // Where the key is even, every word comes back as it went, so all stay
    // in the block and that arm writes none of them.
    assert!(block_reads_in_the_fold(&skipping(ROUNDS)) > 0);
}

#[test]
fn turned_words_print_alike_on_every_target() {
    let package = Package::new("rounds", ROUNDS);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(
            &["run", "--target", target],
            &package.entry(),
            &["a", "b"],
            b"",
        );
        assert_eq!(
            (status, stdout.trim()),
            (
                Some(0),
                "26972860 12643949 11409775 6509383 6936756 9559915 12250436 7047458"
            ),
            "{target}: {stderr}"
        );
    }
}

/// Three lists and a count threaded through a recursion that calls itself
/// twice, the lists in other places each time, as the towers of Hanoi do.
const PILES: &str = r#"
Piles = {from: List(U64), to: List(U64), via: List(U64), moves: U64}

move : (Nat, Piles) -> Piles
move(0, piles) -> piles
move(disks, {from, to, via, moves}) -> (
  {from: bare, to: stacked, via: open, moves: so_far} = move(disks - 1, {from, to: via, via: to, moves})
  bare is [disk, *below] else return {from: bare, to: open, via: stacked, moves: so_far}
  {from: emptied, to: done, via: rest, moves: total} = move(disks - 1, {from: stacked, to: [disk, *open], via: below, moves: so_far + 1})
  {from: rest, to: done, via: emptied, moves: total}
)

main!(host) -> (
  disks = host.args!().size() + 4
  {from, to, via, moves} = move(disks, {from: List.range(disks).map(U64.wrap), to: [], via: [], moves: 0})
  host.println!("${from.size()} ${to} ${via.size()} ${moves}")
  host.exit!(0)
)
"#;

/// Most words of each call are already in the block the function was given,
/// so it passes that on, with no block of its own to copy them to.
#[test]
fn a_call_given_what_its_caller_was_reuses_the_block() {
    let emitted = Emitted::of_target(Stage::Target, "x86_64-linux", PILES);
    assert!(takes_a_block(&emitted, "move"));
    assert_eq!(emitted.function("move").count(Pattern::Frame(80, 8)), 0);
}

/// The same recursion failing where a larger disk would go on a smaller
/// one: the second call takes nothing where the first left it.
const CHECKED: &str = r#"
Piles = {from: List(U64), to: List(U64), via: List(U64), moves: U64}

put : (List(U64), U64) -> Result(List(U64), [LargerOnSmaller])
put(pile, disk) -> (
  if pile is [top, *_] & disk > top return Error(LargerOnSmaller)
  Ok([disk, *pile])
)

move : (Nat, Piles) -> Result(Piles, [LargerOnSmaller])
move(0, piles) -> Ok(piles)
move(disks, {from, to, via, moves}) -> (
  {from: bare, to: stacked, via: open, moves: so_far} = move(disks - 1, {from, to: via, via: to, moves})?
  bare is [disk, *below] else return Ok({from: bare, to: open, via: stacked, moves: so_far})
  {from: emptied, to: done, via: rest, moves: total} = move(disks - 1, {from: stacked, to: put(open, disk)?, via: below, moves: so_far + 1})?
  Ok({from: rest, to: done, via: emptied, moves: total})
)

main!(host) -> (
  disks = host.args!().size() + 4
  start = {from: List.range(disks).map(U64.wrap), to: [], via: [], moves: 0}
  move(disks, start) is (
    Ok({from, to, via, moves}) then host.println!("${from.size()} ${to} ${via.size()} ${moves}")
    Error(LargerOnSmaller) then host.println!("larger")
  )
  move(disks, {to: [1], *start}) is (
    Ok({moves, *}) then host.println!("${moves}")
    Error(LargerOnSmaller) then host.println!("larger")
  )
  host.exit!(0)
)
"#;

/// Each call takes lists of its own, and what the function was given is
/// often answered after it.
const KEPT: &str = r#"
Piles = {from: List(U64), to: List(U64), via: List(U64), moves: U64}

nested : (Nat, Piles) -> Piles
nested(0, piles) -> piles
nested(left, {from, to, via, moves}) -> (
  inner = nested(left - 1, {from: [moves], to: [moves, 5], via: [6, moves, 7], moves: moves + 1})
  if inner.moves % 2 == 0 return {moves: moves + inner.moves, *inner}
  {from, to, via, moves: moves + inner.moves}
)

main!(host) -> (
  size = host.args!().size()
  {from, to, via, moves} = nested(size + 4, {from: [1], to: [2, 3], via: [], moves: U64.wrap(size)})
  host.println!("${from} ${to} ${via} ${moves}")
  host.exit!(0)
)
"#;

/// Once a function reads nothing more of what it was given, its calls take
/// that block whatever lies in it, and until then one of its own.
#[test]
fn a_call_reuses_a_block_nothing_is_read_from() {
    for (source, name, bytes, blocks) in [(CHECKED, "move", 80, 0), (KEPT, "nested", 64, 1)] {
        let emitted = Emitted::of_target(Stage::Target, "x86_64-linux", source);
        assert!(takes_a_block(&emitted, name));
        assert_eq!(
            emitted.function(name).count(Pattern::Frame(bytes, 8)),
            blocks
        );
    }
}

#[test]
fn reused_blocks_print_alike_on_every_target() {
    for (source, expected) in [
        (CHECKED, "0 [0, 1, 2, 3, 4, 5] 0 63\nlarger"),
        (KEPT, "[1] [2, 3] [] 35"),
    ] {
        let package = Package::new("reused", source);
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), &["a"], b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected),
                "{target}: {stderr}"
            );
        }
    }
}
