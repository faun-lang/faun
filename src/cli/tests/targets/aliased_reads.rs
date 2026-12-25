//! A read fills the room after the list it is joined to only where nothing
//! else reads that list: where something does, both keep their bytes.

use crate::support::{MACHINES, Package, Ran, faun};

const READING: &str = r#"
    import faun.host {Stdin, Host}

    main!(host) -> (
      input = host.stdin
      start = more!(input, [])
      # A list read later.
      joined = more!(input, start)
      show!(host, "start", start)
      show!(host, "joined", joined)
      # A prefix of a list read later.
      head = joined.keep(2)
      onto = more!(input, head)
      show!(host, "joined", joined)
      show!(host, "head", head)
      show!(host, "onto", onto)
      # A prefix of a list that nothing else reads.
      only = more!(input, more!(input, []).keep(1))
      show!(host, "only", only)
      # A suffix of a list read later.
      tail = more!(input, only.drop(1))
      show!(host, "tail", tail)
      show!(host, "only", only)
      # A constant, twice.
      constant = more!(input, "const".to_utf8())
      again = more!(input, "const".to_utf8())
      show!(host, "constant", constant)
      show!(host, "again", again)
      # An element of a list of lists.
      kept = [constant, again]
      third = kept.get(0).ok_or([])
      longer = more!(input, third)
      kept.each!(|bytes| show!(host, "kept", bytes))
      show!(host, "longer", longer)
      both!(host, input, longer)
      # Every state of a loop.
      states = every!(input, longer.keep(3), 3, [])
      states.each!(|bytes| show!(host, "state", bytes))
      (first, second) = apart!(host, input, longer)
      show!(host, "first", first)
      show!(host, "second", second)
      host.exit!(0)
    )

    more! : (Stdin, List(U8)) => List(U8)
    more!(input, bytes) -> input.read_some!(4) is (
      Ok(Data(read)) then bytes.concat(read)
      _ then bytes.append('!')
    )

    both! : (Host, Stdin, List(U8)) => {}
    both!(host, input, bytes) -> input.read_some!(3) is (
      Ok(Data(read)) then (
        show!(host, "one", bytes.concat(read))
        show!(host, "two", read.concat(bytes))
        show!(host, "read", read)
        show!(host, "bytes", bytes)
        show!(host, "twice", bytes.concat(read).concat(read).append('.'))
        show!(host, "bytes", bytes)
      )
      _ then host.println!("ended")
    )

    apart! : (Host, Stdin, List(U8)) => (List(U8), List(U8))
    apart!(host, input, bytes) -> (
      first = input.read_some!(2)
      second = input.read_some!(2)
      shown = bytes.set(0, '*')
      show!(host, "shown", shown)
      a = first is (
        Ok(Data(read)) then bytes.concat(read)
        _ then bytes
      )
      b = second is (
        Ok(Data(read)) then shown.concat(read)
        _ then shown
      )
      (a, b)
    )

    every! : (Stdin, List(U8), Nat, List(List(U8))) => List(List(U8))
    every!(_, _, 0, states) -> states
    every!(input, bytes, count, states) -> (
      next = more!(input, bytes)
      every!(input, next, count - 1, states.append(next))
    )

    show! : (Host, Str, List(U8)) => {}
    show!(host, name, bytes) -> (
      text = Str.from_utf8(bytes).ok_or("?")
      host.println!("${name} ${text}")
    )
"#;

const INPUT: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";

const PRINTED: &[&str] = &[
    "start abcd",
    "joined abcdefgh",
    "joined abcdefgh",
    "head ab",
    "onto abijkl",
    "only mqrst",
    "tail qrstuvwx",
    "only mqrst",
    "constant constyzAB",
    "again constCDEF",
    "kept constyzAB",
    "kept constCDEF",
    "longer constyzABGHIJ",
    "one constyzABGHIJKLM",
    "two KLMconstyzABGHIJ",
    "read KLM",
    "bytes constyzABGHIJ",
    "twice constyzABGHIJKLMKLM.",
    "bytes constyzABGHIJ",
    "state conNOPQ",
    "state conNOPQRSTU",
    "state conNOPQRSTUVWXY",
    "shown *onstyzABGHIJ",
    "first constyzABGHIJZ0",
    "second *onstyzABGHIJ12",
];

#[test]
fn a_read_leaves_other_owners_of_its_list_alone() {
    let package = Package::new("aliased-reads", READING);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], INPUT);
        assert_eq!(status, Some(0), "{target}: {stderr}");
        assert_eq!(stdout.lines().collect::<Vec<_>>(), PRINTED, "{target}");
    }
}
