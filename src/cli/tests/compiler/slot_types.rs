//! Tests the types that `faun emit machine` gives to cells and buffers when two
//! constructors of a sum use the same slot for different types.

use crate::support::{Package, Ran, faun};

/// Returns the names of the cell and buffer types in `source`, in order.
fn types(source: &str) -> Vec<String> {
    let package = Package::new("slots", source);
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    stdout
        .lines()
        .filter(|line| line.starts_with('t'))
        .filter_map(|line| line.split_once(" = "))
        .map(|(_, name)| name.to_owned())
        .collect()
}

/// A program that folds twice over a list of tokens. A token is a string, a
/// list of pairs or nothing.
///
/// `other` is the token for one number in three, and `pairs` says whether the
/// type has lists of pairs. The second fold makes the compiler build the list.
/// With one fold, it would read each token where it is made and never build it.
fn tokens(other: &str, pairs: bool) -> String {
    let (case, clause) = if pairs {
        (
            "Pairs(List(Pair)), ",
            "weight(Pairs(pairs)) -> pairs.size()",
        )
    } else {
        ("", "")
    };
    format!(
        "
    Pair = {{left: U64, right: U64}}

    Token : [Text(Str), {case}Name(Str), Nothing]

    token : Nat -> Token
    token(i) -> i % 3 is (
      0 then Text(\"ab\")
      1 then {other}
      _ then Nothing
    )

    weight : Token -> Nat
    weight(Text(text)) -> text.size()
    {clause}
    weight(Name(name)) -> name.size() + 1
    weight(Nothing) -> 0

    main!(host) -> (
      args = host.args!()
      tokens = List.range(args.size() + 9).map(|i| token(i))
      total = tokens.fold(0, |sum, each| sum + weight(each))
      host.exit!(U8.wrap(tokens.reverse().fold(total, |sum, each| sum + weight(each))))
    )
    "
    )
}

/// A string and a list of pairs share a slot, so the slot needs its own type.
/// Strings elsewhere keep the ordinary string type.
#[test]
fn slot_shared_by_two_types_has_a_type_of_its_own() {
    let types = types(&tokens("Pairs([{left: 1, right: 2}])", true));
    assert!(
        types.contains(&"List(Nat) | List({left: U64, right: U64})".to_owned()),
        "{types:?}"
    );
    assert!(types.contains(&"List(Nat)".to_owned()), "{types:?}");
    assert!(
        types.contains(&"List({left: U64, right: U64})".to_owned()),
        "{types:?}"
    );
}

/// Both constructors hold a string, so their shared slot has the type of a
/// string.
#[test]
fn slot_holding_one_type_has_that_type() {
    let types = types(&tokens("Name(\"cd\")", false));
    assert!(types.iter().all(|name| !name.contains("left")), "{types:?}");
}

/// `A1` and `B1` have the same layout, but one field holds a cell of `T0` in
/// one and of `T1` in the other. The compiler gives that field a family
/// covering both types.
///
/// A cell read from it must still use the tags and the layout of its own type.
#[test]
fn cell_read_from_a_leaf_holding_two_types_is_read_as_its_own() {
    let package = Package::new(
        "two-types-at-a-leaf",
        r#"
        T0 : [A0({a: Str, b: Nat}, List(U32)), B0(Result(Str, [Bad, Worse(Nat)])), D0(T0, Nat, T0)].(
          inspect : T0 -> Str
        )

        T1 : [A1(U32, T0), B1(U32, T1), D1(Str)].(
          inspect : T1 -> Str
        )

        main!(host) -> (
          args = host.args!()
          n = args.size() + 5
          none = A0({a: "", b: 0}, List.repeat(U32.wrap(0), 0))
          built = List.range(n).fold(none, |_, _| D0(none, 0, none))
          host.println!("${built}")
          one = List.range(1).fold(A1(U32.wrap(0), none), |_, _| B1(U32.wrap(0), A1(U32.wrap(0), none)))
          last = List.range(n).fold(B1(U32.wrap(0), one), |each, _| each is (
            B1(_, rest) then rest
            other then other
          ))
          host.println!("${last}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"");
    let expected = "A1(0, A0({a: \"\", b: 0}, []))";
    assert_eq!(status, Some(0), "{stdout}");
    assert_eq!(stdout.lines().last(), Some(expected));
}

/// `Going` starts with a tree in the slot where `Done` has counts, and only a
/// later round holds counts there. The loop carries the slot, not a tree.
#[test]
fn loop_started_with_one_type_of_a_slot_may_go_on_with_another() {
    let package = Package::new(
        "slot-in-a-loop",
        r#"
        import faun.host {Host}

        Turn : [Going(Tree, SortedMap(Nat, Nat), Nat), Done(SortedMap(Nat, Nat))]
        Tree : [Leaf, Node(Tree, Nat, Tree)]

        grown : (Tree, Nat) -> Tree
        grown(Leaf, n) -> Node(Leaf, n, Leaf)
        grown(Node(left, m, right), n) -> if n < m then Node(grown(left, n), m, right)
          else Node(left, m, grown(right, n))

        sum : Tree -> Nat
        sum(Leaf) -> 0
        sum(Node(left, n, right)) -> sum(left) + n + sum(right)

        turns! : (Host, Turn) => SortedMap(Nat, Nat)
        turns!(_, Done(counts)) -> counts
        turns!(host, Going(tree, counts, left)) -> (
          turn = host.stdin.read_some!(2) is (
            Ok(Data(bytes)) if left > 0 then
              Going(grown(tree, bytes.size()), counts.insert(left, sum(tree)), left - 1)
            _ then Done(counts)
          )
          turns!(host, turn)
        )

        main!(host) -> (
          counts = turns!(host, Going(Node(Leaf, 5, Leaf), SortedMap.empty, 9))
          host.println!("${counts}")
          host.exit!(0)
        )
        "#,
    );
    let Ran { status, stdout, .. } = faun(&["run"], &package.entry(), &[], b"abcde");
    assert_eq!(status, Some(0), "{stdout}");
    assert_eq!(stdout, "SortedMap.of_list([(7, 9), (8, 7), (9, 5)])\n");
}
