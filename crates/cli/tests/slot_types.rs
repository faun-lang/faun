//! Tests of the types `faun emit machine` gives cells and buffers where a
//! sum held by value shares a slot between two of them.

mod support;

use support::{Package, Ran, faun};

/// The names of the types of cells and buffers of `source`, in order.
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

/// A program folding over a list of tokens, each a text, a list of pairs
/// or nothing, where `other` is what the token of one number in three is,
/// and `pairs` whether a token can be a list of pairs at all.
fn tokens(other: &str, pairs: bool) -> String {
    let (case, clause) = if pairs {
        ("Pairs(List(Pair)), ", "weight(Pairs(pairs)) -> pairs.len()")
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
    weight(Text(text)) -> text.len()
    {clause}
    weight(Name(name)) -> name.len() + 1
    weight(Nothing) -> 0

    main!(host) -> (
      tokens = List.range(host.args.len() + 9).map(|i| token(i))
      host.exit!(U8.wrap(tokens.fold(0, |sum, each| sum + weight(each))))
    )
    "
    )
}

/// A string in one constructor and a list of pairs in another share a
/// slot, which has a type of its own: a string is a string everywhere else.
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

/// Two constructors holding a string each share a slot of strings.
#[test]
fn slot_holding_one_type_has_that_type() {
    let types = types(&tokens("Name(\"cd\")", false));
    assert!(types.iter().all(|name| !name.contains("left")), "{types:?}");
}
