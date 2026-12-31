//! Tests that steps run in the order they are written. A step is a `?` or a
//! call of an effect. Steps run from left to right and inner before outer,
//! anywhere in an expression.

use crate::support::{Package, run_file};

/// `say!` prints its text and returns the length of the text. `failed!` prints
/// its text and fails.
const SAYING: &str = r"
    import faun.host {Host}

    say! : (Host, Str) => Nat
    say!(host, text) -> (
      host.print!(text)
      text.size()
    )

    failed! : (Host, Str) => Result(Nat, [Failed])
    failed!(host, text) -> (
      host.print!(text)
      Error(Failed)
    )

    pair : (Nat, Nat) -> Nat
    pair(a, b) -> a * 10 + b
";

/// Returns what the body of `main!` prints for `input`, and the status it exits
/// with.
fn printed(name: &str, definitions: &str, main: &str, input: &[u8]) -> (String, u32) {
    let source = format!("{SAYING}\n{definitions}\n    main!(host) -> (\n{main}\n    )\n");
    let package = Package::new(name, &source);
    let ran = run_file(&package.entry(), input);
    (ran.written, ran.status)
}

#[test]
fn arguments_run_left_to_right_and_inner_before_outer() {
    let (written, status) = printed(
        "effects-in-arguments",
        "",
        r#"
      n = pair(say!(host, "a"), pair(say!(host, "b"), say!(host, "c")))
      m = say!(host, say!(host, "d").inspect())
      host.exit!(U8.wrap(n + m))
        "#,
        b"",
    );
    assert_eq!(written, "abcd1");
    assert_eq!(status, 21 + 1);
}

/// In `f(a!(), b?)`, `a!` runs before `b?` returns early. Nothing after the `?`
/// runs.
#[test]
fn an_effect_runs_before_a_later_question_mark() {
    let (written, _) = printed(
        "effect-then-question-mark",
        r#"
    tried! : Host => Result(Nat, [Failed])
    tried!(host) -> Ok(pair(say!(host, "a"), failed!(host, "b")?) + say!(host, "never"))

    first! : Host => Result(Nat, [Failed])
    first!(host) -> Ok(pair(failed!(host, "c")?, say!(host, "never")))
        "#,
        r"
      _ = tried!(host)
      _ = first!(host)
      host.exit!(0)
        ",
        b"",
    );
    assert_eq!(written, "abc");
}

/// An argument can contain a branch, a record or an interpolation. The effects
/// inside it run in order with the effects beside it.
#[test]
fn branches_records_and_interpolations_keep_their_place() {
    let (written, _) = printed(
        "effects-in-parts",
        r#"
    Inner : {b: Nat, c: Nat}
    Outer : {a: Inner, d: Nat}

    branched! : (Host, Bool) => Nat
    branched!(host, yes) -> pair(say!(host, "a"), if yes then say!(host, "b") else say!(host, "never"))

    updated! : Host => Nat
    updated!(host) -> (
      plain = {x: say!(host, "c"), *{x: 0, y: say!(host, "d")}}
      base = {a: {b: 0, c: 0}, d: 0}
      nested = {a.b: say!(host, "e"), d: say!(host, "f"), a.c: say!(host, "g"), *base}
      plain.x + plain.y + nested.a.b + nested.d + nested.a.c
    )
        "#,
        r#"
      _ = branched!(host, True)
      _ = updated!(host)
      h = "h"
      i = "i"
      host.print!("${say!(host, h)}${say!(host, i)}")
      _ = say!(host, "j") + say!(host, "k") * say!(host, "l")
      host.exit!(0)
        "#,
        b"",
    );
    assert_eq!(written, "abcdefghi11jkl");
}

/// `{x: .add(1), *base}` reads `base` before the first section, and the other
/// fields stay in order.
#[test]
fn an_update_reads_its_base_before_its_first_section() {
    let (written, status) = printed(
        "effects-in-sections",
        r#"
    Inner = {b: Nat, c: Nat}

    base! : Host => {a: Inner, d: Nat, e: Nat}
    base!(host) -> {a: {b: say!(host, "b"), c: 10}, d: 20, e: 0}

    updated! : Host => {a: Inner, d: Nat, e: Nat}
    updated!(host) ->
      {e: say!(host, "a"), a.c: .add(say!(host, "c")), d: .add(say!(host, "d")), a.b: say!(host, "e"), *base!(host)}
        "#,
        r"
      r = updated!(host)
      host.exit!(U8.wrap(r.a.b + r.a.c + r.d + r.e))
        ",
        b"",
    );
    assert_eq!(written, "abcde");
    assert_eq!(status, 34);
}

#[test]
fn lambdas_and_callbacks_call_effects_inside_expressions() {
    let (written, status) = printed(
        "effects-in-lambdas",
        r"
    each! : (List(a), a => Nat) => Nat
    each!([], _) -> 0
    each!([x, *rest], count!) -> count!(x) + each!(rest, count!)
        ",
        r#"
      ["a", "b"].each!(|line| [host.print!(line)])
      n = each!(["c", "d"], |line| say!(host, line))
      host.exit!(U8.wrap(n))
        "#,
        b"",
    );
    assert_eq!(written, "abcd");
    assert_eq!(status, 2);
}

/// A chain of methods can start with an effect. An effect can also be part of a
/// condition inside an argument.
#[test]
fn an_effect_heads_a_method_chain() {
    let (written, status) = printed(
        "effect-in-a-chain",
        "",
        r#"
      read = host.stdin.read_all!().ok_or([]).size()
      host.exit!(if host.args!().get(0) is Ok(_) then U8.wrap(read + say!(host, "a")) else 0)
        "#,
        b"abcdef",
    );
    assert_eq!(written, "a");
    assert_eq!(status, 7);
}

/// Turning what an effect answers into another tag does not run it again.
#[test]
fn an_effect_runs_once_where_its_answer_is_turned_into_another() {
    let (written, status) = printed(
        "effect-turned-into-another",
        r#"
    noted! : (Host, Nat) => Bool
    noted!(host, n) -> if n == 1 then (
      host.print!("one")
      False
    ) else (
      host.print!("many")
      True
    )
        "#,
        r#"
      is_long = if noted!(host, host.args!().size()) then False else True
      host.print!(" ${is_long}")
      host.exit!(0)
        "#,
        b"",
    );
    assert_eq!((written.as_str(), status), ("one True", 0));
}
