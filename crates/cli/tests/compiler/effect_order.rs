//! Steps, a `?` or an effect's call, run left to right and inner before
//! outer wherever they stand in an expression, so what a program prints
//! is the order its steps are written in.

use crate::support::{Package, run_file};

/// `say!` prints its text and answers its length, and `failed!` prints its
/// text and fails.
const SAYING: &str = r"
    import std.host {Host}

    say! : (Host, Str) => Nat
    say!(host, text) -> (
      _ = host.print!(text)
      text.len()
    )

    failed! : (Host, Str) => Result(Nat, [Failed])
    failed!(host, text) -> (
      _ = host.print!(text)
      Err(Failed)
    )

    pair : (Nat, Nat) -> Nat
    pair(a, b) -> a * 10 + b
";

/// What `main!`'s body prints, and the status it exits with, on `input`.
fn printed(name: &str, definitions: &str, main: &str, input: &[u8]) -> (String, u32) {
    let source = format!(
        "{SAYING}\n{definitions}\n    main! : Host => []\n    main!(host) -> (\n{main}\n    )\n"
    );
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

/// `f(a!(), b?)` runs `a!` before `b?` returns early, and nothing after.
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

/// A branch, a record and a splice in an argument keep their place among
/// the effects beside them.
#[test]
fn branches_records_and_splices_keep_their_place() {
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
      _ = host.print!("${say!(host, h)}${say!(host, i)}")
      _ = say!(host, "j") + say!(host, "k") * say!(host, "l")
      host.exit!(0)
        "#,
        b"",
    );
    assert_eq!(written, "abcdefghi11jkl");
}

/// A lambda's body, and a callback called inside an expression, run their
/// effects in order too.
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

/// An effect heads a chain of methods, and is a condition inside an
/// argument.
#[test]
fn an_effect_heads_a_method_chain() {
    let (written, status) = printed(
        "effect-in-a-chain",
        "",
        r#"
      read = host.stdin.read_to_end!().ok_or([]).len()
      host.exit!(if host.args!().get(0) is Ok(_) then U8.wrap(read + say!(host, "a")) else 0)
        "#,
        b"abcdef",
    );
    assert_eq!(written, "a");
    assert_eq!(status, 7);
}
