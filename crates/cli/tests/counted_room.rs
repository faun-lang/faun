//! Tests that a loop counting down as it writes a list gets room for all
//! of it before it begins, and writes only its own copy: a list something
//! else still holds is left as it was, at either end.

mod support;

use support::{MACHINES, Package, Ran, faun};

#[test]
fn counted_loops_write_their_own_lists() {
    let package = Package::new(
        "counted-room",
        r#"
        import std {Succ}

        after : (Nat, U8, List(U8)) -> List(U8)
        after(0, _, built) -> built
        after(Succ(left), next, built) -> after(left, next + 1, built.append(next))

        before : (Nat, U8, List(U8)) -> List(U8)
        before(0, _, built) -> built
        before(Succ(left), next, built) -> before(left, next + 1, [next, *built])

        show : List(U8) -> Str
        show(list) -> list.map(|each| each.to_str()).join(",")

        main!(host) -> (
          n = host.args.len()
          base = after(n + 2, 7, [])
          longer = after(n + 3, 20, base)
          fronted = before(n + 3, 30, base)
          twice = before(n + 1, 40, after(n + 1, 50, fronted))
          sum = List.range(n + 99).fold(0, |sum, each| sum + each)
          flags = List.repeat(True, n + 9).put(3, False).count(|flag| flag)
          printed = host.println!("${show(base)} ${show(longer)} ${show(fronted)} ${show(twice)} ${sum} ${flags}")
          host.exit!(0)
        )
        "#,
    );
    let expected = "7,8,9 7,8,9,20,21,22,23 33,32,31,30,7,8,9 \
                    41,40,33,32,31,30,7,8,9,50,51 4950 9";
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected),
            "{target}: {stderr}"
        );
    }
}
