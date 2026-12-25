//! Tests that a loop that counts down while it writes a list reserves room for
//! every element before it starts. The loop must write only to its own copy.
//!
//! If something else still holds the list, that list must not change at either
//! end.

use crate::support::{Counted, MACHINES, Package, Ran, faun, run_counting_fuel};

#[test]
fn counted_loops_write_their_own_lists() {
    let package = Package::new(
        "counted-room",
        r#"
        import faun {Succ}

        after : (Nat, U8, List(U8)) -> List(U8)
        after(0, _, built) -> built
        after(Succ(left), next, built) -> after(left, next + 1, built.append(next))

        before : (Nat, U8, List(U8)) -> List(U8)
        before(0, _, built) -> built
        before(Succ(left), next, built) -> before(left, next + 1, [next, *built])

        show : List(U8) -> Str
        show(list) -> list.map(|each| each.inspect()).join(",")

        main!(host) -> (
          args = host.args!()
          n = args.size()
          base = after(n + 2, 7, [])
          longer = after(n + 3, 20, base)
          fronted = before(n + 3, 30, base)
          twice = before(n + 1, 40, after(n + 1, 50, fronted))
          sum = List.range(n + 99).fold(0, |sum, each| sum + each)
          flags = List.repeat(True, n + 9).set(3, False).count(|flag| flag)
          host.println!("${show(base)} ${show(longer)} ${show(fronted)} ${show(twice)} ${sum} ${flags}")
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

/// Each new element depends on one that the loop has already written, or on the
/// list passed in, which something else still holds.
#[test]
fn counted_loops_read_what_they_write() {
    let package = Package::new(
        "counted-room-read",
        r#"
        import faun {Succ}

        copy : (Nat, Nat, List(U8)) -> List(U8)
        copy(0, _, out) -> out
        copy(Succ(left), back, out) -> copy(left, back, out.append(out.get(out.size() - back).ok_or(0) + 1))

        show : List(U8) -> Str
        show(list) -> list.map(|each| each.inspect()).join(",")

        main!(host) -> (
          args = host.args!()
          n = args.size()
          base = copy(n + 1, 0, [])
          far = copy(n + 4, 2, [*base, 7])
          near = copy(n + 2, 1, base)
          host.println!("${show(base)} ${show(far)} ${show(near)}")
          host.exit!(0)
        )
        "#,
    );
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), "1,1 1,1,7,2,8,3,9,4 1,1,2,3,4"),
            "{target}: {stderr}"
        );
    }
}

/// Returns what the program prints for `calls` bytes of input, and the fuel it
/// uses.
fn joined(package: &Package, calls: usize) -> (String, u64) {
    let Counted {
        status,
        written,
        fuel,
    } = run_counting_fuel(&package.entry(), &vec![0; calls]);
    assert_eq!(status, 0);
    (written.trim().to_owned(), fuel)
}

/// A list passed to a counted loop many times keeps as much spare room as it
/// has elements, at either end. Each call then writes its few elements without
/// copying the list.
#[test]
fn list_passed_to_counted_loop_keeps_doubling() {
    for (end, write) in [
        ("back", "out.append(from * from)"),
        ("front", "[from * from, *out]"),
    ] {
        let source = format!(
            "
            squares : (U8, Nat, List(U8)) -> List(U8)
            squares(_, 0, out) -> out
            squares(from, left, out) -> squares(from + 1, left - 1, {write})

            join : (List(U8), Nat) -> List(U8)
            join(out, 0) -> out
            join(out, left) -> join(squares(U8.wrap(left), 6, out), left - 1)

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> join([], input.stdin.size()).fold(0, |sum, byte| sum + byte.to_nat()).inspect()

            main!(host) -> host.run_stdin!(app)
            "
        );
        let package = Package::new(&format!("counted-room-passed-{end}"), &source);
        let [few, some, many] = [1000, 2000, 4000].map(|calls| joined(&package, calls));
        assert_eq!(some.0, "1268400", "{end}");
        let (first, second) = (some.1 - few.1, many.1 - some.1);
        assert!(
            second < first * 5 / 2,
            "{end}: 2000 more calls burned {second} fuel after 1000 more burned {first}"
        );
    }
}
