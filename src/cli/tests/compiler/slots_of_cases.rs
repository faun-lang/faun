//! The cases of a type share the places their fields are held in, so a loop
//! over one may hold a number where another case holds where its list starts.
//! Taking the list for the loop's own must leave the number alone.

use crate::support::{Package, run_file};

fn printed(source: &str) -> (String, u32) {
    let package = Package::new("slots-of-cases", source);
    let ran = run_file(&package.entry(), b"");
    (ran.written, ran.status)
}

#[test]
fn a_number_is_kept_where_another_case_holds_a_list() {
    let source = r#"
        import faun.host {Host}

        State = [Number(Nat), Listed(List(Nat), Nat)]

        step : (State, Nat) -> Nat
        step(state, n) -> state is (
          Number(value) then value + n
          Listed(list, 0) then list.fold(0, |a, b| a * 3 + b)
          Listed(list, left) then step(Listed(list.append(left), left - 1), n + 1)
        )

        main!(host) -> (
          count = host.args!().size()
          shared = List.range(count + 4)
          text = [Number(count % 100 + 76), Listed(shared.drop(1), 2), Number(count % 50 + 5)].map(|s| step(s, count % 10))
          host.println!("${text} ${shared}")
          host.exit!(0)
        )
    "#;
    assert_eq!(
        printed(source),
        ("[78, 529, 7] [0, 1, 2, 3, 4]\n".into(), 0)
    );
}

#[test]
fn numbers_a_loop_never_reads_are_not_taken_for_a_list() {
    let source = r#"
        import faun.host {Host}

        State = [Two(Nat, Nat), Listed(List(Nat), Nat)]

        step : (State, Nat) -> Nat
        step(state, n) -> state is (
          Two(_, _) then n
          Listed(list, 0) then list.fold(0, |a, b| a * 3 + b)
          Listed(list, left) then step(Listed(list.append(left), left - 1), n + 1)
        )

        sum(Two(a, b)) -> a + b
        sum(Listed(l, _)) -> l.size()

        main!(host) -> (
          count = host.args!().size()
          shared = List.range(count + 4)
          states = [Two(count % 100 + 76, count % 50 + 1000000000), Listed(shared.drop(1), 2)]
          text = states.map(|s| step(s, count % 10))
          host.println!("${text} ${shared} ${states.map(sum)}")
          host.exit!(0)
        )
    "#;
    let expected = "[1, 529] [0, 1, 2, 3, 4] [1000000078, 4]\n";
    assert_eq!(printed(source), (expected.into(), 0));
}
