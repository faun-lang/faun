//! A number wider than a 16-bit or a 32-bit word, in a sum beside a list or
//! a string, is on every target what it is where a word holds it.

use crate::support::{MACHINES, Package, Ran, faun};

/// A program printing numbers at and past `LIMIT`, each held in a sum
/// whose other constructor is a list or a string: built in a branch, as a
/// default, as a list's element, returned by a call and passed in a record.
const SOURCE: &str = r#"
        import std.host {Host}

        Held : [Listed(List(Nat)), Counted(Nat)]

        read : Held -> Nat
        read(Listed(list)) -> list.len()
        read(Counted(count)) -> count

        grown : (List(Nat), Nat, Nat) -> Held
        grown(list, 0, sum) -> if sum > 5 then Listed(list) else Counted(sum + LIMIT)
        grown(list, steps, sum) -> grown(list, steps - 1, sum + list.len())

        later : ({held: Held, steps: Nat}, Nat) -> Nat
        later({held, steps}, 0) -> read(held) + steps
        later({held, steps}, left) -> later({held: held, steps: steps + left}, left - 1)

        named : (Str, Nat, Nat) -> [Named(Str), Numbered(Nat)]
        named(name, 0, number) -> if number > LIMIT + 3 then Named(name) else Numbered(number)
        named(name, steps, number) -> named(name, steps - 1, number + name.len())

        parsed : (List(Nat), Nat, Nat) -> Result(List(Nat), Nat)
        parsed(list, 0, number) -> Err(number + list.len())
        parsed(list, steps, number) -> if steps > 3 then Ok(list) else parsed(list.drop(1), steps - 1, number)

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(0)
          list = List.range(n + 3)
          chosen = if n > 0 then Listed(list) else Counted(LIMIT + list.len())
          default = List.repeat(Listed(list), n).get(0).ok_or(Counted(LIMIT))
          all = [Listed(list), Counted(LIMIT + list.len()), Counted(LIMIT + 1)]
          total = all.map(read).fold(0, |sum, each| sum + each)
          name = named("abc", n, LIMIT) is (
            Named(name) then name.len()
            Numbered(number) then number
          )
          number = parsed(list, n, LIMIT) is (
            Ok(rest) then rest.len()
            Err(number) then number
          )
          kept = later({held: Counted(LIMIT + list.len()), steps: 0}, n + 2)
          host.println!("${read(chosen)} ${read(default)} ${total} ${read(grown(list, n, 0))} ${kept} ${name} ${number}")
          host.exit!(0)
        )
        "#;

/// What the program prints for a list of `steps + 3` elements.
fn expected(limit: u128, steps: u128) -> String {
    let len = steps + 3;
    let chosen = if steps > 0 { len } else { limit + len };
    let default = if steps > 0 { len } else { limit };
    let total = len + (limit + len) + (limit + 1);
    let grown = if steps * len > 5 {
        len
    } else {
        limit + steps * len
    };
    let kept = limit + len + (steps + 2) * (steps + 3) / 2;
    let name = if steps > 1 { 3 } else { limit + 3 * steps };
    let number = limit + 3;
    format!("{chosen} {default} {total} {grown} {kept} {name} {number}")
}

#[test]
fn holds_wide_number_beside_list_alike_on_every_target() {
    let limits = [
        u128::from(u16::MAX),
        1 << 16,
        u128::from(u32::MAX),
        1 << 32,
        u128::from(u64::MAX),
    ];
    for limit in limits {
        let package = Package::new("wide-sums", &SOURCE.replace("LIMIT", &limit.to_string()));
        for steps in [0u8, 1, 2] {
            for target in MACHINES {
                let Ran {
                    status,
                    stdout,
                    stderr,
                } = faun(
                    &["run", "--target", target],
                    &package.entry(),
                    &[&steps.to_string()],
                    b"",
                );
                assert_eq!(
                    (status, stdout.trim()),
                    (Some(0), expected(limit, steps.into()).as_str()),
                    "{target}, LIMIT, {steps}: {stderr}"
                );
            }
        }
    }
}
