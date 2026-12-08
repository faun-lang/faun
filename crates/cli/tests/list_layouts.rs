//! Tests of what is found of each list whose elements are sequences:
//! whether anything the program wrote replaces an element of it, and the
//! line `faun emit machine` reports that with.

mod support;

use faun_core::targets::Target;
use faun_x86_64_linux::X86_64Linux;
use support::{Package, Ran, faun};

/// The lines `faun emit machine` reports a list's layout on, for the
/// whole program or for the definition `only`.
fn reported(source: &str, only: Option<&str>) -> Vec<String> {
    let package = Package::new("list-layouts", source);
    let mut command = vec!["emit", "machine", "--target", "x86_64-linux"];
    command.extend(only.map(|name| ["--only", name]).into_iter().flatten());
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&command, &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    stdout
        .lines()
        .filter_map(|line| line.strip_prefix("# List<"))
        .map(|line| format!("List<{line}"))
        .collect()
}

const DENSE: &str = "List<Str> would be a block and offsets: nothing replaces an element of it";

#[test]
fn reports_a_list_of_strings_nothing_replaces() {
    let source = r#"
        main!(host) -> (
          words = host.args.map(|arg| arg.concat("!"))
          printed = host.println!("${words.fold(0, |sum, word| sum + word.len())}")
          host.exit!(0)
        )
    "#;
    assert_eq!(reported(source, None), [DENSE]);
}

#[test]
fn reports_the_definition_replacing_an_element() {
    let source = r#"
        bump : List(Str) -> List(Str)
        bump(words) -> words.put(0, "first")

        main!(host) -> (
          words = bump(host.args)
          printed = host.println!("${words.fold(0, |sum, word| sum + word.len())}")
          host.exit!(0)
        )
    "#;
    assert_eq!(
        reported(source, None),
        ["List<Str> keeps a buffer per element: bump replaces one through List.put"]
    );
}

/// `update` replaces through a helper of the library's, and a list of
/// lists of numbers is reported as a list of strings is.
#[test]
fn reports_a_replace_reached_through_a_helper() {
    let source = r#"
        main!(host) -> (
          rows = host.args.map(|arg| arg.to_utf8().map(|byte| byte.to_nat()))
          changed = rows.update(0, |row| row.append(1))
          printed = host.println!("${changed.fold(0, |sum, row| sum + row.len())}")
          host.exit!(0)
        )
    "#;
    assert_eq!(
        reported(source, None),
        [
            "List<List<Nat>> keeps a buffer per element: updated replaces one through List.put",
            DENSE,
        ]
    );
}

/// The optimizer writes a map from a list to one of its own type as a
/// replace of each element where it lies. That is the optimizer's choice,
/// not the program's, so the list is reported as nothing replaces.
#[test]
fn reports_a_list_the_optimizer_maps_in_place_as_unreplaced() {
    let source = r#"
        import std {Succ}

        louder : (List(Str), Nat) -> List(Str)
        louder(words, 0) -> words
        louder(words, Succ(left)) -> louder(words.map(|word| word.concat("!")), left)

        main!(host) -> (
          words = louder(host.args.map(|arg| arg.concat("?")), host.args.len())
          printed = host.println!("${words.fold(0, |sum, word| sum + word.len())}")
          host.exit!(0)
        )
    "#;
    let package = Package::new("list-layouts-in-place", source);
    let barb = faun(
        &["emit", "barb", "--target", "x86_64-linux"],
        &package.entry(),
        &[],
        b"",
    );
    assert!(
        barb.stdout
            .lines()
            .any(|line| line.contains("List<Str>") && line.ends_with("= <replace>")),
        "the map is no longer written in place: {}",
        barb.stdout
    );
    assert_eq!(reported(source, None), [DENSE]);
}

#[test]
fn reports_layouts_beside_one_definition() {
    let source = r#"
        main!(host) -> (
          louder = host.args.map(|arg| arg.concat("!"))
          printed = host.println!("${louder.fold(0, |sum, word| sum + word.len())}")
          host.exit!(0)
        )
    "#;
    assert_eq!(reported(source, Some("main!")), [DENSE]);
}

/// A list of numbers is split for the target into a list of small numbers
/// and one of wide, and only one of the two is replaced. Both are copies of
/// one type as the program wrote it, so both keep what was found of it.
#[test]
fn keeps_a_replace_on_every_copy_of_a_list() {
    let source = r#"
        package {}

        import std.host {Host}

        choices : (List(Nat), List(Nat)) -> List(List(Nat))
        choices([], chosen) -> [chosen]
        choices([item, *rest], chosen) -> choices(rest, [item, *chosen])
          .concat(choices(rest, [item + 1, *chosen]))

        first_sum : (List(Nat), Nat) -> Nat
        first_sum(items, seed) -> choices(items, [seed]).first().ok_or([]).put(0, seed).fold(0, |total, x| total + x)

        main! : Host => []
        main!(host) -> (
          n = Nat.from_str(host.args.get(1).ok_or("1000")).ok_or(1000)
          items = List.range(10)
          host.println!("${List.range(n).fold(0, |total, seed| (total + first_sum(items, seed)) % 65521)}")
          host.exit!(0)
        )
    "#;
    let package = Package::new("list-layouts-copies", source);
    let target: &dyn Target = &X86_64Linux;
    let program = faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(target))
        .unwrap_or_else(|error| panic!("{}", error.message));
    let optimized = faun_driver::optimize(program, target);
    let program = optimized.program();
    let copies: Vec<_> = program
        .type_ids()
        .filter(|&ty| {
            program
                .name(program.type_(ty).name)
                .starts_with("List<Nat>")
        })
        .collect();
    assert!(copies.len() > 1, "the list was not split");
    for ty in copies {
        let barb::Replaced::By { through, .. } = optimized.facts().replaced(ty) else {
            panic!("{} is not replaced", program.name(program.type_(ty).name));
        };
        assert_eq!(program.name(through), "List.put");
    }
}
