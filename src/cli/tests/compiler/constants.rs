//! Tests that a constant is evaluated once, however often it is named.
//!
//! If a constant does work and is named in a walk, the entry evaluates it and
//! passes it down. If it folds, it is a known value. If it is read once, it
//! stays where it is read, so that it can be fused with its reader.

use crate::support::{Counted, Package, crc32, run_counting_fuel};
use faun_x86_64::X86_64_LINUX;

/// CRC-32 a byte at a time, through a table named inside the walk.
///
/// The table is too large to fold, so it is computed as the program runs.
const CRC: &str = r"
    import faun {Succ}

    table : List(U32)
    table = List.range(256).map(|n| entry(U32.wrap(n), 8))

    entry : (U32, Nat) -> U32
    entry(register, 0) -> register
    entry(register, Succ(bits)) if (register & 1) == 1 then
      entry(0xedb88320 ^ register.shift_right(1), bits)
    entry(register, Succ(bits)) -> entry(register.shift_right(1), bits)

    crc : (U32, List(U8)) -> U32
    crc(register, []) -> register
    crc(register, [byte, *rest]) ->
      crc(table.get((register ^ U32.of_u8(byte)).to_nat() & 0xff).ok_or(0) ^ register.shift_right(8), rest)

    app : {stdin: List(U8), *} -> Str
    app(input) -> (!crc(0xffffffff, input.stdin)).to_nat().inspect()

    main!(host) -> host.run_stdin!(app)
";

fn optimize_package(package: &Package) -> barb::Program {
    let program =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    faun_driver::optimize(program, &X86_64_LINUX)
        .program()
        .clone()
}

#[derive(Debug, PartialEq, Eq)]
struct Found {
    defined: bool,
    taken: bool,
}

/// Returns the parameter that a field belongs to. A field can be passed as a
/// parameter of its own, such as `map.closed.2` for `map.closed`.
fn unpacked(name: &str) -> &str {
    let mut name = name;
    while let Some((owner, field)) = name.rsplit_once('.')
        && field.bytes().all(|byte| byte.is_ascii_digit())
    {
        name = owner;
    }
    name
}

fn find_name(program: &barb::Program, name: &str) -> Found {
    let defined = program
        .function_ids()
        .any(|id| program.name(program.function(id).name) == name);
    let taken = program.function_ids().any(|id| {
        program
            .parameter_names(id)
            .any(|parameter| unpacked(parameter) == name)
    });
    Found { defined, taken }
}

#[test]
fn builds_walked_table_once() {
    let package = Package::new("constant-crc", CRC);
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    let program = package.compile();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = program.count_fuel(&bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), crc32(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    // Building the table costs far more than reading a byte. If the table is
    // built once, 64 more bytes cost a fraction of the first 64 and the table.
    // If it were built for every byte, they would cost about as much again.
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 3 < first,
        "64 bytes and the table took {first}, 64 more {}",
        both - first
    );
    let Found { taken, .. } = find_name(&optimize_package(&package), "table");
    assert!(taken, "the table is handed to the walk");
}

#[test]
fn leaves_single_read_in_place() {
    let package = Package::new(
        "constant-once",
        r"
        total : Nat
        total = List.range(100000).map(|n| n * 3).sum()

        main!(host) -> host.exit!(U8.wrap(total % 256))
    ",
    );
    assert_eq!(
        package.run(),
        u32::try_from(3 * 4_999_950_000u64 % 256).unwrap()
    );
    assert_eq!(
        find_name(&optimize_package(&package), "total"),
        Found {
            defined: false,
            taken: false
        }
    );
}

#[test]
fn folds_constant_to_value() {
    let package = Package::new(
        "constant-folds",
        r"
        squares : List(Nat)
        squares = List.range(8).map(|n| n * n)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, total + squares.get(byte.to_nat() % 8).ok_or(0))

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).inspect()

        main!(host) -> host.run_stdin!(app)
    ",
    );
    let Counted {
        status, written, ..
    } = run_counting_fuel(&package.entry(), b"faun");
    let expected: u32 = b"faun".iter().map(|&byte| u32::from(byte % 8).pow(2)).sum();
    assert_eq!((status, written.trim()), (0, expected.to_string().as_str()));
    assert_eq!(
        find_name(&optimize_package(&package), "squares"),
        Found {
            defined: false,
            taken: false
        }
    );
}

/// When the range is fused into its sum, the length of the list is the range's
/// count. That is known here, so the whole walk is evaluated before the program
/// runs.
#[test]
fn folds_fused_range_of_known_count() {
    let package = Package::new(
        "range-length-folds",
        r"
        import faun {Succ}

        squares : (Nat, Nat) -> Nat
        squares(0, total) -> total
        squares(Succ(k), total) -> squares(k, total + List.range(k).map(|i| i * i).sum())

        app : {stdin: List(U8), *} -> Str
        app(_) -> squares(12, 0).inspect()

        main!(host) -> host.run_stdin!(app)
    ",
    );
    let Counted {
        status, written, ..
    } = run_counting_fuel(&package.entry(), b"");
    assert_eq!((status, written.trim()), (0, "1210"));
    assert_eq!(
        find_name(&optimize_package(&package), "squares"),
        Found {
            defined: false,
            taken: false
        }
    );
}

/// The call `keys(192)` has a constant argument, so it is closed and can be
/// evaluated once. It is named inside `lookup`, which the walk calls for each
/// byte.
const CLOSED: &str = r"
    keys : Nat -> Map(Nat, Nat)
    keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

    lookup : U8 -> Nat
    lookup(byte) -> keys(192).get(byte.to_nat() * 16).ok_or(0)

    sum : (List(U8), Nat) -> Nat
    sum([], total) -> total
    sum([byte, *rest], total) -> sum(rest, total + lookup(byte))

    app : {stdin: List(U8), *} -> Str
    app(input) -> sum(input.stdin, 0).inspect()

    main!(host) -> host.run_stdin!(app)
";

fn closed_sum(bytes: &[u8]) -> u64 {
    let keys: std::collections::HashMap<u64, u64> = (0..192u64)
        .map(|code| (code * 2_654_435_761 % 4096, code))
        .collect();
    bytes
        .iter()
        .map(|&byte| keys.get(&(u64::from(byte) * 16)).copied().unwrap_or(0))
        .sum()
}

#[test]
fn computes_walked_closed_call_once() {
    let package = Package::new("closed-call", CLOSED);
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    let program = package.compile();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = program.count_fuel(&bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), closed_sum(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    // If the map is built once, 64 more bytes cost a fraction of the first 64
    // and the map. If it were built for every byte, they would cost about as
    // much again.
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 3 < first,
        "64 bytes and the map took {first}, 64 more {}",
        both - first
    );
    let Found { taken, .. } = find_name(&optimize_package(&package), "lookup.closed");
    assert!(taken, "the map is handed to the walk");
}

#[test]
fn merges_identical_closed_calls() {
    let package = Package::new(
        "closed-alike",
        r"
        keys : Nat -> Map(Nat, Nat)
        keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

        found : U8 -> Bool
        found(byte) -> keys(192).contains(byte.to_nat() * 16)

        code : U8 -> Nat
        code(byte) -> keys(192).get(byte.to_nat() * 16).ok_or(0)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, if found(byte) then total + code(byte) else total)

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).inspect()

        main!(host) -> host.run_stdin!(app)
    ",
    );
    let bytes: Vec<u8> = (0..=255).collect();
    let Counted {
        status, written, ..
    } = run_counting_fuel(&package.entry(), &bytes);
    assert_eq!(
        (status, written.trim()),
        (0, closed_sum(&bytes).to_string().as_str())
    );
    let program = optimize_package(&package);
    let constants: std::collections::BTreeSet<&str> = program
        .function_ids()
        .flat_map(|id| program.parameter_names(id))
        .map(unpacked)
        .filter(|name| name.ends_with(".closed"))
        .collect();
    assert_eq!(constants.len(), 1, "{constants:?}");
}

#[test]
fn computes_closed_argument_once() {
    let package = Package::new(
        "closed-helper",
        r"
        keys : Nat -> Map(Nat, Nat)
        keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

        code : (Nat, U8) -> Nat
        code(count, byte) -> keys(count).get(byte.to_nat() * 16).ok_or(0)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, total + code(192, byte))

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).inspect()

        main!(host) -> host.run_stdin!(app)
    ",
    );
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    let program = package.compile();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = program.count_fuel(&bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), closed_sum(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 3 < first,
        "64 bytes and the map took {first}, 64 more {}",
        both - first
    );
}

/// The call to `rounds` is closed, but it would run for longer than anyone
/// waits. `chosen` calls it in a branch, and `helped` calls it through `less`
/// with a constant argument.
#[test]
fn leaves_endless_closed_call_in_its_branch() {
    let package = Package::new(
        "closed-endless",
        r#"
        chosen : U16 -> Nat
        chosen(n) -> if n < 100 then 7 else rounds(340282366920938463463374607431768211456)

        helped : U16 -> Nat
        helped(n) -> if n < 100 then 8 else less(340282366920938463463374607431768211456, 3)

        less : (Nat, Nat) -> Nat
        less(count, by) -> rounds(count) - by

        rounds : Nat -> Nat
        rounds(count) -> 66.times(count, |total| total * total % 1000003)

        main!(host) -> (
          n = U16.wrap(host.args!().size())
          host.println!("${chosen(n)} ${chosen(n + 1)}")
          host.println!("${helped(n)} ${helped(n + 1)}")
          host.exit!(0)
        )
    "#,
    );
    let Counted {
        status, written, ..
    } = run_counting_fuel(&package.entry(), b"");
    assert_eq!((status, written.as_str()), (0, "7 7\n8 8\n"));
}
