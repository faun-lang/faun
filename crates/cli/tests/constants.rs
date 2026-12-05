//! A constant is worked out once, however often it is named: one that does
//! work and is named in a walk is worked out by the entry and handed down,
//! one that folds is a known value, and one read once is left where it is
//! read, to be fused with what reads it.
mod support;

use faun_x86_64_linux::X86_64Linux;
use support::{Counted, Package, crc32, run_counting_fuel};

/// CRC-32 a byte at a time, through a table named inside the walk: too
/// large to fold, so worked out as the program runs.
const CRC: &str = r"
    table : List(U32)
    table = List.range(256).map(|n| entry(U32.of_nat(n), 8))

    entry : (U32, Nat) -> U32
    entry(register, 0) -> register
    entry(register, Succ(bits)) if (register & 1) == 1 ->
      entry(0xedb88320 ^ register.shift_right(1), bits)
    entry(register, Succ(bits)) -> entry(register.shift_right(1), bits)

    crc : (U32, List(U8)) -> U32
    crc(register, []) -> register
    crc(register, [byte, *rest]) ->
      crc(table.get((register ^ U32.of_u8(byte)).to_nat() & 0xff).ok_or(0) ^ register.shift_right(8), rest)

    app : {stdin: List(U8), *} -> Str
    app(input) -> (!crc(0xffffffff, input.stdin)).to_nat().to_str()

    main!(host) -> host.run_stdin!(app)
";

fn optimize_package(package: &Package) -> barb::Program {
    let program =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64Linux))
            .unwrap();
    faun_driver::optimize(program, &X86_64Linux)
        .program()
        .clone()
}

/// Where a name is found in a program.
#[derive(Debug, PartialEq, Eq)]
struct Found {
    /// Whether a definition is named so.
    defined: bool,
    /// Whether a definition takes a parameter named so.
    taken: bool,
}

/// Whether any definition is named `name`, or takes a parameter named so.
fn find_name(program: &barb::Program, name: &str) -> Found {
    let defined = program
        .function_ids()
        .any(|id| program.name(program.function(id).name) == name);
    let taken = program.function_ids().any(|id| {
        program
            .parameter_names(id)
            .any(|parameter| parameter == name)
    });
    Found { defined, taken }
}

#[test]
fn a_table_named_in_a_walk_is_built_once() {
    let package = Package::new("constant-crc", CRC);
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = run_counting_fuel(&package.entry(), &bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), crc32(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    // Building the table costs far more than a byte. Built once, 64 more
    // bytes cost a fraction of what the first 64 and the table did; built
    // once a byte, they would cost about as much again.
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 4 < first,
        "64 bytes and the table took {first}, 64 more {}",
        both - first
    );
    let Found { taken, .. } = find_name(&optimize_package(&package), "table");
    assert!(taken, "the table is handed to the walk");
}

#[test]
fn a_constant_read_once_is_left_where_it_is_read() {
    let package = Package::new(
        "constant-once",
        r"
        total : Nat
        total = List.range(100000).map(|n| n * 3).sum()

        main!(host) -> host.exit!(U8.of_nat(total % 256))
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
fn a_constant_that_folds_is_a_known_value() {
    let package = Package::new(
        "constant-folds",
        r"
        squares : List(Nat)
        squares = List.range(8).map(|n| n * n)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, total + squares.get(byte.to_nat() % 8).ok_or(0))

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).to_str()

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

/// A walk summing a range it counts, handed a known count, is worked out
/// before the program runs: the range fused into its sum hands its count on
/// as a list's length, which is the count, known as it is.
#[test]
fn a_walk_over_a_fused_range_handed_a_known_count_folds() {
    let package = Package::new(
        "range-length-folds",
        r"
        squares : (Nat, Nat) -> Nat
        squares(0, total) -> total
        squares(Succ(k), total) -> squares(k, total + List.range(k).map(|i| i * i).sum())

        app : {stdin: List(U8), *} -> Str
        app(_) -> squares(12, 0).to_str()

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

/// A map of codes, built by a call whose argument is written where it is:
/// closed, though named inside the definition the walk calls for each
/// byte, as a pattern compiled where it is matched is.
const CLOSED: &str = r"
    keys : Nat -> Map(Nat, Nat)
    keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

    lookup : U8 -> Nat
    lookup(byte) -> keys(256).get(byte.to_nat() * 16).ok_or(0)

    sum : (List(U8), Nat) -> Nat
    sum([], total) -> total
    sum([byte, *rest], total) -> sum(rest, total + lookup(byte))

    app : {stdin: List(U8), *} -> Str
    app(input) -> sum(input.stdin, 0).to_str()

    main!(host) -> host.run_stdin!(app)
";

/// What `CLOSED` answers for `bytes`, worked out here.
fn closed_sum(bytes: &[u8]) -> u64 {
    let keys: std::collections::HashMap<u64, u64> = (0..256u64)
        .map(|code| (code * 2_654_435_761 % 4096, code))
        .collect();
    bytes
        .iter()
        .map(|&byte| keys.get(&(u64::from(byte) * 16)).copied().unwrap_or(0))
        .sum()
}

#[test]
fn a_closed_call_named_in_a_walk_is_worked_out_once() {
    let package = Package::new("closed-call", CLOSED);
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = run_counting_fuel(&package.entry(), &bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), closed_sum(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    // Built once, 64 more bytes cost a fraction of the first 64 and the
    // map; built once a byte, they would cost about as much again.
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 4 < first,
        "64 bytes and the map took {first}, 64 more {}",
        both - first
    );
    let Found { taken, .. } = find_name(&optimize_package(&package), "lookup.closed");
    assert!(taken, "the map is handed to the walk");
}

#[test]
fn closed_calls_written_alike_are_one_constant() {
    let package = Package::new(
        "closed-alike",
        r"
        keys : Nat -> Map(Nat, Nat)
        keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

        found : U8 -> Bool
        found(byte) -> keys(256).contains(byte.to_nat() * 16)

        code : U8 -> Nat
        code(byte) -> keys(256).get(byte.to_nat() * 16).ok_or(0)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, if found(byte) then total + code(byte) else total)

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).to_str()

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
        .filter(|name| name.ends_with(".closed"))
        .collect();
    assert_eq!(constants.len(), 1, "{constants:?}");
}

#[test]
fn a_closed_argument_handed_a_helper_is_worked_out_once() {
    let package = Package::new(
        "closed-helper",
        r"
        keys : Nat -> Map(Nat, Nat)
        keys(count) -> Map.of_list(List.range(count).map(|code| ((code * 2654435761) % 4096, code)))

        code : (Nat, U8) -> Nat
        code(count, byte) -> keys(count).get(byte.to_nat() * 16).ok_or(0)

        sum : (List(U8), Nat) -> Nat
        sum([], total) -> total
        sum([byte, *rest], total) -> sum(rest, total + code(256, byte))

        app : {stdin: List(U8), *} -> Str
        app(input) -> sum(input.stdin, 0).to_str()

        main!(host) -> host.run_stdin!(app)
    ",
    );
    let bytes: Vec<u8> = (0..128u32)
        .map(|n| u8::try_from(n * 37 % 251).unwrap())
        .collect();
    let mut spent = Vec::new();
    for len in [64, 128] {
        let Counted {
            status,
            written,
            fuel,
        } = run_counting_fuel(&package.entry(), &bytes[..len]);
        assert_eq!(status, 0);
        assert_eq!(written.trim(), closed_sum(&bytes[..len]).to_string());
        spent.push(fuel);
    }
    let (first, both) = (spent[0], spent[1]);
    assert!(
        (both - first) * 4 < first,
        "64 bytes and the map took {first}, 64 more {}",
        both - first
    );
}
