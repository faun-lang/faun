use super::{
    Binary, Class, Directory, Op, Program, TARGET, ValueId, execute, execute_among, execute_counts,
    execute_with_input, faun, programs, read, status,
};
use faun_machine::programs::CELLS;
use faun_machine::targets::Target as _;

/// Every way a file is opened, beneath where the program runs, as
/// `files.fn` says, and nothing made where there is nothing to read.
#[test]
fn opens_files_relative_to_working_directory() {
    let program = read(include_str!("../files.fn")).expect("a program that opens files");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let input: Directory = [("input.txt".to_owned(), b"from the file\n".to_vec())].into();
    let (code, left) = execute_among(&program, &input);
    assert_eq!(code, 0);
    let expected: Directory = [
        ("created.txt".to_owned(), Vec::new()),
        ("input.txt".to_owned(), b"from the file\n".to_vec()),
        ("output.txt".to_owned(), b"from the file\n+tail".to_vec()),
    ]
    .into();
    assert_eq!(left, expected);
    // Nothing to read: the first open fails, and nothing is made.
    assert_eq!(
        execute_among(&program, &Directory::new()),
        (2, Directory::new())
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one cross-target fixture covers allocation, tags, fields, calls, release, and execution"
)]
fn passes_managed_products_through_calls_and_matches() {
    let (mut machine, main) = programs::program("main");
    let value = machine.declare("value", &[Class::Cell(CELLS)], &[Class::Word]);
    machine.define(value, |b, params| {
        let tag = b.cell_tag(params[0]);
        let expected = b.constant(Class::Word, 1);
        let matches = b.compare(faun_machine::ir::Relation::Equal, tag, expected);
        let result = b.if_(
            matches,
            &[Class::Word],
            |b| {
                let word = b.shape(&[Class::Word]);
                let field = b.cell_field(Class::Word, word, params[0], 0);
                b.yield_(&[field]);
            },
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
        )[0];
        b.ret(&[result]);
    });
    let exit = TARGET.routines().declare(&mut machine, "exit!");
    machine.define(main, |b, _| {
        let field = b.constant(Class::Word, 42);
        let word = b.shape(&[Class::Word]);
        let cell = b.cell(CELLS, 1, word, &[field]);
        let result = b.call_one(value, &[cell]);
        b.call(exit, &[result]);
    });

    let has_cells = |program: &Program| {
        program
            .functions()
            .iter()
            .filter_map(faun_machine::ir::Function::body)
            .flat_map(|body| program.every(body))
            .any(|op| {
                matches!(
                    op,
                    Op::Cell { .. } | Op::CellTag { .. } | Op::CellField { .. }
                )
            })
    };
    assert!(has_cells(&machine));
    assert!(
        (0..machine.values_count()).all(|at| machine.class(ValueId::at(at)) != Class::Natural),
        "{}",
        machine.render()
    );
    let prepared = TARGET.prepare(&machine).unwrap();
    assert!(!has_cells(&prepared));
    assert_eq!(status(&prepared), 42);
}

/// Removing a temporary product must leave both uses of its managed field
/// alive. The two calls still share one inner cell after forwarding.
#[test]
fn preserves_managed_fields_across_calls() {
    let (mut machine, main) = programs::program("main");
    let argument_count = programs::declare_argument_count(&mut machine);
    let read = machine.declare("read", &[Class::Cell(CELLS)], &[Class::Word]);
    machine.define(read, |b, args| {
        let shape = b.shape(&[Class::Word]);
        let value = b.cell_field(Class::Word, shape, args[0], 0);
        b.ret(&[value]);
    });
    machine.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let cells = b.shape(&[Class::Cell(CELLS); 2]);
        let count = b.call_one(argument_count, &[]);
        let inner = b.cell(CELLS, 7, word, &[count]);
        let outer = b.cell(CELLS, 0, cells, &[inner, inner]);
        let left = b.cell_field(Class::Cell(CELLS), cells, outer, 0);
        let right = b.cell_field(Class::Cell(CELLS), cells, outer, 1);
        let first = b.call_one(read, &[left]);
        let second = b.call_one(read, &[right]);
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    faun_machine::ir::validate(&machine).unwrap();
    let optimized = faun_machine::ir::optimize(&machine);
    let body = optimized.function(main).body().unwrap();
    let cells = optimized
        .every(body)
        .filter(|op| matches!(op, Op::Cell { .. }));
    assert_eq!(cells.count(), 1);
    assert!(
        !optimized
            .every(body)
            .any(|op| matches!(op, Op::CellField { .. }))
    );
    let prepared = TARGET.prepare(&optimized).unwrap();
    assert_eq!(
        execute_counts(&prepared, &[1, 2]),
        [(2, String::new()), (4, String::new())]
    );
}

/// Products held flat cross calls as arguments and results, meet at a join,
/// and ride inside a sum's cell as their fields. The 6502 answers one value
/// and joins two, so there the same program also runs packed.
pub(super) const PRODUCTS: &str = "import std.host {Host}

                        Pair : [P(Bool, Bool)]
                        Triple : [T(Pair, Bool)]
                        Maybe : [Nothing, Just(Triple)]

                        is_one : Nat -> Bool
                        is_one(1) -> True
                        is_one(_) -> False

                        swap : Pair -> Pair
                        swap(P(a, b)) -> P(b, a)

                        second : Pair -> Bool
                        second(P(_, b)) -> b

                        spin : (Pair, Bool) -> Triple
                        spin(P(a, b), c) -> T(P(b, c), a)

                        rotate : Triple -> Triple
                        rotate(T(p, c)) -> spin(p, c)

                        choose : (Bool, Triple) -> Triple
                        choose(True, t) -> rotate(t)
                        choose(False, t) -> t

                        unwrap : Maybe -> Triple
                        unwrap(Nothing) -> T(P(True, True), True)
                        unwrap(Just(t)) -> t

                        status : Triple -> Nat
                        status(T(p, c)) -> c.and(second(p)).select(4, 0)

                        main! : Host => []
                        main!(host) -> (
                          args = host.args!()
                          count = args.len()
                          flag = is_one(count)
                          start = T(swap(P(False, flag)), True)
                          kept = unwrap(Just(start))
                          host.exit!(U8.wrap(status(choose(flag, kept))))
                        )";

/// Numbers inside a product are as wide as what is built into them, so a
/// pair of small counts is two small words: nothing allocated, and an exit
/// status proven to fit. The count is one more than what standard output
/// took of an empty write: unknown to the compiler, and unlike the
/// arguments it allocates nothing of its own.
const NUMBER_PAIR: &str = "import std.host {Host}
                           import std {Succ}

                           Pair : [P(Nat, Nat)]

                           swap : Pair -> Pair
                           swap(P(a, b)) -> P(b, a)

                           both : Pair -> Nat
                           both(P(a, b)) -> a + b

                           small : Nat -> Nat
                           small(0) -> 0
                           small(Succ(_)) -> 1

                           main! : Host => []
                           main!(host) -> (
                             wrote = host.stdout.write!([])
                             count = wrote.ok_or(0) + 1
                             p = swap(P(small(count), 2))
                             host.exit!(U8.wrap(both(p)))
                           )";

#[test]
fn lowers_small_pairs_without_allocation() {
    let program = read(NUMBER_PAIR).expect("a program holding a pair of numbers");
    let prepared = TARGET
        .prepare(&program)
        .expect("every target must support this test program");
    assert!(
        !prepared.render().contains("allocate"),
        "{}",
        prepared.render()
    );
    assert_eq!(status(&prepared), 3);
}

/// A word of `bits` bits read from standard input, least significant byte
/// first, and its six counts of its bits.
fn bit_counts_program(bits: u16) -> String {
    let word = format!("U{bits}");
    let read: Vec<_> = (0..bits / 8)
        .map(|at| format!("{word}.wrap(byte(bytes, {at})).shift_left({})", at * 8))
        .collect();
    format!(
        "import std.host {{Host}}

         byte : (List(U8), Nat) -> Nat
         byte(bytes, at) -> bytes.get(at).ok_or(0).to_nat()

         main! : Host => []
         main!(host) -> (
           read = host.stdin.read!({})
           read is Ok(Data(bytes)) else return host.exit!(1)
           w = {}
           host.print!(\"${{w.count_ones()}} ${{w.count_zeros()}} ${{w.leading_zeros()}} ${{w.leading_ones()}} ${{w.trailing_zeros()}} ${{w.trailing_ones()}}\")
           host.exit!(0)
         )",
        bits / 8,
        read.join(" | ")
    )
}

/// The six counts Rust's own integers give, as `bit_counts_program`'s
/// write them.
macro_rules! six {
    ($w:expr) => {
        format!(
            "{} {} {} {} {} {}",
            $w.count_ones(),
            $w.count_zeros(),
            $w.leading_zeros(),
            $w.leading_ones(),
            $w.trailing_zeros(),
            $w.trailing_ones()
        )
    };
}

/// Whether `program` writes a count of a word's bits of its own.
fn counts_bits(program: &Program) -> bool {
    program
        .functions()
        .iter()
        .filter_map(faun_machine::ir::Function::body)
        .flat_map(|body| program.every(body))
        .any(|op| matches!(op, Op::Count { .. }))
}

/// What the six counts of `value` read at `bits` come to, as Rust's
/// integers give them, and the bytes a program reads it from.
fn counted_by_rust(value: u64, bits: u16) -> (String, Vec<u8>) {
    let input = value.to_le_bytes()[..usize::from(bits / 8)].to_vec();
    let expected = match bits {
        8 => six!(u8::try_from(value).unwrap()),
        16 => six!(u16::try_from(value).unwrap()),
        32 => six!(u32::try_from(value).unwrap()),
        _ => six!(value),
    };
    (expected, input)
}

/// Zero, one, the top bit, all ones and patterns between, each read at
/// every width with its top bit kept at the top.
const BIT_PATTERNS: [u64; 11] = [
    0,
    1,
    0x8000_0000_0000_0000,
    u64::MAX,
    0x0000_0005_8000_0000,
    0x0000_0001_0000_0000,
    0x0000_0000_ffff_ffff,
    0xffff_ffff_0000_0000,
    0x0ff0_0000_0000_7e00,
    0x0000_0000_0005_8058,
    0x00f0_0f00_0ff0_7e3c,
];

/// The words' counts of their bits answer as Rust's do at zero, one, the
/// top bit, all ones and values between, at every width, both where a
/// target answers them with its own instructions and where each walks the
/// definition's body; and only the former writes a count of its own.
#[test]
fn matches_rust_bit_counts_at_each_width() {
    for bits in [8u16, 16, 32, 64] {
        let text = bit_counts_program(bits);
        let optimized = TARGET
            .prepare(&read(&text).expect("a program counting bits"))
            .expect("every target must support this test program");
        let walked = TARGET
            .prepare(&faun::walking_counts(&text, &TARGET).expect("a program counting bits"))
            .expect("every target must support this test program");
        assert_eq!(
            counts_bits(&optimized),
            TARGET.instructions().counts != barb::Counts::NONE
        );
        assert!(!counts_bits(&walked));
        for value in BIT_PATTERNS {
            // The same places at every width: the top bit is the top bit
            // of the word, and the rest is read below it.
            let top = value >> 63 << (bits - 1);
            let value = (value & (u64::MAX >> (64 - bits))) | top;
            let (expected, input) = counted_by_rust(value, bits);
            let input = input.as_slice();
            assert_eq!(
                execute_with_input(&optimized, input),
                (0, expected.clone()),
                "{bits}: {value:#x}"
            );
            assert_eq!(
                execute_with_input(&walked, input),
                (0, expected),
                "{bits}: {value:#x}"
            );
        }
    }
}

/// A word of `read` bits read from standard input, least significant byte
/// first, widened to `counted` bits, and its six counts of its bits there.
fn widened_counts_program(read: u16, counted: u16) -> String {
    let narrow = format!("U{read}");
    let bytes: Vec<_> = (0..read / 8)
        .map(|at| format!("{narrow}.wrap(byte(bytes, {at})).shift_left({})", at * 8))
        .collect();
    format!(
        "import std.host {{Host}}

         byte : (List(U8), Nat) -> Nat
         byte(bytes, at) -> bytes.get(at).ok_or(0).to_nat()

         main! : Host => []
         main!(host) -> (
           read = host.stdin.read!({})
           read is Ok(Data(bytes)) else return host.exit!(1)
           w = U{counted}.of_u{read}({})
           host.print!(\"${{w.count_ones()}} ${{w.count_zeros()}} ${{w.leading_zeros()}} ${{w.leading_ones()}} ${{w.trailing_zeros()}} ${{w.trailing_ones()}}\")
           host.exit!(0)
         )",
        read / 8,
        bytes.join(" | ")
    )
}

/// A word widened from a narrower one is known to fit the narrower width,
/// and its counts are still of the wider: the zeros above what it was read
/// from are counted, on a target whose word holds it whole or in part.
#[test]
fn counts_widened_words_at_wider_width() {
    for (narrow, wide) in [(8, 16), (8, 32), (16, 32), (8, 64), (16, 64), (32, 64)] {
        let text = widened_counts_program(narrow, wide);
        let optimized = TARGET
            .prepare(&read(&text).expect("a program counting bits"))
            .expect("every target must support this test program");
        let walked = TARGET
            .prepare(&faun::walking_counts(&text, &TARGET).expect("a program counting bits"))
            .expect("every target must support this test program");
        for value in BIT_PATTERNS {
            let top = value >> 63 << (narrow - 1);
            let value = (value & (u64::MAX >> (64 - narrow))) | top;
            let (expected, _) = counted_by_rust(value, wide);
            let input = &value.to_le_bytes()[..usize::from(narrow / 8)];
            for program in [&optimized, &walked] {
                assert_eq!(
                    execute_with_input(program, input),
                    (0, expected.clone()),
                    "U{wide} from U{narrow}: {value:#x}"
                );
            }
        }
    }
}

/// A list built while the program runs is a buffer: counting builds one by
/// pushing in place, reversing builds another, and the first element is
/// read back from where the buffer holds it.
const LIST: &str = "import std.host {Host}
                    import std {Succ}

                    small : Nat -> Nat
                    small(0) -> 0
                    small(Succ(_)) -> 1

                    count : (Nat, List(Nat)) -> List(Nat)
                    count(0, acc) -> acc
                    count(Succ(k), acc) -> count(k, [k, *acc])

                    turn : (List(Nat), List(Nat)) -> List(Nat)
                    turn([], acc) -> acc
                    turn([h, *t], acc) -> turn(t, [h, *acc])

                    head : List(Nat) -> Nat
                    head([]) -> 0
                    head([h, *_]) -> h

                    main! : Host => []
                    main!(host) -> (
                      args = host.args!()
                      c = args.len()
                      n = small(c)
                      counted = count(4 + n, [])
                      host.exit!(U8.wrap(head(turn(counted, []))))
                    )";

#[test]
fn reserves_buffers_for_runtime_lists() {
    let program = read(LIST).expect("a program building a list");
    let prepared = TARGET
        .prepare(&program)
        .expect("every target must support this test program");
    assert!(
        prepared.render().contains("seq.reserve"),
        "{}",
        prepared.render()
    );
    assert_eq!(status(&prepared), 4);
}

/// A list's length is what its buffer says it holds: counting one reads
/// that, and walks nothing.
const LENGTH: &str = "import std.host {Host}
                      import std {Succ}

                      small : Nat -> Nat
                      small(0) -> 0
                      small(Succ(_)) -> 1

                      count : (Nat, List(Nat)) -> List(Nat)
                      count(0, acc) -> acc
                      count(Succ(k), acc) -> count(k, [k, *acc])

                      main! : Host => []
                      main!(host) -> (
                        args = host.args!()
                        host.exit!(U8.wrap(count(4 + small(args.len()), []).len()))
                      )";

#[test]
fn reads_list_length_without_traversal() {
    let program = read(LENGTH).expect("a program counting a list");
    let prepared = TARGET
        .prepare(&program)
        .expect("every target must support this test program");
    assert!(
        !prepared.render().contains("List.len"),
        "{}",
        prepared.render()
    );
    assert_eq!(status(&prepared), 5);
}

/// A target's calling convention is not a language limit: preparation packs
/// what a boundary cannot carry into a cell, so these run everywhere.
#[test]
fn packs_values_across_wide_boundaries() {
    use programs::abi::{self, Transfer};
    let mut programs = vec![
        abi::function(7, 3),
        abi::function(5, 2),
        abi::zero_width_arguments(),
    ];
    for kind in [Transfer::If, Transfer::LoopState, Transfer::LoopResults] {
        programs.push(abi::region(kind, 3));
    }
    for program in programs {
        let prepared = TARGET
            .prepare(&program)
            .expect("every target must support this test program");
        assert_eq!(status(&prepared), 0);
    }
}

/// Excess arguments and multiple results may be packed or stack-passed,
/// but every occurrence of the same managed value still owns its claim.
#[test]
fn preserves_managed_aliases_across_wide_calls() {
    let (mut program, main) = programs::program("main");
    let wide = program.declare("wide", &[Class::Cell(CELLS); 8], &[Class::Cell(CELLS); 4]);
    program.define(wide, |b, args| b.ret(&[args[7], args[0], args[6], args[1]]));
    program.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let value = b.constant(Class::Word, 21);
        let cell = b.cell(CELLS, 0, word, &[value]);
        let first = b.call(wide, &[cell; 8]);
        let second = b.call(wide, &[first[3]; 8]);
        let left = b.cell_field(Class::Word, word, first[0], 0);
        let right = b.cell_field(Class::Word, word, second[3], 0);
        let sum = b.binary(Binary::Add, left, right);
        b.ret(&[sum]);
    });
    let prepared = TARGET.prepare(&program).unwrap();
    assert_eq!(status(&prepared), 42);
}

/// A program reading its first argument as `n`, seven when it is no number,
/// then `body`, after the definitions in `above`.
fn sized(above: &str, body: &str) -> String {
    format!(
        "import std.host {{Host}}\n\n{above}\nmain! : Host => []\nmain!(host) -> (\n  \
         args = host.args!()\n  n = Str.from_ascii(args.get(1).ok_or([])).and_then(Nat.from_str).ok_or(7)\n{body}\n  host.exit!(0)\n)\n"
    )
}

const RETURNS_ZERO: &str =
    "nothing : (Nat, Bool) -> Nat\nnothing(0, flag) -> 0\nnothing(k, flag) -> 0\n";

/// A length, a position or a function's result that is always zero is a
/// value of no bits. Each is alone in its program, because what else reads
/// one changes where a target keeps it.
#[test]
fn prints_zero_width_values() {
    let cases = [
        ("", "  host.println!(\"${[n].drop(1).len()}\")", "0\n"),
        (
            "",
            "  host.println!(\"${[].find_index(|x| n == 3).ok_or(0)}\")",
            "0\n",
        ),
        (
            "",
            "  host.println!(\"${[n].drop(1).find_index(|x| x == 3).ok_or(0)}\")",
            "0\n",
        ),
        (
            RETURNS_ZERO,
            "  host.println!(\"${[nothing(List.range(n).get(0).ok_or(0), False)]}\")",
            "[0]\n",
        ),
    ];
    for (above, body, expected) in cases {
        let program = read(&sized(above, body)).expect("a program printing a zero-width value");
        let program = TARGET
            .prepare(&program)
            .expect("this target must support the test program");
        assert_eq!(execute(&program), (0, expected.to_owned()), "{body}");
    }
}

/// The natural is a word still needed after the calls that narrow it, and
/// the branch's result is needed after the calls that print it.
#[test]
fn narrows_natural_in_one_arm() {
    let body = "  low = (List.repeat(0, n) is (\n    [] then U8.wrap(3)\n    \
                [first, *rest] then U8.wrap(n)\n  ))\n  host.println!(\"${low}\")";
    let program = read(&sized("", body)).expect("a program narrowing a natural");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(execute(&program), (0, "7\n".to_owned()));
}

#[test]
fn reads_zero_width_values() {
    let program = read(include_str!("../zero_width.fn")).expect("a program of zero-width values");
    let program = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    let expected = "0\n1 0 7 0\nzero\nbelow\n0 7\n322\n7\n0 0\n[0, 7, 0] 3 0 True\n\
                    [0] 1 0 True\n0 7 True\n0 0 True\n0 0\n";
    assert_eq!(execute(&program), (0, expected.to_owned()));
}

#[test]
fn counts_arguments() {
    let (mut program, main) = programs::program("main");
    let argument_count = programs::declare_argument_count(&mut program);
    let exit = TARGET.routines().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        let count = b.call_one(argument_count, &[]);
        b.call(exit, &[count]);
    });
    faun_machine::ir::validate(&program).unwrap();
    let results = execute_counts(&program, &[1, 4, 9]);
    assert_eq!(
        results
            .iter()
            .map(|(status, _)| *status)
            .collect::<Vec<_>>(),
        [1, 4, 9]
    );
}

/// Every block operation, at every length a target treats differently,
/// leaves what it means to, whether the target selects it or writes it out.
#[test]
fn runs_block_operations() {
    let program = TARGET
        .prepare(&programs::blocks::checked())
        .expect("every target must support block operations");
    assert_eq!(status(&program), 0);
}

/// Raw emission takes a prepared program. One that builds a list, as
/// counting the arguments does, is refused before it is prepared and runs
/// after: the crash first reported in #605 was a test emitting such a
/// program unprepared.
#[test]
fn emits_lists_only_once_prepared() {
    let program = read(LENGTH).expect("a program counting a list");
    assert!(TARGET.accepts(&program).is_err(), "{}", program.render());
    let prepared = TARGET
        .prepare(&program)
        .expect("every target must support this test program");
    TARGET.accepts(&prepared).expect("a prepared program");
    assert_eq!(status(&prepared), 5);
}
