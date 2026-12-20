//! Tests recognition through the frontend and the public Barb facts API.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::support;
use crate::support::Package;
use faun_machine::targets::Target;
use faun_x86_64_linux::X86_64_LINUX;

fn optimize_package(package: &Package) -> barb::Optimized {
    optimize_for(package, &X86_64_LINUX)
}

fn optimize_for(package: &Package, target: &dyn Target) -> barb::Optimized {
    let program =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(target)).unwrap();
    faun_driver::optimize(program, target)
}

#[test]
fn recognizes_rotations_by_equation() {
    for (modulus, recognized) in [(256, true), (1024, false)] {
        let package = Package::new(
            &format!("rotation-{modulus}"),
            &format!(
                r"
            turn : (Nat, Nat) -> Nat
            turn(value, amount) -> (
              moved = value * 2.pow(amount % 8)
              moved % 256 + moved / 256
            )
            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(turn(args.len() % {modulus}, args.len())))
            )
        "
            ),
        );
        let optimized = optimize_package(&package);
        let (program, facts) = (optimized.program(), optimized.facts());
        assert_eq!(
            program
                .function_ids()
                .any(|id| facts.rotation(id).is_some_and(|r| r.bits == 8)),
            recognized
        );
    }
}

fn bit_counts(package: &Package, target: &dyn Target) -> BTreeMap<String, barb::BitCount> {
    let optimized = optimize_for(package, target);
    let (program, facts) = (optimized.program(), optimized.facts());
    program
        .function_ids()
        .filter_map(|id| {
            let count = facts.bit_count(id)?;
            Some((program.name(program.function(id).name).to_owned(), count))
        })
        .collect()
}

const fn bit_count(count: barb::Count, bits: u16) -> barb::BitCount {
    barb::BitCount { count, bits }
}

fn every_bit_count() -> Package {
    let mut calls = String::new();
    for word in ["U8", "U16", "U32", "U64"] {
        for method in [
            "count_ones",
            "count_zeros",
            "trailing_zeros",
            "trailing_ones",
            "leading_zeros",
            "leading_ones",
        ] {
            write!(calls, " + {word}.wrap(n).{method}()").unwrap();
        }
    }
    Package::new(
        "every-bit-count",
        &format!(
            "main!(host) -> (\n  args = host.args!()\n  n = args.len()\n  host.exit!(U8.wrap(0{calls}))\n)"
        ),
    )
}

#[test]
fn recognizes_bit_counts_at_each_width() {
    use barb::Count::{LeadingZeros, Ones, TrailingZeros};
    let found = bit_counts(&every_bit_count(), &faun_wasm32_wasi::Wasm32Wasi);
    let mut expected = BTreeMap::new();
    for bits in [8, 16, 32, 64] {
        for (method, count) in [
            ("count_ones", Ones),
            ("trailing_zeros", TrailingZeros),
            ("leading_zeros", LeadingZeros),
        ] {
            expected.insert(format!("U{bits}.{method}"), bit_count(count, bits));
        }
    }
    // Each complement count counts the complement, so it is a call of a
    // recognized count and not a count of its own.
    assert_eq!(found, expected);
}

/// Recognition is by shape, so x86-64, whose baseline has `bsf` and `bsr` but
/// no `popcnt`, and the 6502, which has none, get the same counts. The
/// machine tier decides which counts become instructions.
#[test]
fn reports_same_counts_on_every_target() {
    let package = every_bit_count();
    let wasm = bit_counts(&package, &faun_wasm32_wasi::Wasm32Wasi);
    assert!(!wasm.is_empty());
    assert_eq!(bit_counts(&package, &X86_64_LINUX), wasm);
    assert_eq!(bit_counts(&package, &faun_mos6502::Mos6502Sim65), wasm);
}

#[test]
fn recognizes_written_bit_counts() {
    use barb::Count::{LeadingZeros, Ones, TrailingZeros};
    let package = Package::new(
        "own-bit-counts",
        r"
        weight : U32 -> Nat
        weight(x) -> (
          a = x - (x.shift_right(1) & 0x55555555)
          b = (a & 0x33333333) + (a.shift_right(2) & 0x33333333)
          c = (b + b.shift_right(4)) & 0x0f0f0f0f
          (c * 0x01010101).shift_right(24).to_nat()
        )

        lowest : U32 -> Nat
        lowest(x) -> weight((x - 1) & !x)

        clear_above : U16 -> Nat
        clear_above(x) -> (
          a = x | x.shift_right(8)
          b = a | a.shift_right(4)
          c = b | b.shift_right(2)
          d = c | c.shift_right(1)
          e = d - (d.shift_right(1) & 0x5555)
          f = (e.shift_right(2) & 0x3333) + (e & 0x3333)
          g = (f.shift_right(4) + f) & 0x0f0f
          16 - (0x0101 * g).shift_right(8).to_nat()
        )

        main!(host) -> (
          args = host.args!()
          n = args.len()
          host.exit!(U8.wrap(weight(U32.wrap(n)) + lowest(U32.wrap(n)) + clear_above(U16.wrap(n))))
        )
    ",
    );
    let found = bit_counts(&package, &faun_wasm32_wasi::Wasm32Wasi);
    assert_eq!(found.get("weight"), Some(&bit_count(Ones, 32)));
    assert_eq!(found.get("lowest"), Some(&bit_count(TrailingZeros, 32)));
    assert_eq!(found.get("clear_above"), Some(&bit_count(LeadingZeros, 16)));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each near miss written beside the arithmetic its body comes to"
)]
fn near_misses_run_their_bodies() {
    let count = |mask: &str, by: u32| {
        format!(
            "(
              a = x - (x.shift_right(1) & {mask})
              b = (a & 0x33333333) + (a.shift_right(2) & 0x33333333)
              c = (b + b.shift_right(4)) & 0x0f0f0f0f
              (c * 0x01010101).shift_right({by}).to_nat()
            )"
        )
    };
    let misses = [
        ("short_mask", count("0x55555554", 24)),
        ("wrong_byte", count("0x55555555", 16)),
        ("above_lowest", "U32.count_ones(!x & (x + 1))".to_owned()),
        (
            "short_smear",
            "(
              a = x | x.shift_right(1)
              b = a | a.shift_right(2)
              c = b | b.shift_right(4)
              32 - U32.count_ones(c | c.shift_right(8))
            )"
            .to_owned(),
        ),
        (
            "wrong_width",
            "(
              a = x | x.shift_right(1)
              b = a | a.shift_right(2)
              c = b | b.shift_right(4)
              d = c | c.shift_right(8)
              31 - U32.count_ones(d | d.shift_right(16))
            )"
            .to_owned(),
        ),
    ];
    let mut source = String::new();
    let mut sum = String::from("0");
    for (name, body) in &misses {
        writeln!(source, "{name} : U32 -> Nat\n{name}(x) -> {body}\n").unwrap();
        write!(sum, " + {name}(w)").unwrap();
    }
    source.push_str(
        "clearing : (U32, Nat) -> Nat
        clearing(x, n) if x == 0 then n
        clearing(x, n) -> clearing(x & (x - 1), n + 1)

        ",
    );
    write!(
        source,
        "main!(host) -> (\n  args = host.args!()\n  w = U32.wrap(args.len() + 0x57fff)\n  host.exit!(U8.wrap({sum} + clearing(w, 0)))\n)"
    )
    .unwrap();
    let package = Package::new("near-bit-counts", &source);
    let found = bit_counts(&package, &faun_wasm32_wasi::Wasm32Wasi);
    let names: Vec<_> = misses
        .iter()
        .map(|(name, _)| *name)
        .chain(["clearing"])
        .collect();
    for name in names {
        assert!(!found.contains_key(name), "{name}: {found:?}");
    }
    // With an argc of one, `w` is 0x58000.
    let w: u32 = 0x5_8000;
    let swar = |mask: u32, by: u32| {
        let a = w.wrapping_sub((w >> 1) & mask);
        let b = (a & 0x3333_3333) + ((a >> 2) & 0x3333_3333);
        let c = (b + (b >> 4)) & 0x0f0f_0f0f;
        c.wrapping_mul(0x0101_0101) >> by
    };
    let smeared = |steps: &[u32]| steps.iter().fold(w, |x, by| x | x >> by).count_ones();
    let expected = swar(0x5555_5554, 24)
        + swar(0x5555_5555, 16)
        + (!w & (w + 1)).count_ones()
        + (32 - smeared(&[1, 2, 4, 8]))
        + 31u32.saturating_sub(smeared(&[1, 2, 4, 8, 16]))
        + w.count_ones();
    assert_eq!(package.run(), expected % 256);
}

#[test]
fn float_sign_keeps_signed_zero() {
    for (left, found) in [("4.0", true), ("-0.0", false)] {
        let package = Package::new(
            &format!("float-sign-{found}"),
            &format!(
                r"
            answer : (F64, Nat) -> Bool
            answer(value, 0) -> ({left} - value).sign_bit()
            answer(value, n) -> answer(value, n - 1)
            main!(host) -> (
              args = host.args!()
              host.exit!(answer(F64.round_of_nat(args.len()), args.len()).select(1, 0))
            )
        "
            ),
        );
        let optimized = optimize_package(&package);
        let (program, facts) = (optimized.program(), optimized.facts());
        let recognized = (0..program.exprs_count())
            .any(|at| facts.float_comparison(barb::ExprId::at(at)).is_some());
        assert_eq!(recognized, found);
    }
}

/// A complete binary tree built from a seed, and summed eight times, each
/// pass mixing in its number: built once and read by a fold of its own.
const TREE: &str = r#"
    Tree : [Leaf(Nat), Node(Nat, Tree, Tree)].(
      new : (Nat, Nat) -> Tree
      new(0, seed) -> Leaf(seed % 1000)
      new(depth, seed) -> Node(seed % 1000, new(depth - 1, seed * 3 + 1), new(depth - 1, seed * 5 + 2))

      len : Tree -> Nat
      len(Leaf(_)) -> 1
      len(Node(_, left, right)) -> 1 + left.len() + right.len()

      sum : (Tree, Nat) -> Nat
      sum(Leaf(value), pass) -> value.xor(pass)
      sum(Node(value, left, right), pass) -> value.xor(pass) + left.sum(pass) + right.sum(pass)
    )

    main!(host) -> (
      args = host.args!()
      args.get(1).and_then(Nat.from_utf8) is Ok(depth) else return host.exit!(2)
      tree = Tree.new(depth, 12345)
      host.println!("${tree.len()}")
      host.println!("${List.range(8).map(|pass| tree.sum(pass)).sum()}")
      host.exit!(0)
    )
"#;

/// Binary trees made and checked, a node at a time, as the benchmarks game's
/// binary-trees does.
const CHECKED: &str = r#"
    Node : [Leaf, Node(Node, Node)]

    make : Nat -> Node
    make(0) -> Node(Leaf, Leaf)
    make(depth) -> Node(make(depth - 1), make(depth - 1))

    check : Node -> Nat
    check(Leaf) -> 0
    check(Node(left, right)) -> 1 + check(left) + check(right)

    main!(host) -> (
      args = host.args!()
      args.get(1).and_then(Nat.from_utf8) is Ok(depth) else return host.exit!(2)
      total = List.range(depth).map(|d| check(make(d))).sum()
      host.println!("${total}")
      host.exit!(0)
    )
"#;

fn tree_roles(name: &str, source: &str, target: &dyn Target) -> Vec<barb::TreeRole> {
    let package = Package::new(name, source);
    let program =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(target)).unwrap();
    let optimized = faun_driver::optimize(program, target);
    let (program, facts) = (optimized.program(), optimized.facts());
    program
        .function_ids()
        .map(|id| facts.tree_role(id))
        .collect()
}

#[test]
fn private_folds_need_no_tree() {
    for (name, source) in [("tree-roles-tree", TREE), ("tree-roles-checked", CHECKED)] {
        let roles = tree_roles(name, source, &X86_64_LINUX);
        assert!(!roles.contains(&barb::TreeRole::Builder), "{name}");
        assert!(!roles.contains(&barb::TreeRole::Reader), "{name}");
    }
}

#[test]
fn tree_facts_name_builder_and_reader() {
    // The small target keeps the loop over the tree.
    let roles = tree_roles("tree-roles-6502", TREE, &faun_mos6502::Mos6502Sim65);
    assert!(roles.contains(&barb::TreeRole::Builder));
    assert!(roles.contains(&barb::TreeRole::Reader));
}

#[test]
fn rewrites_float_doubling_early() {
    let package = Package::new(
        "float-doubling",
        r"
        twice : (F64, Nat) -> F64
        twice(value, 0) -> value * 2.0 + value
        twice(value, n) -> twice(value, n - 1)
        main!(host) -> (
          args = host.args!()
          host.print!(twice(F64.round_of_nat(args.len()), args.len()).inspect())
          host.exit!(0)
        )
    ",
    );
    let optimized = optimize_package(&package);
    let (program, facts) = (optimized.program(), optimized.facts());
    let function = program
        .functions()
        .iter()
        .find(|f| program.name(f.name) == "twice")
        .unwrap();
    let mut adds = 0;
    for expr in collect_expressions(program, function.body().unwrap()) {
        if let barb::Expr::Call(id, _) = expr
            && let Some(float) = facts.float(id)
        {
            assert_ne!(float.operation, barb::float::Operation::Mul);
            adds += usize::from(float.operation == barb::float::Operation::Add);
        }
    }
    assert!(adds >= 2);
}

fn collect_expressions(program: &barb::Program, body: barb::Body) -> Vec<barb::Expr> {
    let mut result = Vec::new();
    for id in program
        .bindings(body.bindings)
        .iter()
        .copied()
        .chain([body.tail])
    {
        let expr = program.expr(id);
        result.push(expr);
        if let barb::Expr::Match(_, arms) = expr {
            for arm in program.arms(arms) {
                result.extend(collect_expressions(program, arm.body));
            }
        }
    }
    result
}

#[derive(Clone, Copy)]
struct Spelling {
    faun: &'static str,
    barb: &'static str,
}

const fn spelled(faun: &'static str, barb: &'static str) -> Spelling {
    Spelling { faun, barb }
}

/// These cover every float operation the standard has, at both formats.
const FLOATS: [Spelling; 2] = [spelled("F64", "Binary64"), spelled("F32", "Binary32")];
const OPERATIONS: [Spelling; 10] = [
    spelled("add", "Add"),
    spelled("sub", "Sub"),
    spelled("mul", "Mul"),
    spelled("div", "Div"),
    spelled("sqrt", "Sqrt"),
    spelled("fma", "Fma"),
    spelled("round_even", "Integral(Even)"),
    spelled("floor", "Integral(Down)"),
    spelled("ceil", "Integral(Up)"),
    spelled("trunc", "Integral(Toward)"),
];
/// What only `F64` has, as `sin` and `cos` need it.
const WIDE_OPERATIONS: [Spelling; 1] = [spelled("product_error", "ProductError")];

/// The operations of the float spelled `float`.
fn operations(float: &str) -> impl Iterator<Item = Spelling> {
    let wide: &[Spelling] = if float == "F64" {
        &WIDE_OPERATIONS
    } else {
        &[]
    };
    OPERATIONS.into_iter().chain(wide.iter().copied())
}

/// An operation of a format, or `None` for the format's truncation.
struct Recognized {
    operation: Option<&'static str>,
    format: &'static str,
}

/// Each format's truncation of a pattern to its integer part's magnitude.
const TRUNCATIONS: [Spelling; 2] = [
    spelled("truncated64", "Binary64"),
    spelled("truncated32", "Binary32"),
];

fn every_float_operation() -> Package {
    Package::new(
        "every-float-operation",
        r"
        main!(host) -> (
          args = host.args!()
          n = args.len()
          wide = F64.round_of_nat(n)
          narrow = F32.round_of_nat(n)
          host.print!((wide + wide - wide * wide / wide).sqrt().fma(wide, wide).inspect())
          host.print!(wide.product_error(wide).inspect())
          host.print!(wide.round_even().floor().ceil().trunc().inspect())
          host.print!((narrow + narrow - narrow * narrow / narrow).sqrt().fma(narrow, narrow).inspect())
          host.print!(narrow.round_even().floor().ceil().trunc().inspect())
          host.print!(wide.integer_part().ok_or(0).inspect())
          host.print!(narrow.integer_part().ok_or(0).inspect())
          host.exit!(0)
        )
    ",
    )
}

fn reference_fingerprints() -> BTreeMap<u128, Recognized> {
    let package = every_float_operation();
    let targets: [&dyn Target; 4] = [
        &X86_64_LINUX,
        &faun_aarch64_macos::Aarch64Macos,
        &faun_wasm32_wasi::Wasm32Wasi,
        &faun_mos6502::Mos6502Sim65,
    ];
    let mut known = BTreeMap::new();
    for target in targets {
        let mut program =
            faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(target)).unwrap();
        barb::test_support::canonical(&mut program);
        record_standard(&program, &mut known);
    }
    known
}

/// Records the fingerprint of each of the standard's float operations and
/// truncations in `program` in `known`, with what it is recognized as.
fn record_standard(program: &barb::Program, known: &mut BTreeMap<u128, Recognized>) {
    for Spelling {
        faun: float,
        barb: format,
    } in FLOATS
    {
        for Spelling {
            faun: method,
            barb: operation,
        } in operations(float)
        {
            let recognized = Recognized {
                operation: Some(operation),
                format,
            };
            known.insert(
                fingerprint(program, &format!("{float}.{method}")),
                recognized,
            );
        }
    }
    for Spelling {
        faun: name,
        barb: format,
    } in TRUNCATIONS
    {
        let recognized = Recognized {
            operation: None,
            format,
        };
        known.insert(fingerprint(program, name), recognized);
    }
}

/// The fingerprint of the standard's definition called `name`.
fn fingerprint(program: &barb::Program, name: &str) -> u128 {
    let id = program
        .function_ids()
        .find(|&id| program.name(program.function(id).name) == name)
        .unwrap_or_else(|| panic!("the standard has no `{name}`"));
    barb::test_support::fingerprint(program, id)
        .unwrap_or_else(|| panic!("`{name}` has no fingerprint"))
}

fn reference_table() -> String {
    let mut table = String::from(
        "//! Written by `FAUN_BLESS=1 cargo nextest run -p faun --test compiler barb_recognition`\n\
         //! from the standard's float operations, as the code of each comes to after\n\
         //! canonicalizing. Do not edit by hand.\n\n\
         use super::Known;\n\
         use crate::float::{Float, Format, Operation, Rounding};\n\n\
         pub(super) const KNOWN: &[(u128, Known)] = &[\n",
    );
    for (print, Recognized { operation, format }) in reference_fingerprints() {
        let digits = format!("{print:032x}");
        let print = digits
            .as_bytes()
            .chunks(4)
            .map(|chunk| std::str::from_utf8(chunk).unwrap())
            .collect::<Vec<_>>()
            .join("_");
        let operation = operation.map(|operation| operation.replace('(', "(Rounding::"));
        match operation {
            Some(operation) => writeln!(
                table,
                "    (\n        0x{print},\n        Known::Float(Float {{\n            operation: Operation::{operation},\n            format: Format::{format},\n        }}),\n    ),"
            ),
            None => writeln!(
                table,
                "    (\n        0x{print},\n        Known::Truncation(Format::{format}),\n    ),"
            ),
        }
        .unwrap();
    }
    table.push_str("];\n");
    table
}

#[test]
fn float_table_matches_standard() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../barb/src/floats/known.rs");
    let table = reference_table();
    if std::env::var_os("FAUN_BLESS").is_some_and(|value| value != "0") {
        std::fs::write(&path, &table).unwrap();
        return;
    }
    assert!(
        std::fs::read_to_string(&path).unwrap() == table,
        "the standard's float code changed: run `just bless` and read the diff"
    );
}

const STALE: &str = "Barb's table of the standard's float code (crates/barb/src/floats/known.rs) \
     is stale, so this operation would run as the software routine on x86-64: \
     run `just bless` (FAUN_BLESS=1 cargo nextest run -p faun --test compiler \
     barb_recognition::float_table_matches_standard) and read the diff";

fn program_calling(float: &str, method: &str) -> Package {
    let expression = if matches!(method, "sqrt" | "round_even" | "floor" | "ceil" | "trunc") {
        format!("x.{method}()")
    } else if method == "fma" {
        "x.fma(x, x)".to_owned()
    } else if method == "product_error" {
        "x.product_error(x)".to_owned()
    } else {
        let symbol = match method {
            "add" => "+",
            "sub" => "-",
            "mul" => "*",
            _ => "/",
        };
        format!("x {symbol} x")
    };
    Package::new(
        &format!("float-{float}-{method}"),
        &format!(
            r"
        main!(host) -> (
          args = host.args!()
          x = {float}.round_of_nat(args.len())
          host.print!(({expression}).inspect())
          host.exit!(0)
        )
    "
        ),
    )
}

/// Without this test, a library edit that changes a routine's code without
/// blessing the table would silently leave float code on the software
/// routines.
#[test]
fn recognizes_every_float_operation() {
    for Spelling {
        faun: float,
        barb: format,
    } in FLOATS
    {
        for Spelling {
            faun: method,
            barb: operation,
        } in operations(float)
        {
            let name = format!("{float}.{method}");
            let optimized = optimize_package(&program_calling(float, method));
            let (program, facts) = (optimized.program(), optimized.facts());
            // A recognized definition is never inlined, so one swept from a
            // program that calls it was not recognized either.
            let recognized = program
                .function_ids()
                .find(|&id| program.name(program.function(id).name) == name)
                .and_then(|id| facts.float(id))
                .unwrap_or_else(|| panic!("`{name}` is not recognized: {STALE}"));
            assert_eq!(
                format!("{:?}", recognized.operation),
                operation,
                "{name}: {STALE}"
            );
            assert_eq!(
                format!("{:?}", recognized.format),
                format,
                "{name}: {STALE}"
            );
        }
    }
}

/// The conversions of a program naming `cases` in turn, the last also what
/// a number past them all becomes.
fn tag_conversions(name: &str, cases: &[(&str, u32)]) -> Vec<barb::TagConversion> {
    let (mut index, mut at) = (String::new(), String::new());
    for (case, number) in cases {
        writeln!(index, "index({case}) -> {number}").unwrap();
        writeln!(at, "at({number}) -> {case}").unwrap();
    }
    let source = format!(
        r"
Note : [A, B, C, D, E, F, G, H]

index : Note -> Nat
{index}
at : Nat -> Note
{at}at(_) -> H

main!(host) -> (
  args = host.args!()
  host.exit!(U8.wrap(index(at(args.len())) + index(at(args.len() + 3))))
)
"
    );
    let optimized = optimize_package(&Package::new(name, &source));
    let (program, facts) = (optimized.program(), optimized.facts());
    program
        .function_ids()
        .filter_map(|id| facts.tag_conversion(id))
        .collect()
}

#[test]
fn recognizes_cases_numbered_in_order() {
    let mut cases: Vec<_> = ["A", "B", "C", "D", "E", "F", "G", "H"]
        .into_iter()
        .zip(0..)
        .collect();
    let found = tag_conversions("notes-in-order", &cases);
    let (number, constructor) = (
        barb::TagConversion::Number,
        barb::TagConversion::Constructor { named: 8, past: 7 },
    );
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(
        found.contains(&number) && found.contains(&constructor),
        "{found:?}"
    );
    (cases[2].1, cases[3].1) = (3, 2);
    assert_eq!(tag_conversions("notes-out-of-order", &cases), []);
}

const WILDCARDS: &str = r#"
Note : [A, B, C, D, E, F, G, H]

at : Nat -> Note
at(0) -> A
at(1) -> B
at(2) -> C
at(3) -> D
at(4) -> E
at(5) -> F
at(6) -> G
at(_) -> H

index : Note -> Nat
index(A) -> 0
index(B) -> 1
index(C) -> 2
index(D) -> 3
index(E) -> 4
index(F) -> 5
index(G) -> 6
index(H) -> 7

named : Note -> Nat
named(C) -> 100
named(G) -> 200
named(_) -> 300

weighed : Note -> Nat
weighed(C) -> 100
weighed(G) -> 200
weighed(other) -> index(other) * 3 + 1

main!(host) -> (
  args = host.args!()
  from = args.len()
  host.println!("${List.range(9).map(|n| named(at(from + n - 1)))} ${List.range(9).map(|n| weighed(at(from + n - 1)))}")
  host.exit!(0)
)
"#;

/// Arms a wildcard stands for are one, but not where they differ by which
/// case each knows it is of.
#[test]
fn wildcard_arms_keep_their_cases() {
    let package = Package::new("wildcard-arms", WILDCARDS);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(
        ran.stdout.trim(),
        "[300, 300, 100, 300, 300, 300, 200, 300, 300] [1, 4, 100, 10, 13, 16, 200, 22, 22]"
    );
}

const OWN_NATURAL: &str = r#"
Count : [None, More(Count)]

of_nat : Nat -> Count
of_nat(0) -> None
of_nat(n) -> More(of_nat(n - 1))

to_nat : Count -> Nat
to_nat(None) -> 0
to_nat(More(n)) -> 1 + to_nat(n)

doubled : Count -> Nat
doubled(None) -> 0
doubled(More(n)) -> 2 + doubled(n)

from_one : Count -> Nat
from_one(None) -> 1
from_one(More(n)) -> 1 + from_one(n)

halved : Nat -> Count
halved(0) -> None
halved(1) -> None
halved(n) -> More(halved(n - 2))

main!(host) -> (
  args = host.args!()
  count = of_nat(args.len() + 6)
  host.println!("${to_nat(count)} ${doubled(count)} ${from_one(count)} ${to_nat(halved(to_nat(count)))}")
  host.exit!(0)
)
"#;

/// Only a walk answering one unit for each unit it reads, from zero, is the
/// number it was passed.
#[test]
fn recognizes_naturals_rebuilt_as_another_type() {
    let package = Package::new("own-natural", OWN_NATURAL);
    let optimized = optimize_package(&package);
    let (program, facts) = (optimized.program(), optimized.facts());
    let conversions: Vec<_> = program
        .function_ids()
        .filter_map(|id| facts.tag_conversion(id))
        .collect();
    assert_eq!(conversions, [barb::TagConversion::Natural; 2]);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout.trim(), "7 14 8 3");
}

const COMPARISONS: &str = r#"
Note : [A, B, C, D].(
  equals : (Note, Note) -> Bool
)

at : Nat -> Note
at(0) -> A
at(1) -> B
at(2) -> C
at(_) -> D

same : (Note, Note) -> Bool
same(A, A) -> True
same(B, B) -> True
same(C, C) -> True
same(D, D) -> True
same(_, _) -> False

differs : (Note, Note) -> Bool
differs(left, right) -> left != right

close : (Note, Note) -> Bool
close(A, B) -> True
close(A, A) -> True
close(B, B) -> True
close(C, C) -> True
close(D, D) -> True
close(_, _) -> False

main!(host) -> (
  args = host.args!()
  from = args.len()
  pairs = List.range(5).map(|n| (at(from + n - 1), at((n * 2 + 1) % 5)))
  host.println!("${pairs.map(|(l, r)| same(l, r))} ${pairs.map(|(l, r)| differs(l, r))} ${pairs.map(|(l, r)| close(l, r))}")
  host.exit!(0)
)
"#;

/// `same` and the equality `differs` negates compare two cases; `close`
/// also holds of two different ones, and runs its body.
#[test]
fn recognizes_comparisons_of_cases() {
    let package = Package::new("compared-cases", COMPARISONS);
    let optimized = optimize_package(&package);
    let (program, facts) = (optimized.program(), optimized.facts());
    let compared: Vec<&str> = program
        .function_ids()
        .filter(|&id| {
            matches!(
                facts.tag_conversion(id),
                Some(barb::TagConversion::Same { .. })
            )
        })
        .map(|id| program.name(program.function(id).name))
        .collect();
    assert!(compared.contains(&"same"), "{compared:?}");
    assert!(compared.contains(&"Note.equals"), "{compared:?}");
    assert!(!compared.contains(&"close"), "{compared:?}");
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(
        ran.stdout.trim(),
        "[False, False, False, False, True] [True, True, True, True, False] [True, False, False, False, True]"
    );
}

/// Narrowing that has not settled can leave a definition's parameter
/// bounds short of what a call passes it: here what is reversed onto,
/// which grows a byte at a time to the text's length. Every call passes
/// what its callee's bounds hold.
#[test]
fn every_call_passes_what_its_callee_holds() {
    let package = Package::new(
        "unsettled",
        r#"
            spin : Nat -> Nat
            spin(n) -> spin(n)

            main!(host) -> (
              host.println!("a line of text a good deal longer than eight bytes")
              host.println!(spin(3).inspect())
              host.exit!(0)
            )
        "#,
    );
    let program =
        faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
            .unwrap();
    let target = faun_machine::ir::barb_target(&program, &X86_64_LINUX.routines());
    let optimized = faun_driver::optimize(program, &X86_64_LINUX);
    assert_eq!(barb::test_support::unheld_call(&optimized, &target), None);
}

/// A call in code never reached passes nothing, so what its other
/// arguments are said to hold is not held against its callee: a case of
/// `T1` never built, whose text printing it escapes, and a list of more
/// elements than any can have, flattened.
#[test]
fn calls_never_reached_pass_nothing() {
    let never_built = r#"
        T0 : [A0(Nat), C0(T0, Str)].(
          inspect : T0 -> Str
        )

        T1 : [A1(List(Bool)), B1(Str), D1(T1, T1)].(
          inspect : T1 -> Str
        )

        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
          built = C0(A0(n), "abc")
          host.println!("${built}")
          walked = D1(A1([]), A1(List.range(n).map(|x| False)))
          host.println!("${walked}")
          host.exit!(0)
        )
    "#;
    let too_long = r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
          l = (n is (
            140737488355328 then [List.range(n).map(|x| "abc")].flatten()
            _ then []
          ))
          host.println!(l.first().ok_or("none"))
          host.exit!(0)
        )
    "#;
    for source in [never_built, too_long] {
        let package = Package::new("unreached", source);
        let program =
            faun_frontend::lower_to_barb(&package.entry(), &faun_driver::platform(&X86_64_LINUX))
                .unwrap();
        let target = faun_machine::ir::barb_target(&program, &X86_64_LINUX.routines());
        let optimized = faun_driver::optimize(program, &X86_64_LINUX);
        assert_eq!(barb::test_support::unheld_call(&optimized, &target), None);
    }
}

/// Each walk's name, equations, the two lists it is called with, and
/// whether it passes over their common prefix.
const WALKS: [(&str, &str, &str, bool); 4] = [
    (
        "order",
        r"
        walk : (List(U8), List(U8)) -> Order
        walk([], []) -> Eq
        walk([], [_, *]) -> Lt
        walk([_, *], []) -> Gt
        walk([a, *left], [b, *right]) -> after(a.cmp(b), left, right)

        after : (Order, List(U8), List(U8)) -> Order
        after(Eq, left, right) -> walk(left, right)
        after(decided, _, _) -> decided
        ",
        "input.stdin.take(3), input.stdin.drop(3)",
        true,
    ),
    (
        "equal",
        r"
        walk : (List(U8), List(U8)) -> Bool
        walk([], []) -> True
        walk([x, *left], [y, *right]) if x == y then walk(left, right)
        walk(_, _) -> False
        ",
        "input.stdin.take(3), input.stdin.drop(3)",
        true,
    ),
    (
        "counted",
        r"
        walk : (List(U8), List(U8)) -> Nat
        walk([x, *left], [y, *right]) if x == y then 1 + walk(left, right)
        walk(_, _) -> 0
        ",
        "input.stdin.take(3), input.stdin.drop(3)",
        false,
    ),
    (
        "unequal",
        r"
        walk : (List(U8), List(U8)) -> Nat
        walk([x, *left], [y, *right]) if x != y then walk(left, right)
        walk(_, _) -> 0
        ",
        "input.stdin.take(3), input.stdin.drop(3)",
        false,
    ),
];

/// A function of two sequences passes over their common first elements
/// only where equal first elements lead to the call on both rests and
/// nothing else.
#[test]
fn recognizes_walks_past_common_prefixes() {
    for (name, source, lists, recognized) in WALKS {
        let package = Package::new(
            &format!("prefix-{name}"),
            &format!(
                r#"
            {source}
            app : {{stdin: List(U8), *}} -> Str
            app(input) -> "${{walk({lists})}}"

            main!(host) -> host.run_stdin!(app)
            "#
            ),
        );
        let optimized = optimize_package(&package);
        let (program, facts) = (optimized.program(), optimized.facts());
        let walks: Vec<_> = program
            .function_ids()
            .filter(|&id| program.name(program.function(id).name).starts_with("walk"))
            .map(|id| facts.skips_common_prefix(id))
            .collect();
        assert!(!walks.is_empty(), "{name}: walk is called");
        assert!(walks.iter().all(|&walk| walk == recognized), "{name}");
    }
}

#[test]
fn a_scalar_choice_can_combine_children_but_must_not_skip_them() {
    for (combine, keeps_tree) in [
        ("height(a).max(height(b)).max(height(c))", false),
        ("if height(a) == 0 then height(b) else height(c)", true),
    ] {
        let package = Package::new(
            "columns",
            &format!(
                r"
            Page : [Text(Nat), Bold(Page), Columns(Page, Page, Page)]
            page : (Nat, Nat) -> Page
            page(0, x) -> Text(x)
            page(n, x) -> if x % 2 == 0 then Bold(page(n - 1, x + 1))
              else Columns(page(n - 1, x), page(n - 1, x + 1), page(n - 1, x))

            height : Page -> Nat
            height(Text(x)) -> x
            height(Bold(a)) -> height(a) + 1
            height(Columns(a, b, c)) -> {combine}

            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(height(page(args.len(), 1))))
            )
        "
            ),
        );
        let optimized = optimize_package(&package);
        let built = optimized
            .program()
            .function_ids()
            .any(|id| optimized.facts().tree_role(id) == barb::TreeRole::Builder);
        assert_eq!(built, keeps_tree, "{combine}");
    }
}

#[test]
fn recursive_folds_share_a_walk_with_fixed_keys() {
    let pair = "xs.map(.score(2)).sum() + 3 * xs.map(.score(5)).sum()";
    let counted = "List.range(3).map(|i| xs.map(.score(i)).sum()).sum()";
    for (key, expression, width, answer) in [
        ("key", pair, Some(2), 32),
        ("key", counted, Some(3), 25),
        ("key + 1", pair, None, 40),
    ] {
        let package = Package::new(
            &format!("forest-{answer}"),
            &format!(
                r"
                Node : [Leaf(Nat), Fork(List(Node))].(
                  score : (Node, Nat) -> Nat
                  score(Leaf(x), key) -> x.xor(key)
                  score(Fork(xs), key) -> 1 + xs.map(.score({key})).sum()
                )
                main!(host) -> (
                  args = host.args!()
                  xs = args.map(|_| Fork([Leaf(args.len()), Fork([Leaf(4)])]))
                  host.exit!(U8.wrap({expression}))
                )
                "
            ),
        );
        let optimized = optimize_package(&package);
        let p = optimized.program();
        assert_eq!(
            p.function_ids()
                .find(|&id| p.name(p.function(id).name) == "forest")
                .map(|id| p.params(id).len() - 1),
            width
        );
        assert_eq!(package.run(), answer);
    }
}

#[test]
fn recursive_sums_keep_each_seed_once() {
    // Both the child and its caller must use the result as a summand.
    for (child, caller, width, answer) in [
        ("1 +", "", 1, 76),
        ("2 *", "", 3, 203),
        ("1 +", "2 *", 3, 152),
    ] {
        let package = Package::new(
            &format!("recursive-sum-{answer}"),
            &format!(
                r"
                Node : [Leaf(Nat), Fork(List(Node))].(
                  score : (Node, Nat) -> Nat
                  score(Leaf(x), key) -> x.xor(key)
                  score(Fork(xs), key) -> {child} xs.map(.score(key)).fold(7, |a, n| a + n)
                )
                main!(host) -> (
                  args = host.args!()
                  xs = args.map(|_| Fork([Leaf(args.len()), Fork([Leaf(4)])]))
                  sum = List.range(3).map(|i| {caller} xs.map(.score(i)).fold(3, |a, n| a + n)).sum()
                  host.println!(sum.inspect())
                  host.exit!(0)
                )
                "
            ),
        );
        let optimized = optimize_package(&package);
        let p = optimized.program();
        let worker = p
            .function_ids()
            .find(|&id| p.name(p.function(id).name) == "forest")
            .unwrap();
        assert_eq!(p.params(worker).len() - 1, width);
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, format!("{answer}\n"));
    }
}

#[test]
fn recursive_maps_compose_only_through_private_children() {
    for (extra, scale, answer, fused) in [
        ("0", "n * k", 92, true),
        ("0", "n * k + children.map(total).sum()", 100, false),
        ("total(a)", "n * k", 105, false),
        ("total(tree)", "n * k", 97, true),
    ] {
        let package = composed_tree(extra, scale, answer);
        let optimized = optimize_package(&package);
        let p = optimized.program();
        let combined = p.function_ids().any(|id| {
            p.name(p.function(id).name)
                .starts_with("transform_children")
        });
        assert_eq!(combined, fused, "{answer}");
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, format!("{answer}\n"));
    }
}

fn composed_tree(extra: &str, scale: &str, answer: u32) -> Package {
    Package::new(
        &format!("compose-{answer}"),
        &format!(
            r"
            Tree : {{children: List(Tree), n: Nat}}
            grow : (Tree, Nat) -> Tree
            grow(Tree({{children, n}}), k) -> (
              next = k + 1
              Tree({{children: children.map(|c| grow(c, next)), n: n + k}})
            )
            scale : (Tree, Nat) -> Tree
            scale(Tree({{children, n}}), k) -> (
              next = n + k
              Tree({{children: children.map(|c| scale(c, next)), n: {scale}}})
            )
            total : Tree -> Nat
            total(Tree({{children, n}})) -> n + children.map(total).sum()
            main!(host) -> (
              args = host.args!()
              leaf = Tree({{children: [], n: args.len()}})
              tree = Tree({{children: [leaf, leaf], n: 3}})
              a = grow(tree, 2)
              b = scale(a, 4)
              host.println!((total(b) + {extra}).inspect())
              host.exit!(0)
            )
            "
        ),
    )
}

#[test]
fn recursive_transform_fold_keeps_seed_and_sibling_order() {
    for (i, (step, answer, fused)) in [
        ("children.map(score).sum()", 22, true),
        ("children.map(score).fold(1, |a, x| a + x)", 26, true),
        ("children.map(score).sum() * 2", 45, true),
        ("digits(children.map(score))", 170, true),
        ("children.map(score).fold(1, |a, x| a * 10 + x)", 170, true),
        ("digits(children.map(score)) + children.len()", 173, false),
        ("children.map(score).fold(n, |a, x| a * 10 + x)", 303, false),
    ]
    .into_iter()
    .enumerate()
    {
        let package = scoring_tree(i, step);
        let optimized = optimize_package(&package);
        let p = optimized.program();
        let combined = p.function_ids().any(|id| {
            p.name(p.function(id).name)
                .starts_with("transform_fold_children")
        });
        assert_eq!(combined, fused, "{step}");
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, format!("{answer}\n"));
    }
}

#[test]
fn signed_tree_sum_passes_one_total_through_children() {
    let package = Package::new(
        "signed-tree-sum",
        r"
        Tree : {children: List(Tree), n: Nat}
        bump : Tree -> Tree
        bump(Tree({children, n})) -> Tree({children: children.map(bump), n: n + 1})
        score : Tree -> Int
        score(Tree({children, n})) -> (if n == 2 then -1 else Int.of_nat(n)) + children.map(score).sum()
        build : (Tree, Nat) -> Tree
        build(t, 0) -> t
        build(t, k) -> Tree({children: [build(t, k - 1), t], n: k})
        main!(host) -> (
          args = host.args!()
          tree = bump(build(Tree({children: [], n: 4}), args.len()))
          s = score(tree)
          host.println!(s.inspect())
          host.println!(tree.children.len().inspect())
          host.exit!(0)
        )
    ",
    );
    let optimized = optimize_package(&package);
    let p = optimized.program();
    let worker = p
        .function_ids()
        .find(|&id| {
            p.name(p.function(id).name)
                .starts_with("transform_fold_children")
        })
        .unwrap();
    let expressions = collect_expressions(p, p.function(worker).body().unwrap());
    assert!(expressions.iter().any(|e| matches!(*e, barb::Expr::Call(id,args) if id == worker && p.atoms(args)[1].0.index() == 1)));
    let run = support::run_file(&package.entry(), &[]);
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "9\n2\n");
}

fn scoring_tree(index: usize, step: &str) -> Package {
    Package::new(
        &format!("score-{index}"),
        &format!(
            r"
        Tree : {{children: List(Tree), n: Nat}}
        bump : Tree -> Tree
        bump(Tree({{children, n}})) -> Tree({{children: children.map(bump), n: n + 1}})
        digits : List(Nat) -> Nat
        digits(xs) -> xs.fold(1, |acc, x| acc * 10 + x)
        score : Tree -> Nat
        score(Tree({{children, n}})) -> n + {step}
        total : Tree -> Nat
        total(Tree({{children, n}})) -> n + children.map(total).sum()
        build : (Tree, Nat) -> Tree
        build(t, 0) -> t
        build(t, k) -> Tree({{children: [build(t, k - 1)], n: k}})
        main!(host) -> (
          a = Tree({{children: [], n: 2}})
          b = Tree({{children: [], n: 3}})
          args = host.args!()
          tree = Tree({{children: [a, b], n: args.len()}})
          args = host.args!()
          next = bump(build(tree, args.len()))
          s = score(next)
          host.println!((s + total(next)).inspect())
          host.exit!(0)
        )
    "
        ),
    )
}

const RECURSIVE_CHILDREN: &str = r"
        Tree : {children: List(Tree), n: Nat}
        build : (Nat,Nat) -> (Nat,Tree)
        build(depth,n) -> (
          width = if depth == 0 then 0 else 1 + n % 3
          (after, children) = List.range(width).map_accum(n + 1, |i, x| build(depth - 1, i + x))
          (after, Tree({children, n}))
        )
        score : Tree -> Nat
        score(Tree({children, n})) -> n + children.map(score).sum()
        main!(host) -> (
          args = host.args!()
          (n, tree) = build(args.len(), 1)
          host.println!((n + score(tree)).inspect())
          host.exit!(0)
        )
    ";

#[test]
fn only_whole_child_lists_can_use_the_header_length() {
    for (stored, whole) in [
        ("children", true),
        ("children.drop(1)", false),
        ("children.take(1)", false),
        ("if n % 2 == 0 then children else children.drop(1)", false),
    ] {
        let source = RECURSIVE_CHILDREN
            .replace("args.len()", "args.len() + 3")
            .replace(
                "(after, Tree({children, n}))",
                &format!("(after, Tree({{children: {stored}, n}}))"),
            );
        let package = Package::new("child-slice", &source);
        let entry = package.entry();
        let report = support::faun(&["report", "--runtime"], &entry, &[], b"");
        assert_eq!(report.status, Some(0), "{}", report.stderr);
        assert_eq!(
            report.stdout.contains("whole child buffer"),
            whole,
            "{stored}"
        );
        let expected = support::run_file(&entry, &[]);
        assert_eq!(expected.status, 0);
        for target in ["x86_64-linux", "wasm32-wasi"] {
            let run = support::faun(&["run", "--target", target], &entry, &[], b"");
            assert_eq!(run.status, Some(0), "{}", run.stderr);
            assert_eq!(run.stdout, expected.written, "{stored} on {target}");
        }
    }
}

#[test]
fn recursive_children_keep_their_own_count() {
    let package = Package::new("recursive-count", RECURSIVE_CHILDREN);
    let optimized = optimize_package(&package);
    let (program, facts) = (optimized.program(), optimized.facts());
    let tree = program
        .types()
        .iter()
        .position(|ty| program.name(ty.name) == "Tree")
        .unwrap();
    let ctor = program.ctor_at(<barb::TypeId as barb::index::Id>::at(tree), 0);
    assert_eq!(
        facts.field_bounds(program, ctor, 0),
        barb::Bounds {
            low: 0,
            high: Some(3)
        }
    );
    assert!(
        program
            .function_ids()
            .any(|id| facts.counted_builder(id).is_some())
    );
}

#[test]
fn a_skipped_append_is_not_a_counted_builder() {
    let package = Package::new(
        "skipped-append",
        r"
        collect : (Nat, Nat, List(Nat)) -> (Nat, List(Nat))
        collect(0, n, xs) -> (n, xs)
        collect(k, n, xs) -> if n % 2 == 0 then collect(k - 1, n + 1, xs)
          else collect(k - 1, n + 1, xs.append(n))
        main!(host) -> (
          args = host.args!()
          (n, xs) = collect(args.len(), 0, [])
          host.println!((n + xs.sum()).inspect())
          host.exit!(0)
        )
    ",
    );
    let optimized = optimize_package(&package);
    let program = optimized.program();
    let collect = program
        .function_ids()
        .find(|&id| program.name(program.function(id).name) == "collect")
        .unwrap();
    assert_eq!(optimized.facts().counted_builder(collect), None);
}

#[test]
fn indexed_overwrite_needs_the_original_suffix() {
    for (at, placed) in [("i", true), ("i - 1", false)] {
        let package = Package::new(
            "indexed-overwrite",
            &format!(
                "
            app(input) -> (
              xs = input.stdin
              n = xs.get(0).ok_or(0).to_nat()
              ys = List.range(n).map(|i| if i % 2 == 0 then xs.get({at}).ok_or(99) else 42)
              [ys, xs].inspect()
            )
            main!(host) -> host.run_stdin!(app)
            "
            ),
        );
        let optimized = optimize_package(&package);
        let p = optimized.program();
        assert_eq!(
            p.function_ids()
                .any(|id| p.name(p.function(id).name).contains(".overwrite")),
            placed
        );
        let program = package.compile();
        for xs in [&[][..], &[0], &[1], &[2, 3, 5], &[3, 8, 7], &[5, 9, 4]] {
            let result = program.count_calls(xs);
            let count = usize::from(xs.first().copied().unwrap_or(0));
            let ys: Vec<_> = (0..count)
                .map(|i| {
                    let index = if placed { i } else { i.saturating_sub(1) };
                    if i % 2 == 0 {
                        *xs.get(index).unwrap_or(&99)
                    } else {
                        42
                    }
                })
                .collect();
            assert_eq!(result.status, 0);
            assert_eq!(result.written.trim(), format!("[{ys:?}, {xs:?}]"));
        }
    }
}

const PRIVATE_TREE: &str = r#"
        Tree : [Leaf(U8), Group(Tree), Branch(Tree, Tree)].(
          folded : Tree -> Result(Nat, [Left, Right, Short])
          folded(Leaf(0)) -> Err(Left)
          folded(Leaf(1)) -> Err(Right)
          folded(Leaf(n)) -> Ok(n.to_nat())
          folded(Group(inner)) -> inner.folded()
          folded(Branch(a, b)) -> Ok(a.folded()? + b.folded()?)
        )
        parse : List(U8) -> Result((Tree, List(U8)), [Left, Right, Short])
        parse([]) -> Err(Short)
        parse([254, *xs]) -> (
          (a, xs) = parse(xs)?
          Ok((Group(a), xs))
        )
        parse([255, *xs]) -> (
          (a, xs) = parse(xs)?
          (b, xs) = parse(xs)?
          Ok((Branch(a, b), xs))
        )
        parse([n, *xs]) -> Ok((Leaf(n), xs))

        main!(host) -> (
          read = host.stdin.read_to_end!()
          result = parse(read.ok_or([])) is (
            Ok((tree, [])) then tree.folded().inspect()
            _ then "bad"
          )
          host.print!(result)
          host.exit!(0)
        )
    "#;

#[test]
fn private_tree_fold_preserves_parser_and_child_error_order() {
    let package = Package::new("private-fold", PRIVATE_TREE);
    let optimized = optimize_package(&package);
    let p = optimized.program();
    assert!(
        p.function_ids()
            .any(|id| p.name(p.function(id).name) == "parse.fold")
    );
    assert!(
        !p.function_ids()
            .any(|id| p.name(p.function(id).name) == "Tree.folded.Group")
    );
    let program = package.compile();
    for (bytes, expected) in [
        (&[][..], "bad"),
        (&[3], "Ok(3)"),
        (&[254, 254, 3], "Ok(3)"),
        (&[254, 1], "Err(Right)"),
        (&[255, 0, 1], "Err(Left)"),
        (&[255, 1, 0], "Err(Right)"),
        (&[255, 0], "bad"),
        (&[255, 2, 255, 4, 5], "Ok(11)"),
        (&[255, 0, 1, 2], "bad"),
    ] {
        let ran = program.run(bytes);
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, expected);
    }
}

#[test]
fn a_second_tree_match_keeps_the_original_tree() {
    let source = PRIVATE_TREE.replace(
        "tree.folded().inspect()",
        "(if tree is Leaf(_) then \"leaf\" else tree.folded().inspect())",
    );
    let package = Package::new("second-reader", &source);
    let optimized = optimize_package(&package);
    let p = optimized.program();
    assert!(
        !p.function_ids()
            .any(|id| p.name(p.function(id).name) == "parse.fold")
    );
    assert_eq!(package.compile().run(&[3]).written, "leaf");
}

#[test]
fn a_tree_fold_passes_state_in_reader_order_and_keeps_shared_children() {
    for (children, fused, expected) in [
        ("Branch(left, build(n - 1, x + 1))", true, "3221\n"),
        ("Branch(left, left)", false, "1111\n"),
    ] {
        let package = Package::new(
            "tree-state",
            &format!(
                r"
            Tree : [Tip(Nat), Branch(Tree, Tree)]

            build : (Nat, Nat) -> Tree
            build(0, x) -> Tip(x)
            build(n, x) -> (
              left = build(n - 1, x)
              {children}
            )

            visit : (Tree, Nat) -> Nat
            visit(Tip(n), state) -> state * 10 + n
            visit(Branch(a, b), state) -> visit(a, visit(b, state))

            main!(host) -> host.run_stdin!(|input| visit(build(input.stdin.len(), 1), 0).inspect())
        "
            ),
        );
        let optimized = optimize_package(&package);
        let p = optimized.program();
        let found = p
            .function_ids()
            .any(|id| p.name(p.function(id).name) == "build+visit");
        assert_eq!(found, fused, "{children}");
        assert_eq!(package.compile().run(&[0, 0]).written, expected);
    }
}

/// The standard's truncation of each format is recognized.
#[test]
fn recognizes_the_standard_truncation() {
    for Spelling {
        faun: name,
        barb: format,
    } in TRUNCATIONS
    {
        let float = if format == "Binary32" { "F32" } else { "F64" };
        let package = Package::new(
            &format!("truncation-{float}"),
            &format!(
                r"
            main!(host) -> (
              x = {float}.round_of_nat(host.args!().len()) / 3.0
              host.print!(x.integer_part().ok_or(0).inspect())
              host.exit!(0)
            )
        "
            ),
        );
        let optimized = optimize_package(&package);
        let (program, facts) = (optimized.program(), optimized.facts());
        let recognized = program
            .function_ids()
            .find(|&id| program.name(program.function(id).name) == name)
            .and_then(|id| facts.truncation(id))
            .unwrap_or_else(|| panic!("`{name}` is not recognized: {STALE}"));
        assert_eq!(format!("{recognized:?}"), format, "{name}: {STALE}");
    }
}

/// A definition that answers the shape of a truncation by other code is
/// not recognized as one.
#[test]
fn declines_code_shaped_like_a_truncation() {
    let lookalike = Package::new(
        "truncation-lookalike",
        r"
        # Rounds a magnitude of one half or more up, where the standard cuts.
        cut : F32 -> Nat
        cut(x) -> (
          bits = x.to_bits().to_nat()
          field = bits / 8388608 % 256
          if field == 255 | field < 126 return 0
          mantissa = bits % 8388608 + 8388608
          if field >= 150 then mantissa * 2.pow(field - 150)
          else (mantissa + 2.pow(149 - field)) / 2.pow(150 - field)
        )
        main!(host) -> (
          host.print!(cut(F32.round_of_nat(host.args!().len()) / 3.0).inspect())
          host.exit!(0)
        )
    ",
    );
    let optimized = optimize_package(&lookalike);
    let (program, facts) = (optimized.program(), optimized.facts());
    assert!(
        program
            .function_ids()
            .all(|id| facts.truncation(id).is_none()),
        "only the standard's code is a truncation"
    );
}
