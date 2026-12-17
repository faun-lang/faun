use super::faun;

include!("../../../../machine/tests/support/runtime_naturals.rs");

#[test]
fn compares_source_naturals_before_exit() {
    source_check(&crate::X86_64_LINUX, None);
}

#[test]
fn wrappers_fit_programs_to_abi_limits() {
    use faun_machine::programs::abi;
    let (mut pair_of_naturals, main) = Program::new("main");
    pair_of_naturals.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let pair =
        pair_of_naturals.declare("pair", &[Class::Natural], &[Class::Natural, Class::Natural]);
    pair_of_naturals.define(pair, |b, args| b.ret(&[args[0], args[0]]));
    let target = crate::X86_64_LINUX;
    for p in [
        pair_of_naturals,
        abi::function(6, 1),
        abi::function(7, 1),
        abi::function(0, 2),
        abi::pointer_pair(),
        abi::region(abi::Transfer::LoopState, 3),
    ] {
        let prepared = target.prepare(&p).unwrap();
        target.accepts(&prepared).unwrap();
        target.compile_machine_ir(&p).unwrap();
    }
}

#[test]
fn runtime_naturals_write_all_result_bytes() {
    check(&crate::X86_64_LINUX, None);
}

#[test]
fn naturals_passed_as_words_compare_correctly() {
    use faun_machine::programs::comparisons;
    for (program, expected) in [
        (comparisons::of_words().0, 3),
        (comparisons::one_past_a_word(), 5),
        (comparisons::a_compared_peer_escapes(), 1),
    ] {
        assert_eq!(
            super::shared::status(&super::TARGET.prepare(&program).unwrap()),
            expected
        );
    }
}

const ROTATE_PROGRAM: &str = r#"
import std.host {Host}

main! : Host => []
main!(host) -> (
  read = host.stdin.read!(2)
  read is Ok(Data(bytes)) else return host.exit!(1)
  x = bytes.get(0).ok_or(0).to_nat()
  n = bytes.get(1).ok_or(0).to_nat()
  a = U8.wrap(x)
  b = U16.wrap(x * 256 + 5)
  c = U32.wrap(x * 16777216 + 5)
  d = U64.wrap(x * 72057594037927936 + 5)
  host.print!([a.rotate_left(n).to_str(), b.rotate_left(n).to_str(),
    c.rotate_left(9).to_str(), c.rotate_left(n).to_str(),
    d.rotate_left(7).to_str(), d.rotate_left(11).to_str()].join(","))
  host.exit!(0)
)
"#;

#[test]
fn rotates_use_native_widths_and_wrap_count() {
    use faun_x86_64::Inst;
    let target = crate::X86_64_LINUX;
    let prepared = target
        .prepare(&faun::lower(ROTATE_PROGRAM, &target).unwrap())
        .unwrap();
    let code = crate::tests::allocate(&prepared).unwrap();
    for (width, count) in [(8, None), (16, None), (32, None), (64, Some(7))] {
        assert!(
            code.instructions().iter().any(
                |i| matches!(i, Inst::RotateLeft { bits, by, .. } if (*bits, *by) == (width, count))
            ),
            "missing {width}-bit ROL"
        );
    }
    for n in [0, 1, 7, 8, 15, 16, 31, 32, 33, 255] {
        let input = [0x81, n];
        let n = u32::from(n);
        let expected = format!(
            "{},{},{},{},{},{}",
            0x81_u8.rotate_left(n),
            0x8105_u16.rotate_left(n),
            0x8100_0005_u32.rotate_left(9),
            0x8100_0005_u32.rotate_left(n),
            0x8100_0000_0000_0005_u64.rotate_left(7),
            0x8100_0000_0000_0005_u64.rotate_left(11)
        );
        assert_eq!(
            super::shared::execute_with_input(&prepared, &input),
            (0, expected)
        );
    }
}

/// At the baseline a count of ones keeps the definition's arithmetic, which
/// takes a multiplication, as rustc does, and writes no `popcnt`. The word
/// counted is one more than what an empty write took, which the compiler
/// cannot know: the arguments would do, but building their list brings code
/// of its own, with scans in it.
#[test]
fn bit_counts_use_scans_not_popcnt() {
    use faun_x86_64::{Inst, Level, ScanDirection};
    let target = crate::X86_64Linux { level: Level::V1 };
    for (method, scan) in [
        ("trailing_zeros", Some(ScanDirection::Forward)),
        ("leading_zeros", Some(ScanDirection::Reverse)),
        ("count_ones", None),
    ] {
        let source = format!(
            "import std.host {{Host}}

             main! : Host => []
             main!(host) -> (
               wrote = host.stdout.write!([])
               host.exit!(U8.wrap(U64.wrap(wrote.ok_or(0) + 1).{method}()))
             )"
        );
        let prepared = target
            .prepare(&faun::lower(&source, &target).unwrap())
            .unwrap();
        let code = crate::tests::allocate(&prepared).unwrap();
        let code = code.instructions();
        let scans = code
            .iter()
            .filter_map(|inst| match inst {
                Inst::BitScan { direction, .. } => Some(*direction),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(scans, Vec::from_iter(scan), "{method}: {code:?}");
        let multiplies = code
            .iter()
            .any(|inst| matches!(inst, Inst::Multiply { .. } | Inst::MultiplyImmediate { .. }));
        assert_eq!(multiplies, scan.is_none(), "{method}: {code:?}");
        assert!(
            !code
                .iter()
                .any(|inst| matches!(inst, Inst::PopCount { .. })),
            "{method}: {code:?}"
        );
    }
}

/// From x86-64-v2 a count of ones is one `popcnt`.
#[test]
fn bit_counts_use_popcnt_from_x86_64_v2() {
    use faun_x86_64::{Inst, Level};
    let target = crate::X86_64Linux { level: Level::V2 };
    let source = "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           wrote = host.stdout.write!([])
           host.exit!(U8.wrap(U64.wrap(wrote.ok_or(0) + 1).count_ones()))
         )";
    let prepared = target
        .prepare(&faun::lower(source, &target).unwrap())
        .unwrap();
    let code = crate::tests::allocate(&prepared).unwrap();
    let counts = code
        .instructions()
        .iter()
        .filter(|inst| matches!(inst, Inst::PopCount { .. }))
        .count();
    assert_eq!(counts, 1, "{:?}", code.instructions());
}

#[test]
fn sign_bit_comparison_tests_full_width() {
    use faun_machine::ir::Relation;
    use faun_x86_64::{Condition, Inst};
    for bits in [32, 64] {
        let word = Class::fixed(bits);
        let sign_bit = 1_u64 << (bits - 1);
        let (mut p, main) = Program::new("main");
        let below = p.declare("below", &[word], &[Class::Word]);
        p.define(below, |b, args| {
            let limit = b.constant(word, sign_bit);
            let less = b.compare(Relation::Less, args[0], limit);
            b.ret(&[less]);
        });
        p.define(main, |b, _| {
            let mut result = b.constant(Class::Word, 0);
            for value in [0, sign_bit - 1, sign_bit, sign_bit + 1] {
                let next = b.constant(word, value);
                let less = b.call_one(below, &[next]);
                result = b.binary(Binary::Add, result, result);
                result = b.binary(Binary::Add, result, less);
            }
            b.ret(&[result]);
        });
        let prepared = super::TARGET.prepare(&p).unwrap();
        let code = crate::tests::allocate(&prepared).unwrap();
        assert!(
            code.instructions().iter().any(|inst| matches!(
                inst,
                Inst::SetIf {
                    condition: Condition::NotSign,
                    ..
                }
            )),
            "missing {bits}-bit sign test"
        );
        assert_eq!(super::shared::status(&prepared), 0b1100);
    }
}

#[test]
fn only_bmi2_unties_wide_constant_rotations() {
    use faun_x86_64::{FramePointers, Inst, Level, Options};
    let target = crate::X86_64_LINUX;
    let mut program = target
        .prepare(&faun::lower(ROTATE_PROGRAM, &target).unwrap())
        .unwrap();
    let mut linux = crate::linux_for(&mut program);
    for level in Level::ALL {
        let options = Options {
            level,
            frame_pointers: FramePointers::Omitted,
        };
        let code =
            faun_x86_64::allocate(&program, options, &mut linux, crate::system::ROUTINES).unwrap();
        let mut separate = false;
        for inst in code.instructions() {
            if let Inst::RotateLeft { dst, src, bits, by } = inst
                && dst != src
            {
                assert!(matches!(bits, 32 | 64) && by.is_some());
                separate = true;
            }
        }
        assert_eq!(separate, level >= Level::V3);
    }
}
