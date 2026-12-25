//! Arbitrary-precision arithmetic on values known only as a program runs.

use faun_driver::test_support::lower;
use faun_machine::ir::{Binary, Class, Offset, Program, Width};
use faun_machine::targets::{Accepted, SymbolTable, Target as _, compile};

use super::shared::unless_busy;
use super::{RUNNER, TARGET};

#[expect(
    clippy::too_many_lines,
    reason = "shared arithmetic graph and full-byte projection"
)]
fn program() -> Program {
    let (mut p, main) = Program::new("main");
    let write = faun_machine::programs::declare_write(&mut p);
    let argument_count = faun_machine::programs::declare_argument_count(&mut p);
    let bytes = p.global(&[0; 80]);
    p.define(main, |b, _| {
        let count = b.call_one(argument_count, &[]);
        let count = b.convert(Class::Natural, count);
        let max = b.constant(Class::Natural, u64::MAX);
        let one = b.constant(Class::Natural, 1);
        let large = b.binary(Binary::Add, max, one);
        let large = b.binary(Binary::Add, large, count);
        let rhs = b.constant(Class::Natural, 65537);
        let address = b.address_of(bytes);
        let radix = b.constant(Class::Natural, 256);
        let mut powers = vec![one];
        for i in 1..16 {
            powers.push(b.binary(Binary::Mul, powers[i - 1], radix));
        }
        for (index, op) in [
            Binary::Add,
            Binary::Sub,
            Binary::Mul,
            Binary::Div,
            Binary::Mod,
        ]
        .into_iter()
        .enumerate()
        {
            let value = b.binary(op, large, rhs);
            for (digit, &power) in powers.iter().enumerate() {
                let part = b.binary(Binary::Div, value, power);
                let byte = b.convert(Class::fixed(8), part);
                b.store(
                    Width::Byte,
                    address,
                    Offset::Bytes(i32::try_from(index * 16 + digit).unwrap()),
                    byte,
                );
            }
        }
        let length = b.constant(Class::Word, 80);
        faun_machine::programs::write_out(b, write, address, length);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    p
}

fn execute(p: &Program, label: &str, verify: impl Fn(u128, std::process::Output)) {
    use std::fs;
    use std::process::Command;
    let image = compile(&TARGET, p, SymbolTable::Omitted).expect("runtime compilation");
    let dir = std::env::temp_dir().join(format!(
        "faun-bigint-{label}-{}-{}",
        TARGET.name(),
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let path = TARGET
        .image_file()
        .write(&image, &dir.join("program"))
        .unwrap();
    for extra in [0, 2] {
        let mut command = RUNNER.map_or_else(
            || Command::new(&path),
            |runner| {
                let mut command = Command::new(runner);
                command.arg(&path);
                command
            },
        );
        for _ in 0..extra {
            command.arg("dynamic-input");
        }
        let output = unless_busy(|| command.output()).expect("target runner");
        verify(extra, output);
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn runtime_naturals_write_all_result_bytes() {
    let p = program();
    let refused = Accepted::by(&TARGET, p.clone()).unwrap_err();
    assert!(refused.contains("unbounded naturals"), "{refused}");
    execute(&p, "full-bytes", |extra, output| {
        assert!(
            output.status.success(),
            "{:?}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let a = (1u128 << 64) + extra + 1;
        let b = 65537;
        let expected: Vec<_> = [a + b, a - b, a * b, a / b, a % b]
            .into_iter()
            .flat_map(u128::to_le_bytes)
            .collect();
        assert_eq!(output.stdout, expected, "full 80-byte arithmetic output");
    });
}

/// Ordinary repeated squaring builds 2^128, then divides it back out of a
/// product with the argument count: the result is 1 exactly when the count is.
const SQUARES: &str = "square : Nat -> Nat
                       square(n) -> n * n

                       main!(host) -> (
                         a = square(2)
                         b = square(a)
                         c = square(b)
                         d = square(c)
                         e = square(d)
                         f = square(e)
                         huge = square(f)
                         args = host.args!()
                         count = args.size()
                         product = huge * count
                         quotient = product / huge
                         host.exit!(U8.wrap(quotient.equals(1).to_nat()))
                       )";

#[test]
fn compares_source_naturals_before_exit() {
    let p = lower(SQUARES, &TARGET).expect("bounded effect after runtime arithmetic");
    for expected_op in [Binary::Mul, Binary::Div] {
        assert!(
            p.functions()
                .iter()
                .filter_map(faun_machine::ir::Function::body)
                .any(|body| p.every(body).any(|op| {
                    matches!(*op, faun_machine::ir::Op::Binary { op, left, .. }
                if op == expected_op && p.class(left) == Class::Natural)
                })),
            "runtime {expected_op:?} must survive source optimization"
        );
    }
    assert!(
        p.functions()
            .iter()
            .filter_map(faun_machine::ir::Function::body)
            .any(|body| {
                p.every(body).any(|op| {
            matches!(*op, faun_machine::ir::Op::NaturalConstant(data) if p.datum(data).len >= 17)
        })
            }),
        "ordinary repeated squaring must construct at least 2^128"
    );
    execute(&p, "source", |extra, output| {
        let expected = i32::from(extra == 0);
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty());
    });
}
