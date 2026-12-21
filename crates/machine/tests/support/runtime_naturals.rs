//! Arbitrary-precision arithmetic on values known only as a program runs.

use faun_driver::test_support::lower;
use faun_machine::ir::{Binary, Class, Offset, Program, Width};
use faun_machine::targets::Target as _;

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
    let image = TARGET.compile_machine_ir(p).expect("runtime compilation");
    let dir = std::env::temp_dir().join(format!(
        "faun-bigint-{label}-{}-{}",
        TARGET.name(),
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let path = TARGET.write(&image, &dir.join("program")).unwrap();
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
        verify(extra, output(&mut command));
    }
    fs::remove_dir_all(dir).unwrap();
}

/// Run it, retrying while the kernel still counts the file as open for
/// writing.
///
/// Tests run beside each other, and a process forked by one of them holds
/// every file the others had open at that moment. The exec of a file so
/// held is rejected until that process is on its way, which is a race
/// between tests rather than anything a program did.
fn output(command: &mut std::process::Command) -> std::process::Output {
    for _ in 0..64 {
        match command.output() {
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            result => return result.expect("target runner"),
        }
    }
    panic!("the target runner stayed busy")
}

#[test]
fn runtime_naturals_write_all_result_bytes() {
    let p = program();
    assert!(
        TARGET.accepts(&p).is_err(),
        "raw emission is not bigint legalization"
    );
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
const SQUARES: &str = "import std.host {Host}

                       square : Nat -> Nat
                       square(n) -> n * n

                       main! : Host => []
                       main!(host) -> (
                         a = square(2)
                         b = square(a)
                         c = square(b)
                         d = square(c)
                         e = square(d)
                         f = square(e)
                         huge = square(f)
                         args = host.args!()
                         count = args.len()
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
