use super::{TARGET, faun, shared};
use faun_core::ir;
use faun_core::ir::evaluate::{Config, Error, Host, HostResult, Memory, evaluate};
use faun_core::ir::natural::live_objects;
use faun_core::targets::Target;
use num_bigint::BigUint;

#[path = "../../../../core/tests/support/system_memory.rs"]
mod fixture;

#[test]
fn keeps_each_memory_promise() {
    let (status, _) = shared::execute(&fixture::every_memory_routine());
    assert_eq!(u64::try_from(status), Ok(fixture::KEPT_PROMISES));
}

/// Answers how many arguments there are, one, and ends at `exit!`.
struct OneArgument;

impl Host for OneArgument {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        _: &mut Memory<'_>,
    ) -> Result<HostResult, Error> {
        match name {
            "argument_count" => Ok(HostResult::Return(vec![BigUint::from(1u8)])),
            "exit!" => Ok(HostResult::Halt(args.to_vec())),
            _ => Err(Error::Host(format!("no `{name}` here"))),
        }
    }
}

#[test]
fn leak_check_walks_the_heap_in_its_reservation() {
    let source = "
        import std.host {Host}

        main!(host) -> (
          numbers = List.range(host.argument_count * 20000).map(|n| n * n)
          total = numbers.reverse().fold(0, |sum, n| (sum * 31 + n) % 1000003)
          host.exit!(U8.wrap(total % 100))
        )
    ";
    let program = TARGET
        .prepare(&faun::lower(source, &TARGET).unwrap())
        .unwrap();
    let config = Config {
        fuel: 100_000_000,
        ..Config::default()
    };
    let evaluation = evaluate(&program, program.entry(), &[], config, &mut OneArgument).unwrap();
    assert_eq!(evaluation.halted(), Some(&[BigUint::from(64u8)][..]));
    assert!(!evaluation.reservations.is_empty());
    assert_eq!(live_objects(&program, &evaluation), Some(0));
}
