use super::shared;
use faun_machine::ir;

#[path = "../../../../machine/tests/support/system_memory.rs"]
mod fixture;

#[test]
fn keeps_each_memory_promise() {
    let (status, _) = shared::execute(&fixture::every_memory_routine());
    assert_eq!(u64::try_from(status), Ok(fixture::KEPT_PROMISES));
}
