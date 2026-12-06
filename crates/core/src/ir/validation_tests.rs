use super::*;

#[test]
fn validates_target_fixtures() {
    for (name, p, _) in crate::programs::printing() {
        validate(&p).unwrap_or_else(|error| panic!("{name}: {error}"));
    }
}
