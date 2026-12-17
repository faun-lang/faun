use std::collections::BTreeSet;
use std::path::Path;

use faun_machine::targets::Target;
use faun_syntax::ast::Item;

use super::ROUTINES;
use crate::Armv6mMkr1010;

/// What the board's Faun package declares without a body.
fn declared() -> BTreeSet<String> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../std/targets/armv6m-mkr1010/system.fn");
    let source = std::fs::read_to_string(path).expect("the board's system module");
    let module = faun_syntax::parse(&source).expect("a module that parses");
    let named = |kind: fn(&Item) -> Option<faun_syntax::ast::Name>| {
        module
            .items
            .iter()
            .filter_map(kind)
            .map(|name| name.text(&source).to_owned())
            .collect::<BTreeSet<_>>()
    };
    let signed = named(|item| match item {
        Item::Signature(signature) => Some(signature.name),
        _ => None,
    });
    let defined = named(|item| match item {
        Item::Clause(clause) => Some(clause.name),
        _ => None,
    });
    signed.difference(&defined).cloned().collect()
}

/// The table performs exactly what the package declares and what the
/// compiler calls itself.
#[test]
fn routines_match_declarations() {
    let declared = declared();
    assert!(!declared.is_empty());
    for name in &declared {
        assert!(Armv6mMkr1010.provides(name), "no routine for {name}");
    }
    let compiler = Armv6mMkr1010.routines();
    for (name, _) in ROUTINES {
        assert!(
            declared.contains(*name) || compiler.get(name).is_some(),
            "{name} is neither declared nor called by the compiler"
        );
    }
}
