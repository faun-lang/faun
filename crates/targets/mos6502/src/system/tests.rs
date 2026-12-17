use std::collections::BTreeSet;
use std::path::Path;

use faun_machine::targets::Target;
use faun_syntax::ast::{Item, MethodItem, Name};

use super::{NES, SIM65, Table};
use crate::{Mos6502Nes, Mos6502Sim65};

/// The names `items` sign without defining.
fn bodyless(
    source: &str,
    items: impl Iterator<Item = (Option<Name>, Option<Name>)>,
) -> Vec<String> {
    let (mut signed, mut defined) = (BTreeSet::new(), BTreeSet::new());
    for (signature, clause) in items {
        signed.extend(signature.map(|name| name.text(source).to_owned()));
        defined.extend(clause.map(|name| name.text(source).to_owned()));
    }
    signed.difference(&defined).cloned().collect()
}

/// What a machine's Faun package declares without a body, at the top or as
/// a method, by the name the compiler calls it.
fn declared(package: &str) -> BTreeSet<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../std/targets")
        .join(package)
        .join("system.fn");
    let source = std::fs::read_to_string(path).expect("the machine's system module");
    let module = faun_syntax::parse(&source).expect("a module that parses");
    let top = module.items.iter().map(|item| match item {
        Item::Signature(signature) => (Some(signature.name), None),
        Item::Clause(clause) => (None, Some(clause.name)),
        _ => (None, None),
    });
    let mut names = bodyless(&source, top);
    for item in &module.items {
        if let Item::Data(data) = item {
            let methods = module.tree[data.methods].iter().map(|method| match method {
                MethodItem::Signature(signature) => (Some(signature.name), None),
                MethodItem::Clause(clause) => (None, Some(clause.name)),
                _ => (None, None),
            });
            names.extend(bodyless(&source, methods));
        }
    }
    // Reading an argument's byte is a load from the array the compiler asks
    // for in its place.
    names
        .into_iter()
        .map(|name| match name.as_str() {
            "argument_byte!" => "argument_array".to_owned(),
            _ => name,
        })
        .collect()
}

/// The table performs exactly what the package declares and what the
/// compiler calls itself.
fn routines_match_declarations(target: &dyn Target, package: &str, table: &Table) {
    let declared = declared(package);
    assert!(!declared.is_empty());
    for name in &declared {
        assert!(target.provides(name), "{package} has no routine for {name}");
    }
    let compiler = target.routines();
    for (name, _) in table {
        assert!(
            declared.contains(*name) || compiler.get(name).is_some(),
            "{package}'s {name} is neither declared nor called by the compiler"
        );
    }
}

#[test]
fn sim65_routines_match_declarations() {
    routines_match_declarations(&Mos6502Sim65, "mos6502-sim65", SIM65);
}

#[test]
fn nes_routines_match_declarations() {
    routines_match_declarations(&Mos6502Nes, "mos6502-nes", NES);
}
