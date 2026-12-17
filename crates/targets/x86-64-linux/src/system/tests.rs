use std::collections::BTreeSet;
use std::path::Path;

use faun_machine::targets::Target;
use faun_syntax::ast::{Item, MethodItem, Name};

use super::ROUTINES;
use crate::X86_64_LINUX;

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

/// What the target's Faun package declares without a body, at the top or as
/// a method, by the name the compiler calls it.
fn declared() -> BTreeSet<String> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../std/targets/x86_64-linux/system.fn");
    let source = std::fs::read_to_string(path).expect("the target's system module");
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
/// compiler calls itself, at any level.
#[test]
fn routines_match_declarations() {
    let declared = declared();
    assert!(!declared.is_empty());
    for name in &declared {
        assert!(X86_64_LINUX.provides(name), "no routine for {name}");
    }
    let compiler: Vec<_> = X86_64_LINUX
        .levels()
        .iter()
        .map(|level| level.routines())
        .collect();
    for (name, _) in ROUTINES {
        assert!(
            declared.contains(*name)
                || compiler.iter().any(|routines| routines.get(name).is_some()),
            "{name} is neither declared nor called by the compiler"
        );
    }
}

/// Each routine is in the table once.
#[test]
fn routines_are_named_once() {
    let mut names = BTreeSet::new();
    for (name, _) in ROUTINES {
        assert!(names.insert(*name), "{name} is in the table twice");
    }
}

/// A write overwrites what `syscall` does, and keeps the registers it
/// passes.
#[test]
fn a_write_overwrites_only_what_the_kernel_does() {
    let clobbers = super::find("write!").unwrap().plan.clobbers;
    assert!(clobbers.contains(&faun_x86_64::Reg::Rcx));
    assert!(clobbers.contains(&faun_x86_64::Reg::R11));
    assert!(!clobbers.contains(&faun_x86_64::Reg::Rsi));
    assert!(!clobbers.contains(&faun_x86_64::Reg::Rdx));
}
