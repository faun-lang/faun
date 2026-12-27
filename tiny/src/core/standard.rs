//! Immutable library facts. No library source or deserialization on startup.
use crate::facts::{Op, Step, Step::*};
include!(concat!(env!("OUT_DIR"), "/standard.rs"));

pub(crate) fn lookup(owner: &str, name: &str) -> Option<&'static Entry> {
    let i = STANDARD
        .binary_search_by(|row| {
            row.key()
                .bytes()
                .cmp(owner.bytes().chain([b'.']).chain(name.bytes()))
        })
        .ok()?;
    Some(&STANDARD[i])
}

pub(crate) fn report(key: Option<&str>) -> Result<(), String> {
    if let Some(key) = key {
        let i = STANDARD
            .binary_search_by_key(&key, |row| row.key())
            .map_err(|_| format!("unknown library definition {key}"))?;
        let e = &STANDARD[i];
        println!(
            "{}\n{}\narity {} clauses {} pure {} callbacks {} cost {}\n{:?} {:?}",
            e.key(),
            e.signature(),
            e.arity,
            e.clauses,
            e.pure,
            e.callbacks,
            e.cost,
            e.op,
            e.body
        );
        if let Some(length) = e.op.and_then(Op::length) {
            println!("result length {length:?}");
        }
    } else {
        let compiled = STANDARD
            .iter()
            .filter(|e| e.op.is_some() || !e.body.is_empty())
            .count();
        println!(
            "{} definitions, {compiled} lowering recipes",
            STANDARD.len()
        );
        for e in STANDARD
            .iter()
            .filter(|e| e.op.is_some() || !e.body.is_empty())
        {
            println!("{} {:?} {:?}", e.key(), e.op, e.body);
        }
    }
    Ok(())
}

#[test]
fn all_definitions_are_addressable() {
    for row in STANDARD {
        let (owner, name) = row.key().rsplit_once('.').unwrap();
        assert!(std::ptr::eq(lookup(owner, name).unwrap(), row));
        if row.clauses == 0 {
            assert!(row.op.is_none() && row.body.is_empty());
        }
        if !row.body.is_empty() {
            assert!(row.pure && row.callbacks == 0 && row.clauses == 1);
        }
    }
    assert!(lookup("List", "does_not_exist").is_none());
    assert_eq!(lookup("List", "map").unwrap().op, Some(Op::Map));
    assert_eq!(lookup("Nat", "times").unwrap().op, Some(Op::Times));
}
