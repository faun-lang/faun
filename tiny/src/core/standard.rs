//! Immutable library facts. No library source or deserialization on startup.
use crate::facts::{Op, Step, Step::*};
use faun_syntax::ast::BinaryOp::*;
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
