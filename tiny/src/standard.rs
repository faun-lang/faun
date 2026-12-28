//! Immutable library facts. No library source or deserialization on startup.
use crate::hash::hash;
use faun_syntax::lex::{Kind, Token};
use std::fmt::Write as _;
#[path = "shape.rs"]
mod shape;
type Pattern = &'static [(Kind, u8)];
include!(concat!(env!("OUT_DIR"), "/standard.rs"));

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Length {
    Input,
    Minimum,
    AtMostInput,
    SumOfLengths,
}

impl Op {
    pub(crate) const fn length(self) -> Option<Length> {
        use Op::{Map, MapWithState, Reverse, RunningFold, Sort, SortOn};
        match self {
            Map | Reverse | Sort | SortOn | RunningFold | MapWithState => Some(Length::Input),
            Self::Map2 => Some(Length::Minimum),
            Self::KeepIf | Self::KeepWhile => Some(Length::AtMostInput),
            Self::FlatMap => Some(Length::SumOfLengths),
            _ => None,
        }
    }
}

pub(crate) fn traversal(source: &str, tokens: &[Token], split: usize) -> Option<Op> {
    let (first, rest) = tokens.split_at(split);
    let matches = |body: &[Token], rule| shape::clause::<5>(source, body, rule, |_, _, _| true);
    TRAVERSALS.iter().find_map(|&(op, base, step)| {
        (rest.len() == step.len() && matches(first, base) && matches(rest, step)).then_some(op)
    })
}

pub(crate) fn lookup(owner: &str, name: &str) -> Option<&'static Entry> {
    let last = SLOTS.len() - 1;
    let mut slot = crate::wide(hash(owner, name) >> 16) & last;
    loop {
        let entry = &STANDARD[usize::from(SLOTS[slot]).checked_sub(1)?];
        let key = entry.key().strip_prefix(owner);
        if key.and_then(|k| k.strip_prefix('.')) == Some(name) {
            return Some(entry);
        }
        slot = (slot + 1) & last;
    }
}

#[derive(Debug)]
pub(crate) struct Entry {
    start: u32,
    key: u32,
    pub(crate) slot: u16,
    name_len: u16,
    signature_len: u16,
    module_len: u16,
    source_len: u16,
    pub(crate) op: Option<Op>,
    pub(crate) matched: bool,
    lambdas: std::ops::Range<u16>,
    pub(crate) arity: u8,
    pub(crate) clauses: u16,
    pub(crate) cost: u16,
    pub(crate) callbacks: u8,
    pub(crate) pure: bool,
}
impl Entry {
    pub(crate) fn key(&self) -> &'static str {
        let i = crate::wide(self.key);
        &KEYS[i..i + usize::from(self.name_len)]
    }
    pub(crate) fn lambdas(&self) -> &'static [(u16, u16, u8)] {
        &SPANS[usize::from(self.lambdas.start)..usize::from(self.lambdas.end)]
    }
    pub(crate) fn signature(&self) -> &'static str {
        let i = crate::wide(self.start);
        &TEXT[i..i + usize::from(self.signature_len)]
    }
    pub(crate) fn code(&self) -> (&'static str, &'static str) {
        let start = crate::wide(self.start) + usize::from(self.signature_len);
        let end = start + usize::from(self.module_len);
        (
            &TEXT[start..end],
            &TEXT[end..end + usize::from(self.source_len)],
        )
    }

    fn recipe(&self) -> String {
        match self.op {
            Some(op) => format!("{op:?}"),
            None if self.clauses == 0 => "declaration".to_owned(),
            None => "ordinary body".to_owned(),
        }
    }
}

pub(crate) fn report(key: Option<&str>) -> Result<String, String> {
    let mut text = String::new();
    if let Some(key) = key {
        let i = STANDARD
            .binary_search_by_key(&key, |row| row.key())
            .map_err(|_| format!("unknown library definition {key}"))?;
        let e = &STANDARD[i];
        let _ = writeln!(
            text,
            "{}\n{}\narity {} clauses {} pure {} callbacks {} cost {}\n{}",
            e.key(),
            e.signature(),
            e.arity,
            e.clauses,
            e.pure,
            e.callbacks,
            e.cost,
            e.recipe()
        );
        if let Some(length) = e.op.and_then(Op::length) {
            let _ = writeln!(text, "result length {length:?}");
        }
    } else {
        let compiled = STANDARD.iter().filter(|e| e.op.is_some());
        let _ = writeln!(
            text,
            "{} definitions, {} lowering recipes",
            STANDARD.len(),
            compiled.clone().count()
        );
        for e in compiled {
            let _ = writeln!(text, "{} {}", e.key(), e.recipe());
        }
    }
    Ok(text)
}

#[test]
fn all_definitions_are_addressable() {
    for row in STANDARD {
        let (owner, name) = row.key().rsplit_once('.').unwrap();
        assert!(std::ptr::eq(lookup(owner, name).unwrap(), row));
        if row.clauses == 0 {
            assert!(row.op.is_none());
        }
        assert_eq!(row.code().1.is_empty(), row.clauses == 0);
    }
    assert!(lookup("List", "does_not_exist").is_none());
}

#[test]
fn packed_lambda_spans_point_into_their_own_clauses() {
    use faun_syntax::lex::Kind::Bar;
    for entry in STANDARD.iter().filter(|e| !e.lambdas.is_empty()) {
        let file = crate::index::Index::library(entry, 0).unwrap();
        for d in &file.defs[1..] {
            assert_eq!(file.tokens[d.start()].kind, Bar, "{}", entry.key());
            assert!(d.start() < d.end() && d.end() <= file.defs[0].end());
        }
    }
}

#[test]
fn traversal_names() {
    let map = "go([],_) -> [] go([x,*t],p) -> [p(x),*go(t,p)]";
    let op = |s: &str| {
        let package = crate::modules::load("test.fn", s).unwrap();
        let files = package.index(false).unwrap();
        files[0].defs[0].traversal
    };
    assert_eq!(size_of::<crate::index::Def>(), 20);
    assert_eq!(op(map), Some(Op::Map));
    assert_eq!(op(&format!("{map} go(_, _) -> []")), None);
    assert_eq!(op(&map.replace('p', "go")), None);
    assert_eq!(op(&map.replace('p', "x")), None);
    assert_eq!(op(&map.replace("go(t", "f(t")), None);
    assert_eq!(op(&map.replacen("go", "q", 1)), None);
}
