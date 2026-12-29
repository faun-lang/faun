//! Immutable library facts. No library source or deserialization on startup.
use crate::hash::hash;
use faun_syntax::lex::{Kind, Token};
#[path = "shape.rs"]
mod shape;
type Pattern = &'static [(Kind, u8)];
include!(concat!(env!("OUT_DIR"), "/standard.rs"));

/// A library module that a program compiles if it names one of the types, or
/// imports something from the module.
pub(crate) struct Module {
    pub(crate) name: &'static str,
    /// Whether every program can use the types without an import.
    pub(crate) global: bool,
    pub(crate) types: &'static [&'static str],
    /// The constructors that programs can use.
    pub(crate) constructors: &'static [&'static str],
    /// This module and all the modules that it uses.
    pub(crate) needs: u64,
    /// The module of each imported function, and its name.
    pub(crate) imports: &'static [(usize, &'static str)],
    pub(crate) source: &'static str,
    pub(crate) tokens: &'static [Token],
    /// The tokens, with one name in place of each function's body.
    pub(crate) outline: &'static [Token],
    /// Where each lambda starts and ends, and how many parameters it has.
    pub(crate) lambdas: &'static [(u32, u32, u16)],
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Length {
    Input,
    Minimum,
    AtMostInput,
    SumOfLengths,
}

impl Op {
    pub(crate) const fn length(self) -> Option<Length> {
        use Op::{Attempt, Map, MapWithState, Reverse, RunningFold, Sort, SortOn};
        match self {
            Attempt | Map | Reverse | Sort | SortOn | RunningFold | MapWithState => {
                Some(Length::Input)
            }
            Self::Map2 => Some(Length::Minimum),
            Self::KeepIf => Some(Length::AtMostInput),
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
    name_len: u8,
    module_len: u8,
    pub(crate) open: u16,
    source_len: u16,
    pub(crate) op: Option<Op>,
    pub(crate) matched: bool,
    /// One or more clauses use patterns that can fail.
    pub(crate) cases: bool,
    lambdas: std::ops::Range<u16>,
    pub(crate) arity: u8,
    /// The errors of its result, or 0 if the signature doesn't name them.
    pub(crate) errors: u64,
}
impl Entry {
    pub(crate) fn key(&self) -> &'static str {
        let i = crate::wide(self.key);
        &KEYS[i..i + usize::from(self.name_len)]
    }
    pub(crate) fn lambdas(&self) -> &'static [(u16, u16, u8)] {
        &SPANS[usize::from(self.lambdas.start)..usize::from(self.lambdas.end)]
    }
    pub(crate) fn code(&self) -> (&'static str, &'static str) {
        let start = crate::wide(self.start);
        let end = start + usize::from(self.module_len);
        (
            &TEXT[start..end],
            &TEXT[end..end + usize::from(self.source_len)],
        )
    }
}

#[test]
fn all_definitions_are_addressable() {
    for row in STANDARD {
        let (owner, name) = row.key().rsplit_once('.').unwrap();
        assert!(std::ptr::eq(lookup(owner, name).unwrap(), row));
        if row.code().1.is_empty() {
            assert!(row.op.is_none());
        }
    }
    assert!(lookup("List", "does_not_exist").is_none());
}

#[test]
fn packed_lambda_spans_point_into_their_own_clauses() {
    use faun_syntax::lex::Kind::{Bar, Dot};
    for entry in STANDARD.iter().filter(|e| !e.lambdas.is_empty()) {
        let file = crate::index::Index::library(entry, 0).unwrap();
        for d in &file.defs[1..] {
            let first = file.tokens[d.start()].kind;
            assert!(matches!(first, Bar | Dot), "{}", entry.key());
            assert!(d.start() < d.end() && d.end() <= file.defs[0].end());
        }
    }
}

#[test]
fn traversal_names() {
    let map = "go([],_) -> [] go([x,*t],p) -> [p(x),*go(t,p)]";
    let op = |s: &str| {
        let package = crate::modules::load("test.fn", s).unwrap();
        let files = package.index().unwrap();
        crate::modules::entry(&files).defs[0].traversal
    };
    assert_eq!(size_of::<crate::index::Def>(), 16);
    assert_eq!(op(map), Some(Op::Map));
    assert_eq!(op(&format!("{map} go(_, _) -> []")), None);
    assert_eq!(op(&map.replace('p', "go")), None);
    assert_eq!(op(&map.replace('p', "x")), None);
    assert_eq!(op(&map.replace("go(t", "f(t")), None);
    assert_eq!(op(&map.replacen("go", "q", 1)), None);
}
