//! Immutable library facts. No library source or deserialization on startup.
use crate::{
    hash::hash,
    reach::{Name, Part},
};
use faun_syntax::lex::{Kind, Token};
include!(concat!(env!("OUT_DIR"), "/standard.rs"));

/// The packed library of one target. A module has the same place in all of them.
pub(crate) struct Library {
    pub(crate) name: &'static str,
    pub(crate) modules: &'static [Module],
    pub(crate) parts: &'static [Part],
    pub(crate) names: &'static [Name],
    pub(crate) named: &'static [(u16, u16)],
    pub(crate) uses: &'static [u16],
    pub(crate) slots: &'static [u16],
}

impl Library {
    /// # Panics
    /// If the build script has packed none for the target.
    pub(crate) fn of(target: &str) -> &'static Self {
        let found = LIBRARIES.iter().find(|l| l.name == target);
        found.expect("a library for the target")
    }
}

/// A library module that a program compiles if it names one of the types, or
/// imports something from the module.
pub(crate) struct Module {
    pub(crate) name: &'static str,
    /// Whether only other targets have it.
    pub(crate) missing: bool,
    /// Whether every program can use the types without an import.
    pub(crate) global: bool,
    pub(crate) types: &'static [&'static str],
    /// Whether it implements the fields of `Host`.
    pub(crate) host: bool,
    /// The constructors that programs can use.
    pub(crate) constructors: &'static [&'static str],
    /// This module and all the modules that it uses.
    pub(crate) needs: u64,
    /// The module of each import, its name there and here, and whether the
    /// constructors of a type come with it.
    pub(crate) imports: &'static [(usize, &'static str, &'static str, bool)],
    /// Sets such as `Kind = [Regular, Folder]`, whose constructors always come
    /// with the type.
    pub(crate) sets: &'static [&'static str],
    pub(crate) source: &'static str,
    pub(crate) tokens: &'static [Token],
    /// The tokens, with one name in place of each function's body.
    pub(crate) outline: &'static [Token],
    /// The tokens where each lambda starts and ends, and how many parameters it has.
    pub(crate) lambdas: &'static [(u32, u32, u16)],
    /// Its definitions among the parts of the library.
    pub(crate) parts: std::ops::Range<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Length {
    Input,
    Minimum,
    AtMostInput,
    SumOfLengths,
}

impl Op {
    /// Whether `Front::fuse` runs the loop for this.
    pub(crate) const fn joins(self) -> bool {
        use Op::{All, Any, Contains, Count, FindIndex, Fold, KeepIf, KeepWhile, Map, Map2, Sum};
        matches!(
            self,
            Map | Map2 | KeepIf | Sum | Fold | Count | Any | All | FindIndex | Contains | KeepWhile
        )
    }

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

pub(crate) fn lookup(owner: &str, name: &str) -> Option<&'static Entry> {
    Some(&STANDARD[position(owner, name)?])
}

/// The text of a signature.
pub(crate) fn signature(owner: &str, name: &str) -> Option<&'static str> {
    let i = position(owner, name)?;
    let start = i.checked_sub(1).map_or(0, |before| ENDS[before]);
    let text = &SIGNATURES[crate::wide(start)..crate::wide(ENDS[i])];
    (!text.is_empty()).then_some(text)
}

/// The errors that a library function returns besides those of the function that it
/// takes, if its signature has a `_` for them.
pub(crate) fn added_errors(name: &str) -> &'static [&'static str] {
    match name {
        "within!" | "finish_within!" => &["TimedOut", "Stopped"],
        "change_when!" | "read_when!" => &["Stopped", "Abandoned"],
        _ => &[],
    }
}

/// The text that declares a type, without its methods.
pub(crate) fn declaration(name: &str) -> Option<&'static str> {
    let found = DECLARATIONS.iter().find(|d| d.1 == name)?;
    Some(found.2)
}

/// Whether every program can use a type without an import.
pub(crate) fn prelude(name: &str) -> bool {
    let builtin = [
        ty::NAT,
        ty::LIST,
        ty::INT,
        ty::U8,
        ty::U16,
        ty::U32,
        ty::U64,
        ty::F64,
        ty::BOOL,
        ty::RESULT,
        ty::STR,
    ];
    builtin.contains(&name) || module(name) != 0
}

fn position(owner: &str, name: &str) -> Option<usize> {
    let last = SLOTS.len() - 1;
    let mut slot = crate::wide(hash(owner, name) >> 16) & last;
    loop {
        let i = usize::from(SLOTS[slot]).checked_sub(1)?;
        let key = STANDARD[i].key().strip_prefix(owner);
        if key.and_then(|k| k.strip_prefix('.')) == Some(name) {
            return Some(i);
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
