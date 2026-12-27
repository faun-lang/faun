//! Immutable library facts. No library source or deserialization on startup.
use crate::facts::Op;
include!(concat!(env!("OUT_DIR"), "/standard.rs"));

pub(crate) fn lookup(owner: &str, name: &str) -> Option<&'static Entry> {
    let i = STANDARD
        .binary_search_by(|row| {
            row.key()
                .bytes()
                .cmp(owner.bytes().chain(*b".").chain(name.bytes()))
        })
        .ok()?;
    Some(&STANDARD[i])
}

pub(crate) fn by_op(owner: &str, op: Op) -> Option<&'static Entry> {
    STANDARD.iter().find(|row| {
        row.op == Some(op) && row.key().rsplit_once('.').is_some_and(|(t, _)| t == owner)
    })
}

impl Entry {
    pub(crate) fn code(&self) -> (&'static str, &'static str) {
        let start =
            crate::wide(self.start) + usize::from(self.name_len) + usize::from(self.signature_len);
        let end = start + usize::from(self.module_len);
        (
            &TEXT[start..end],
            &TEXT[end..end + usize::from(self.source_len)],
        )
    }

    pub(crate) fn optimized(&self, recognize: bool) -> Option<Op> {
        use Op::*;
        let op = self.op?;
        match op {
            Size | IsEmpty | Map | Map2 | KeepIf | Fold | RunningFold | MapWithState | Any
            | All | Count | Append | Range | Repeat | Times | Select
                if !recognize =>
            {
                None
            }
            _ => Some(op),
        }
    }
    fn recipe(&self) -> String {
        match self.op {
            Some(op) => format!("{op:?}"),
            None if self.clauses == 0 => "declaration".to_owned(),
            None => "ordinary body".to_owned(),
        }
    }
}

pub(crate) fn report(key: Option<&str>) -> Result<(), String> {
    if let Some(key) = key {
        let i = STANDARD
            .binary_search_by_key(&key, |row| row.key())
            .map_err(|_| format!("unknown library definition {key}"))?;
        let e = &STANDARD[i];
        println!(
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
            println!("result length {length:?}");
        }
    } else {
        let compiled = STANDARD.iter().filter(|e| e.op.is_some());
        println!(
            "{} definitions, {} lowering recipes",
            STANDARD.len(),
            compiled.clone().count()
        );
        for e in compiled {
            println!("{} {}", e.key(), e.recipe());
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
