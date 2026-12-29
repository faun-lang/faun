//! Ordinary calls to library definitions share the user's specialization queue.
use super::{DefId, Front, Index, Length, Value};
#[allow(clippy::wildcard_imports, reason = "one name for each type")]
use crate::check::*;
use crate::{
    index::Prelude,
    ssa::{Bin, Host, Inst, Val},
    standard::{Entry, STANDARD},
};
#[allow(clippy::enum_glob_use, reason = "a pattern can hold most tokens")]
use faun_syntax::lex::Kind::*;
use std::cell::OnceCell;

// An ordinary program calls only a few of the library's definitions.
const GROUP: usize = 64;
type Slots = [OnceCell<Box<Index<'static>>>; GROUP];
pub(super) type Library = [OnceCell<Box<Slots>>; STANDARD.len().div_ceil(GROUP)];

impl Front<'_, '_> {
    pub(super) fn library_def(&mut self, entry: &'static Entry) -> Option<DefId> {
        let i = usize::from(entry.slot.checked_sub(1)?);
        let group =
            self.library[i / GROUP].get_or_init(|| Box::new([const { OnceCell::new() }; GROUP]));
        let slot = &group[i % GROUP];
        let packed = match entry.key() {
            "F64.inspect" | "F64.from_utf8" | "F64.to_bits" | "f64.fused64" => Some("float_text"),
            "f64.sine_moderate" | "f64.cosine_moderate" | "f64.sine_large" | "f64.cosine_large" => {
                Some("float_trig")
            }
            _ => None,
        };
        let base = self.heads.len();
        let start = self.files.last()?.end().1;
        let (file, def) = if let Some(module) = packed {
            let (_, name) = entry.key().split_once('.')?;
            let path = std::path::Path::new(module);
            let mut files = self.files[self.sources..].iter();
            if let Some(f) = files.find(|f| f.path == Some(path)) {
                return f.names.get(name).copied();
            }
            let m = crate::standard::MODULES.iter().find(|m| m.name == module)?;
            let mut file = m.index((base, start), &Prelude::default()).ok()?;
            self.types.reserve_records(file.end().1)?;
            let mut records = std::mem::take(&mut file.records);
            self.resolve_records(&file, &mut records)?;
            file.records = records;
            let def = *file.names.get(name)?;
            (file, def)
        } else {
            if let Some(f) = slot.get() {
                return DefId::new(f.base);
            }
            let mut file = Index::library(entry, base)?;
            file.record_base = start;
            (file, DefId::new(base)?)
        };
        self.heads.resize(base + file.defs.len(), 0);
        self.files.push(slot.get_or_init(|| Box::new(file)));
        Some(def)
    }

    pub(super) fn concat(&mut self, a: Value, b: Value) -> Option<Value> {
        let (t, item) = self.either(a, b)?;
        let v = self.ssa.host(Host::Concat, &[a.0, b.0], t);
        Some(self.with_items(v, t, item))
    }

    pub(super) fn materialize(&mut self, v: Value) -> Value {
        if self.types.root(v.1) != RANGE {
            return v;
        }
        let z = self.ssa.int(0);
        let dst = self.ssa.host(Host::Array, &[z, v.0], NATS);
        let (header, i) = self.ssa.loop_start(v.0, z, [(z, NUM)]);
        self.ssa.store(dst, i, i);
        self.ssa.loop_end(header, i, [i + 1]);
        self.set_length(dst, Length::Local(v.0));
        (dst, NATS)
    }

    pub(super) fn literal_list(&mut self, next: u16) -> Option<Value> {
        self.eat(LBracket)?;
        let list = self.list_items(next)?;
        self.eat(RBracket)?;
        Some(list)
    }

    fn list_items(&mut self, next: u16) -> Option<Value> {
        let mark = self.ssa.mark();
        let base = self.inputs.len();
        let mut item = NUM;
        let mut link = NUM; // of the lists in it
        while self.kind() != RBracket && self.kind() != Star {
            let x = self.expr(next)?;
            let (x, u) = if self.inputs.len() == base || item == NUM {
                x
            } else {
                self.like(x, item)?
            };
            let (x, u) = self.stored((x, u))?;
            let u = self.types.root(u);
            if self.inputs.len() == base {
                item = u;
                link = self.link(x);
            } else if u != NUM || item != NUM {
                (item, link) = self.lists((x, u), item, link)?;
            }
            self.inputs.push(x);
            if self.eat(Comma).is_none() {
                break;
            }
        }
        let (mut t, mut link) = if self.inputs.len() == base {
            (EMPTY, NUM)
        } else {
            self.list_layout(item, link)?
        };
        let tail = if self.eat(Star).is_some() {
            let tail = self.rest(next)?;
            (t, link) = self.lists(tail, t, link)?;
            Some(tail.0)
        } else {
            None
        };
        let errors = self.inner_errors(base).filter(|_| tail.is_none());
        let dst = self.finish_list(mark, base, t, tail)?;
        self.set_inner(dst, errors);
        Some(self.with_items(dst, t, link))
    }

    /// The list after `*`, and any items after it.
    fn rest(&mut self, next: u16) -> Option<Value> {
        let v = self.expr(next)?;
        let tail = self.materialize(v);
        if self.eat(Comma).is_some() && self.kind() != RBracket {
            let rest = self.list_items(next.checked_sub(1)?)?;
            return self.concat(tail, rest);
        }
        Some(tail)
    }

    fn finish_list(&mut self, mark: usize, base: usize, t: Ty, tail: Option<Val>) -> Option<Val> {
        let values = &self.inputs[base..];
        let dst = match (tail, values) {
            (Some(rest), []) => rest,
            (Some(rest), &[x]) => self.cons((x, super::loops::item(t)?), rest, t)?,
            (Some(rest), _) => {
                let dst = self.array(base, t)?;
                return Some(self.ssa.host(Host::Concat, &[dst, rest], t));
            }
            (None, _) => {
                let Some(dst) = self.ssa.literals(mark, values, t) else {
                    return self.array(base, t);
                };
                self.set_length(dst, Length::Exact(crate::ssa::narrow(values.len())));
                dst
            }
        };
        self.inputs.truncate(base);
        Some(dst)
    }

    pub(super) fn array(&mut self, base: usize, t: Ty) -> Option<Val> {
        let values = self.inputs.split_off(base);
        if self.ssa.inferred {
            self.ssa
                .equal
                .extend(values.windows(2).map(|pair| (pair[0], pair[1])));
        }
        let len = values.len();
        let item = super::loops::item(t).unwrap_or(t);
        let zero = self.ssa.int(0);
        let n = self.ssa.int(len.try_into().ok()?);
        let dst = self.ssa.host(Host::Array, &[zero, n], t);
        for (i, &x) in values.iter().enumerate() {
            let at = self.ssa.int(i.try_into().ok()?);
            self.store(dst, at, (x, item))?;
        }
        self.set_length(dst, Length::Exact(crate::ssa::narrow(len)));
        Some(dst)
    }
    // An unannotated callee can determine the representation used by the caller.
    pub(super) fn force(&mut self, id: usize) -> Option<()> {
        use std::mem::{replace, take};
        (self.depth < 96).then_some(())?;
        let next = self.spare.pop().unwrap_or_default();
        let caller = replace(&mut self.ssa, next);
        let expected = self.expected_result();
        let saved = (take(&mut self.lists), take(&mut self.attempts));
        self.attempts.expected = expected;
        self.depth += 1;
        self.function(id)?;
        self.depth -= 1;
        (self.lists, self.attempts) = saved;
        self.spare.push(replace(&mut self.ssa, caller));
        Some(())
    }
    /// Whether a result is `Ok`, or else `Error`.
    pub(super) fn succeeds(&mut self, v: Val, ok: bool) -> Val {
        if self.ssa.fields(v).is_some() {
            return self.ssa.bind(Inst::Num(i64::from(ok)), BOOL);
        }
        let op = if ok { Bin::Ge } else { Bin::Lt };
        let limit = self.ssa.int(0);
        self.ssa.binary(op, v, limit, BOOL)
    }
}
