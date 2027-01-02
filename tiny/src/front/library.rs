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
// The most items that go to the end of a list one at a time.
const APPENDS: usize = 4;
const FLOATS: [&str; 6] = [
    "float_exp32",
    "float_log32",
    "float_text",
    "float_trig",
    "float_exp",
    "float_log",
];
type Slots = [OnceCell<Box<Index<'static>>>; GROUP];

/// The library's definitions that a program uses.
pub(super) struct Library {
    single: [OnceCell<Box<Slots>>; STANDARD.len().div_ceil(GROUP)],
    /// Floating-point modules, which have many definitions each.
    floats: [OnceCell<Box<Index<'static>>>; FLOATS.len()],
}

impl Library {
    pub(super) const fn new() -> Self {
        Self {
            single: [const { OnceCell::new() }; _],
            floats: [const { OnceCell::new() }; _],
        }
    }
}

impl Front<'_, '_> {
    pub(super) fn library_def(&mut self, entry: &'static Entry) -> Option<DefId> {
        let i = usize::from(entry.slot.checked_sub(1)?);
        let group = self.library.single[i / GROUP]
            .get_or_init(|| Box::new([const { OnceCell::new() }; GROUP]));
        let slot = &group[i % GROUP];
        let packed = match entry.key() {
            "F64.exp" => return self.packed_def("float_exp", "exp64"),
            "F64.log" => return self.packed_def("float_log", "log64"),
            "F64.tanh" => return self.packed_def("float_exp", "tanh64"),
            "F64.sign_bit" | "F64.ceil" | "F64.round" | "F64.round_even" | "F64.truncate"
            | "F64.inspect" | "F64.from_utf8" | "F64.to_bits" | "f64.fused64" | "f64.widened" => {
                Some("float_text")
            }
            "f64.sine_moderate" | "f64.cosine_moderate" | "f64.sine_large" | "f64.cosine_large" => {
                Some("float_trig")
            }
            _ => None,
        };
        if let Some(module) = packed {
            return self.packed_def(module, entry.key().split_once('.')?.1);
        }
        if let Some(f) = slot.get() {
            return DefId::new(f.base);
        }
        let base = self.heads.len();
        let mut file = Index::library(entry, base)?;
        if entry.key() == "F64.of_f32" {
            file.prelude
                .types
                .push(("F32", self.frame.file.scalar("F32")?, 0));
        }
        file.record_base = self.files.last()?.end().1;
        self.heads.resize(base + file.defs.len(), 0);
        self.files.push(slot.get_or_init(|| Box::new(file)));
        DefId::new(base)
    }

    /// A definition of a module of float helpers.
    pub(super) fn packed_def(&mut self, module: &str, name: &str) -> Option<DefId> {
        let path = std::path::Path::new(module);
        let mut files = self.files.iter();
        if let Some(f) = files.find(|f| f.path == Some(path)) {
            return f.names.get(name).copied();
        }
        let base = self.heads.len();
        let start = self.files.last()?.end().1;
        // These modules are the same for every target.
        let m = crate::standard::LIBRARIES[0]
            .modules
            .iter()
            .find(|m| m.name == module)?;
        let mut prelude = Prelude::default();
        if module.ends_with("32") {
            prelude
                .types
                .push(("F32", self.frame.file.scalar("F32")?, 0));
        }
        let mut file = Index::module(m, None, (base, start), &prelude).ok()?;
        self.types.reserve_records(file.end().1)?;
        let mut records = std::mem::take(&mut file.records);
        self.resolve_records(&file, &mut records)?;
        file.records = records;
        let def = file.names.get(name).copied();
        self.heads.resize(base + file.defs.len(), 0);
        let slot = &self.library.floats[FLOATS.iter().position(|&m| m == module)?];
        self.files.push(slot.get_or_init(|| Box::new(file)));
        def
    }

    /// Join two lists. The code for the second begins at `start`.
    pub(super) fn concat(&mut self, a: Value, b: Value, start: usize) -> Option<Value> {
        let b = self.materialize(b);
        let t = self.types.common(b.1, a.1)?;
        let v = if let Some((x, count)) = self.ssa.repeated(b.0, start) {
            self.repeat_onto((a.0, t), x, count)
        } else {
            self.ssa.host(Host::Concat, &[a.0, b.0], t)
        };
        Some((v, t))
    }

    fn repeat_onto(&mut self, (list, t): Value, x: Val, count: Val) -> Val {
        let first = self.ssa.length(list);
        let list = self.ssa.host(Host::Grow, &[list, count], t);
        let end = self.ssa.length(list);
        let (header, i) = self.ssa.loop_start(end, first, []);
        self.ssa.store(list, i, x);
        self.ssa.loop_end(header, i, []);
        list
    }

    pub(super) fn materialize(&mut self, v: Value) -> Value {
        if self.types.root(v.1) != RANGE {
            return v;
        }
        let z = self.ssa.int(0);
        let dst = self.ssa.host(Host::Array, &[v.0], NATS);
        let (header, i) = self.ssa.loop_start(v.0, z, [(z, NUM)]);
        self.ssa.store(dst, i, i);
        self.ssa.loop_end(header, i, [i + 1]);
        self.set_length(dst, Length::Local(v.0));
        (dst, NATS)
    }

    pub(super) fn literal_list(&mut self, next: u16) -> Option<Value> {
        self.eat(LBracket)?;
        let list = self.list_items(None, None, next)?;
        self.eat(RBracket)?;
        Some(list)
    }

    /// The items between brackets, after those of `list`.
    pub(super) fn list_items(
        &mut self,
        mut list: Option<Value>,
        mut expected: Option<Ty>,
        next: u16,
    ) -> Option<Value> {
        loop {
            let (made, spread) = self.items_and_spread(list, expected, next)?;
            if !spread || self.eat(Comma).is_none() || self.kind() == RBracket {
                return Some(made);
            }
            expected = self.item_of(made.1).or(expected);
            list = Some(made);
        }
    }

    /// Items up to the end or to a list after `*`, and whether there is one.
    fn items_and_spread(
        &mut self,
        list: Option<Value>,
        expected: Option<Ty>,
        next: u16,
    ) -> Option<(Value, bool)> {
        let mark = self.ssa.mark();
        let base = self.inputs.len();
        // A later item can say how to store the results before it.
        let mut results = vec![];
        let mut item = NUM;
        while self.kind() != RBracket && self.kind() != Star {
            let x = self.written(expected, next)?;
            if !results.is_empty() || self.inputs.len() == base && self.is_outcome(x) {
                results.push(x);
            } else {
                item = self.add_item(x, base, item)?;
            }
            if self.eat(Comma).is_none() {
                break;
            }
        }
        let tail = match self.eat(Star) {
            Some(()) => Some(self.spread(next)?),
            None => None,
        };
        if !results.is_empty() {
            let expected = expected.or_else(|| self.item_of(tail?.1));
            item = self.add_results(&results, expected, base)?;
        }
        let mut t = if self.inputs.len() == base {
            self.types.empty_list()
        } else {
            self.types.list(item)?
        };
        for (_, other) in list.into_iter().chain(tail) {
            t = self.types.common(t, other)?;
        }
        let made = if let Some((v, _)) = list {
            self.extend(v, base, t, tail.map(|v| v.0))?
        } else {
            let errors = self.inner_errors(base).filter(|_| tail.is_none());
            let dst = self.finish_list(mark, base, t, tail.map(|v| v.0))?;
            self.set_inner(dst, errors);
            dst
        };
        Some(((made, t), tail.is_some()))
    }

    /// The list after `*`.
    fn spread(&mut self, next: u16) -> Option<Value> {
        let v = self.expr(next)?;
        Some(self.materialize(v))
    }

    /// Put items at the end of a list, and then those of another.
    fn extend(&mut self, mut list: Val, base: usize, t: Ty, tail: Option<Val>) -> Option<Val> {
        if self.inputs.len() - base > APPENDS {
            let items = self.array(base, t, None)?;
            list = self.ssa.host(Host::Concat, &[list, items], t);
        } else if self.inputs.len() > base {
            let item = self.types.item(t)?;
            for x in self.inputs.split_off(base) {
                list = self.append((list, t), (x, item))?.0;
            }
        }
        Some(match tail {
            Some(tail) => self.ssa.host(Host::Concat, &[list, tail], t),
            None => list,
        })
    }

    /// Store an item, and return the type of the items.
    #[inline]
    fn add_item(&mut self, x: Value, base: usize, item: Ty) -> Option<Ty> {
        let first = self.inputs.len() == base;
        let x = if first || item == NUM {
            x
        } else {
            self.like(x, item)?
        };
        let (x, u) = self.stored(x)?;
        let u = self.types.root(u);
        self.inputs.push(x);
        if first {
            return Some(u);
        }
        if u == NUM && item == NUM {
            return Some(item);
        }
        self.types.common(item, u)
    }

    #[inline]
    fn is_outcome(&mut self, x: Value) -> bool {
        (x.1 >= TRY || x.1 == FAILED || super::boxed::untyped(x.1))
            && (self.is_result(x.1) || self.carries(x))
    }

    #[inline(never)]
    fn add_results(&mut self, results: &[Value], expected: Option<Ty>, base: usize) -> Option<Ty> {
        let expected = expected
            .or_else(|| results.iter().find(|&&x| self.carries(x)).map(|x| x.1))
            .or_else(|| results.iter().find(|x| x.1 != FAILED).map(|x| x.1))
            .unwrap_or(FAILED);
        let mut item = NUM;
        for &x in results {
            let x = self.like(x, expected)?;
            item = self.add_item(x, base, item)?;
        }
        Some(item)
    }

    fn finish_list(&mut self, mark: usize, base: usize, t: Ty, tail: Option<Val>) -> Option<Val> {
        let values = &self.inputs[base..];
        let dst = match (tail, values) {
            (Some(rest), []) => rest,
            (Some(rest), &[x]) => {
                let item = self.types.item(t)?;
                self.cons((x, item), rest, t)?
            }
            (Some(rest), _) => {
                let dst = self.array(base, t, Some(rest))?;
                return Some(self.ssa.host(Host::Concat, &[dst, rest], t));
            }
            (None, _) => {
                let Some(dst) = self.ssa.literals(mark, values, t) else {
                    return self.array(base, t, None);
                };
                self.set_length(dst, Length::Exact(crate::ssa::narrow(values.len())));
                dst
            }
        };
        self.inputs.truncate(base);
        Some(dst)
    }

    /// A list with the values from `base`, and with room for those of `rest`.
    pub(super) fn array(&mut self, base: usize, t: Ty, rest: Option<Val>) -> Option<Val> {
        let values = self.inputs.split_off(base);
        let len = values.len();
        let item = self.types.item(t).unwrap_or(t);
        let n = self.ssa.int(len.try_into().ok()?);
        let size = match rest {
            Some(rest) => {
                let more = self.bound(rest);
                self.ssa.binary(Bin::Add, n, more, U64)
            }
            None => n,
        };
        let dst = self.ssa.host(Host::Array, &[size], t);
        if rest.is_some() {
            let length = self.ssa.int(-1);
            self.ssa.store(dst, length, n);
        }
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
        let held = take(&mut self.held);
        self.attempts.expected = expected;
        self.depth += 1;
        self.function(id)?;
        self.depth -= 1;
        (self.lists, self.attempts) = saved;
        self.held = held;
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
