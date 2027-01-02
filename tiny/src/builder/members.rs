//! Puts the members of a tuple in the record or the list item that holds it, in place
//! of a pointer to the tuple.
//!
//! Whether a field of a type such as `Slot(k, v)` holds a tuple is only known once its
//! arguments are, so this changes finished functions.
use super::Builder;
use crate::check::{END_LIST, Holder, RECORDS, STRIDE, Ty, Types, payload};
use crate::ssa::{Args, Block, End, Inst, Repr, Ssa, Val, narrow, wide};
use std::rc::Rc;

/// What each value holds, if it's such a record or a list of them.
pub(super) type Holders = Vec<Option<Rc<Holder>>>;

/// What a record or the items of a list hold, before the list has the type for items side
/// by side.
pub(super) fn holder(types: &Types, ty: Ty) -> Option<&Rc<Holder>> {
    let ty = payload(ty).unwrap_or(ty);
    types.holder(if (RECORDS..=END_LIST).contains(&ty) {
        ty - STRIDE
    } else {
        ty
    })
}

struct Writer<'a> {
    old: &'a Ssa,
    holders: &'a Holders,
    ssa: Ssa,
    /// The new number of each value.
    names: Vec<Val>,
    /// The fields of each record that the function makes.
    fields: Vec<Option<Args>>,
}

impl Builder {
    /// Find the values that hold tuples, or nothing if there are none.
    pub(super) fn holders(&self, types: &Types) -> Holders {
        let holder = |repr: &Repr| holder(types, repr.ty());
        if !types.holds() || !self.ssa.repr.iter().any(|r| holder(r).is_some()) {
            return vec![];
        }
        self.ssa.repr.iter().map(|r| holder(r).cloned()).collect()
    }

    pub(super) fn hold_members(&mut self, holders: &Holders) {
        let old = std::mem::take(&mut self.ssa);
        let count = old.repr.len();
        let mut out = Writer {
            old: &old,
            holders,
            ssa: Ssa {
                constant: old.constant,
                vectors: old.vectors,
                framed: old.framed,
                literals: old.literals.clone(),
                ..Ssa::default()
            },
            names: vec![Val::NONE; count],
            fields: vec![None; count],
        };
        out.function();
        self.ssa = out.ssa;
    }
}

impl Writer<'_> {
    fn function(&mut self) {
        let old = self.old;
        for block in &old.blocks {
            let params = narrow(self.ssa.repr.len());
            for p in block.params() {
                self.names[p.index()] = self.value(old.repr[p.index()]);
            }
            let params = params..narrow(self.ssa.repr.len());
            let code = narrow(self.ssa.code.len());
            for &(v, inst) in &old.code[block.range()] {
                self.instruction(v, inst);
            }
            let end = match block.end {
                End::Jump(to, args) => End::Jump(to, self.arguments(args)),
                End::Return(args) => End::Return(self.arguments(args)),
                End::Branch(v, yes, no) => End::Branch(self.name(v), yes, no),
            };
            self.ssa.blocks.push(Block {
                params,
                code: code..narrow(self.ssa.code.len()),
                end,
            });
        }
        for &(status, field) in &old.absent {
            let pair = (self.name(status), self.name(field));
            self.ssa.absent.push(pair);
        }
    }

    fn name(&self, v: Val) -> Val {
        self.names.get(v.index()).copied().unwrap_or(v)
    }

    fn arguments(&mut self, args: Args) -> Args {
        let names = self.old.args(args).iter().map(|&v| self.names[v.index()]);
        self.ssa.arguments(names)
    }

    fn value(&mut self, repr: Repr) -> Val {
        self.ssa.repr.push(repr);
        Val::new(self.ssa.repr.len() - 1)
    }

    fn push(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = self.value(repr);
        self.ssa.code.push((v, inst));
        v
    }

    fn holder(&self, v: Val) -> Option<&Rc<Holder>> {
        self.holders.get(v.index())?.as_ref()
    }

    fn instruction(&mut self, v: Val, mut inst: Inst) {
        match inst {
            Inst::Field(x, i) if let Some(holder) = self.holder(x).cloned() => {
                let (x, at) = (self.name(x), narrow(holder.place(wide(i))));
                let read = |n| Inst::Field(x, at + n);
                return self.read(v, holder.members(wide(i)), read);
            }
            Inst::Read(x, index, i) if let Some(holder) = self.holder(x).cloned() => {
                let (x, index) = (self.name(x), self.name(index));
                let at = holder.place(i.into());
                let read = |n| Inst::Read(x, index, small(at + wide(n)));
                return self.read(v, holder.members(i.into()), read);
            }
            Inst::Store(x, index, y, i) | Inst::Replace(x, index, y, i)
                if let Some(holder) = self.holder(x).cloned() =>
            {
                return self.write(&holder, (v, inst), (x, index, y, i));
            }
            Inst::Record(args) => return self.record(v, args),
            Inst::Literal(from, to) if let Some(holder) = self.holder(v).cloned() => {
                inst = self.literal(&holder, v, wide(from)..wide(to));
            }
            _ => {
                if let Some(args) = inst.args() {
                    *args = self.arguments(*args);
                } else {
                    inst.rename(|v| self.name(v));
                }
            }
        }
        self.keep(v, inst);
    }

    /// An instruction that takes the place of the one for `v`.
    fn keep(&mut self, v: Val, inst: Inst) {
        if v == Val::NONE {
            self.ssa.code.push((v, inst));
        } else {
            self.names[v.index()] = self.push(inst, self.old.repr[v.index()]);
        }
    }

    /// Read a field, or make the tuple again from the members in its place.
    fn read(&mut self, v: Val, members: Option<&Rc<[Ty]>>, read: impl Fn(u32) -> Inst) {
        let Some(members) = members else {
            return self.keep(v, read(0));
        };
        let repr = self.old.repr[v.index()];
        let first = self.ssa.repr.len();
        for (n, &t) in (0..).zip(&**members) {
            let member = Repr::of(t);
            // Another constructor can have a zero there.
            let member = if repr.can_fail() {
                member.optional()
            } else {
                member
            };
            self.push(read(n), member);
        }
        let values = (first..self.ssa.repr.len()).map(Val::new);
        let args = self.ssa.arguments(values);
        self.fields[v.index()] = Some(args);
        let ty = repr.ty();
        let repr = Repr::of(payload(ty).unwrap_or(ty));
        self.names[v.index()] = if members.is_empty() {
            let start = narrow(self.ssa.literals.len());
            self.ssa.literals.push(0);
            self.push(Inst::Literal(start, start + 1), repr.borrowed())
        } else {
            self.push(Inst::Record(args), repr)
        };
    }

    /// The members of a tuple, or zeros for another constructor.
    fn members(&mut self, v: Val, members: &[Ty]) -> Vec<Val> {
        let name = self.name(v);
        if self.old.repr[v.index()] == Repr::MISSING {
            return vec![name; members.len()];
        }
        if let Some(args) = self.fields[v.index()] {
            return self.ssa.args(args).to_vec();
        }
        let read = |(n, &t)| self.push(Inst::Field(name, n), Repr::of(t));
        (0..).zip(members).map(read).collect()
    }

    fn write(
        &mut self,
        holder: &Holder,
        (v, inst): (Val, Inst),
        (x, index, y, i): (Val, Val, Val, u8),
    ) {
        let (at, known) = (holder.place(i.into()), holder.members(i.into()));
        let (list, index) = (self.name(x), self.name(index));
        let repr = self.old.repr[y.index()];
        // This can also be the length.
        let Some(members) = known.filter(|_| repr.is_record() || repr == Repr::MISSING) else {
            let (y, i) = (self.name(y), small(at));
            return self.keep(
                v,
                match inst {
                    Inst::Store(..) => Inst::Store(list, index, y, i),
                    _ => Inst::Replace(list, index, y, i),
                },
            );
        };
        for (n, y) in self.members(y, members).into_iter().enumerate() {
            let (i, repr) = (small(at + n), self.ssa.repr[y.index()]);
            let replaces = repr.exact() || crate::share::managed(repr.ty());
            let inst = match inst {
                Inst::Replace(..) if replaces => Inst::Replace(list, index, y, i),
                _ => Inst::Store(list, index, y, i),
            };
            self.keep(v, inst);
        }
    }

    fn record(&mut self, v: Val, args: Args) {
        let holder = self.holder(v).cloned();
        let mut fields = Vec::with_capacity(16);
        for (i, &x) in self.old.args(args).iter().enumerate() {
            match holder.as_ref().and_then(|h| h.members(i)) {
                Some(members) => fields.extend(self.members(x, members)),
                None => fields.push(self.name(x)),
            }
        }
        let args = self.ssa.arguments(fields);
        self.fields[v.index()] = Some(args);
        self.keep(v, Inst::Record(args));
    }

    /// Only a constructor without the tuple can be a literal, and has a zero there.
    fn literal(&mut self, holder: &Holder, v: Val, words: std::ops::Range<usize>) -> Inst {
        let old = self.old;
        let size = if old.repr[v.index()].is_record() {
            words.len()
        } else {
            holder.width()
        };
        let start = narrow(self.ssa.literals.len());
        for item in old.literals[words].chunks(size.max(1)) {
            for (i, &word) in item.iter().enumerate() {
                let count = holder.members(i).map_or(1, |members| members.len());
                self.ssa.literals.extend(std::iter::repeat_n(word, count));
            }
        }
        Inst::Literal(start, narrow(self.ssa.literals.len()))
    }
}

fn small(i: usize) -> u8 {
    i.try_into().unwrap()
}
