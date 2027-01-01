//! A fold and a recursive call on the rest of a list have the same inputs
//! at each item. The recursive version takes its initial state from its caller.
use super::{Bin, Body, End, FunId, Functions, Inst, LARGE, Repr, Val, wide};
use crate::check::{BOOL, INT};

pub(super) struct Reader<'a> {
    pub(super) f: Body<'a>,
    pub(super) seed: Body<'a>,
    pub(super) initial: &'a [Val],
    pub(super) next: &'a [Val],
    pub(super) result: Val,
    state: Val,
    index: Val,
}

impl Reader<'_> {
    pub(super) fn states(&self) -> impl Iterator<Item = Repr> + Clone + '_ {
        self.next.iter().enumerate().map(|(i, &v)| {
            let slot = if self.record() { v } else { self.state + i };
            self.f.repr[slot.index()].owned()
        })
    }

    fn seeded(mut self, direct: bool) -> Option<Self> {
        if self.record() {
            self.initial = self.seed.fields(self.initial)?;
            self.next = self.f.fields(self.next)?;
        }
        if direct
            && !self
                .initial
                .iter()
                .all(|&v| matches!(self.seed.op(v), Some(Inst::Num(_))))
        {
            return None;
        }
        Some(self)
    }

    fn record(&self) -> bool {
        self.f.repr[self.state.index()].is_record()
    }

    /// Bind this reader's state to its part of the loop parameters.
    pub(super) fn bind(&self, first: &mut Val, index: Option<Val>) -> Vec<Val> {
        let mut names = vec![Val::NONE; self.f.repr.len()];
        if self.record() {
            for &(v, inst) in self.f.run() {
                if let Inst::Field(x, n) = inst
                    && x == self.state
                {
                    names[v.index()] = *first + wide(n);
                }
            }
        } else {
            for i in 0..self.next.len() {
                names[self.state.index() + i] = *first + i;
            }
        }
        *first = *first + self.next.len();
        if let Some(i) = index {
            names[self.index.index()] = i;
        }
        names
    }
}

impl Functions {
    pub(super) fn reader<'a>(
        &'a self,
        read: Body<'a>,
        caller: Body<'a>,
        args: &'a [Val],
    ) -> Option<Reader<'a>> {
        let reader = if read.blocks.len() == 1 {
            self.walk_reader(read, caller, args)?
        } else if read.arity() == 1 {
            read.fold_reader()?
        } else {
            return None;
        };
        reader.valid().then_some(reader)
    }

    /// The wrapper from `Builder::walk` adds a position starting at zero.
    /// The caller can supply the initial state or forward to a call that does.
    fn walk_reader<'a>(
        &'a self,
        read: Body<'a>,
        caller: Body<'a>,
        args: &'a [Val],
    ) -> Option<Reader<'a>> {
        let body = |id: FunId| {
            let entry = self.table[id.index()];
            (!entry.framed).then(|| self.all.get(wide(entry.body)))
        };
        let (seed, wrapper, inputs) = if read.arity() == 1 {
            let (scan, inputs) = read.forwarded()?;
            if inputs.first() != Some(&Val::new(0)) {
                return None;
            }
            (read, body(scan)?, inputs)
        } else {
            (caller, read, args)
        };
        let initial = inputs.get(1..)?;
        let (walk, args) = wrapper.forwarded()?;
        let (&zero, params) = args.split_last()?;
        if initial.is_empty()
            || params.iter().copied().ne(wrapper.blocks[0].params())
            || !matches!(wrapper.op(zero), Some(Inst::Num(0)))
        {
            return None;
        }
        let f = body(walk)?;
        if f.code.len() > LARGE || f.arity() != inputs.len() + 1 {
            return None;
        }
        let index = Val::new(inputs.len());
        let (next, result) = f.walk_step(walk, index)?;
        Reader {
            f,
            seed,
            initial,
            next,
            result,
            state: Val::new(1),
            index,
        }
        .seeded(read.arity() != 1)
    }
}

impl<'a> Body<'a> {
    fn fields(self, values: &[Val]) -> Option<&'a [Val]> {
        let &[v] = values else { return None };
        let Inst::Record(args) = self.op(v)? else {
            return None;
        };
        Some(&self.operands[args.range()])
    }

    fn forwarded(self) -> Option<(FunId, &'a [Val])> {
        let [code @ .., (v, Inst::Call(to, args))] = self.code else {
            return None;
        };
        (self.blocks.len() == 1
            && *v == self.final_value()?
            && code
                .iter()
                .all(|&(_, op)| matches!(op, Inst::Num(_) | Inst::Binary(..) | Inst::Record(_))))
        .then_some((*to, &self.operands[args.range()]))
    }

    fn walk_step(self, walk: FunId, index: Val) -> Option<(&'a [Val], Val)> {
        let [head, empty, more, step, done] = self.blocks else {
            return None;
        };
        let (Bin::Eq, len, at, yes, no) = head.test(self.code)? else {
            return None;
        };
        let End::Jump(to, _) = more.end else {
            return None;
        };
        if (yes.index(), no.index(), to.index()) != (1, 2, 3)
            || index != at
            || !self.list_length(len)
            || !done.code.is_empty()
            || done.params().ne([self.final_value()?])
        {
            return None;
        }
        let arm = |end| match end {
            End::Jump(to, args) if to.index() == 4 && args.len() == 1 => Some(self.args(args)[0]),
            _ => None,
        };
        let &(result, Inst::Call(id, args)) = self.code[step.range()].last()? else {
            return None;
        };
        let [list, next @ .., advance] = &self.operands[args.range()] else {
            return None;
        };
        if result != arm(step.end)?
            || id != walk
            || *list != Val::new(0)
            || !self.advances(index, *advance)
        {
            return None;
        }
        Some((next, arm(empty.end)?))
    }

    fn fold_reader(self) -> Option<Reader<'a>> {
        let [pre, head, step, _] = self.blocks else {
            return None;
        };
        let (Bin::Lt, index, len, yes, no) = head.test(self.code)? else {
            return None;
        };
        let (End::Jump(to, start), End::Jump(back, next)) = (pre.end, step.end) else {
            return None;
        };
        let ([zero, initial @ ..], [advance, value @ ..]) =
            (&self.operands[start.range()], &self.operands[next.range()])
        else {
            return None;
        };
        if (to.index(), back.index(), yes.index(), no.index()) != (1, 1, 2, 3)
            || head.params().next() != Some(index)
            || head.params.len() != initial.len() + 1
            || initial.is_empty()
            || self.repr[index.index() + 1].is_record()
            || !matches!(self.op(*zero), Some(Inst::Num(0)))
            || !self.list_length(len)
            || !self.advances(index, *advance)
        {
            return None;
        }
        Some(Reader {
            f: self,
            seed: self,
            initial,
            state: index + 1,
            next: value,
            result: self.final_value()?,
            index,
        })
    }

    fn list_length(self, len: Val) -> bool {
        matches!(self.op(len), Some(Inst::Length(v)) if v == Val::new(0))
    }

    fn advances(self, index: Val, next: Val) -> bool {
        matches!(self.op(next), Some(Inst::Binary(Bin::Add,x,y)) if x==index && matches!(self.op(y),Some(Inst::Num(1))))
    }
}

impl Reader<'_> {
    fn valid(&self) -> bool {
        let list = Val::new(0);
        self.initial.len() == self.next.len()
            && !self.next.is_empty()
            && self
                .states()
                .all(|ty| matches!(ty.ty(), INT..=BOOL) && ty != Repr::NUMERAL)
            && self.f.run().all(|&(v, op)| {
                v != Val::NONE
                    && match op {
                        Inst::Num(_) | Inst::Binary(..) | Inst::Length(_) | Inst::Words(..) => true,
                        Inst::Read(x, i, _) => x == list && self.f.offset(i, self.index, list),
                        Inst::Field(x, i) => {
                            self.record()
                                && x == self.state
                                && self.next.get(wide(i)).is_some_and(|next| {
                                    self.f.repr[next.index()].owned()
                                        == self.f.repr[v.index()].owned()
                                })
                        }
                        Inst::Record(_) => self.record(),
                        Inst::Call(..) => {
                            self.f.code.last().is_some_and(|c| c.0 == v) && self.f.arity() > 1
                        }
                        _ => false,
                    }
            })
    }
}
