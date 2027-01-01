//! A function returning a shifted range can give the first number and its
//! length. Readers add the index to that number where they need an item.
use super::{Body, Functions, narrow, wide};
use crate::ssa::{Args, Bin, Block, End, Host, Inst, Repr, Val};

struct Series {
    start: Val,
    size: Args,
    item: Repr,
    end: usize,
}

impl Body<'_> {
    /// The call and its length become adjacent results in this block.
    /// Keep edits pending until every caller agrees.
    fn readers(
        self,
        id: usize,
        item: Repr,
        [start, _, code, ..]: [usize; 6],
        reads: &mut Vec<(usize, Inst)>,
        values: &mut Vec<usize>,
    ) -> Option<()> {
        for (at, &(list, inst)) in self.code.iter().enumerate() {
            let Inst::Call(to, _) = inst else {
                continue;
            };
            if to.index() != id {
                continue;
            }
            let block = self.blocks.partition_point(|b| b.range().end <= at);
            let &(v, Inst::Length(xs)) = self.code.get(at + 1)? else {
                return None;
            };
            if self.repr[v.index()] != Repr::WORD
                || v != list + 1
                || xs != list
                || self.blocks[block].range().end <= at + 1
            {
                return None;
            }
            let mut uses = 0;
            self.each_read(|x| uses += usize::from(x == list));
            values.push(start + list.index());
            reads.push((code + at + 1, Inst::Result(1)));
            let mut count = 1;
            for (i, &(result, inst)) in self.code.iter().enumerate() {
                if let Inst::Read(xs, index, 0) = inst
                    && xs == list
                    && self.repr[result.index()].owned() == item
                {
                    count += 1;
                    reads.push((code + i, Inst::Binary(Bin::Add, list, index)));
                }
            }
            if count != uses {
                return None;
            }
        }
        Some(())
    }
}

impl Functions {
    pub(super) fn series(&mut self) {
        for id in 1..self.table.len() {
            let entry = self.table[id];
            if entry.framed || entry.constant || entry.recursive {
                continue;
            }
            let f = self.all.get(wide(entry.body));
            let Some(plan) = f.series() else { continue };
            let mut reads = vec![];
            let mut values = vec![];
            let valid = self.table.iter().all(|func| {
                let body = wide(func.body);
                let start = self.all.start(body);
                self.all
                    .get(body)
                    .readers(id, plan.item, start, &mut reads, &mut values)
                    .is_some()
            });
            if !valid || values.is_empty() {
                continue;
            }
            let ty = f.repr[plan.start.index()].owned();
            let ssa = &mut self.spare;
            ssa.clear();
            f.append_to(ssa);
            ssa.code.truncate(plan.end);
            ssa.blocks.truncate(f.blocks.len() - 3);
            let size = ssa.code[plan.end - 1].0;
            ssa.repr[size.index()] = Repr::WORD;
            ssa.code[plan.end - 1].1 = Inst::Host(Host::ArraySize, plan.size);
            let results = ssa.arguments([plan.start, size]);
            ssa.blocks.last_mut().unwrap().end = End::Return(results);
            self.table[id].body = narrow(self.all.push(ssa));
            for (at, inst) in reads {
                self.all.all.code[at].1 = inst;
            }
            for value in values {
                self.all.all.repr[value] = ty;
            }
        }
    }
}

impl Body<'_> {
    /// Recognize a complete final loop writing first + i at each i.
    /// Its inputs dominate the allocation and it has no other effects.
    fn series(self) -> Option<Series> {
        let [earlier @ .., before, test, step, exit] = self.blocks else {
            return None;
        };
        let (End::Return(result), End::Jump(header, seed), End::Jump(back, changes)) =
            (exit.end, before.end, step.end)
        else {
            return None;
        };
        let (&[list], &[zero, _], &[next, _]) =
            (self.args(result), self.args(seed), self.args(changes))
        else {
            return None;
        };
        let (Bin::Lt, i, size, yes, no) = test.test(self.code)? else {
            return None;
        };
        if header.index() != earlier.len() + 1
            || back != header
            || yes.index() != header.index() + 1
            || no.index() != header.index() + 2
            || test.params().next() != Some(i)
            || test.range().len() != 1
            || !exit.range().is_empty()
        {
            return None;
        }
        let args = self.series_seed(before, list, zero, size, earlier)?;
        let (start, item) = self.series_step(step, list, i, next)?;
        Some(Series {
            start,
            item,
            size: args,
            end: before.range().end,
        })
    }

    fn series_seed(
        self,
        before: &Block,
        list: Val,
        zero: Val,
        size: Val,
        earlier: &[Block],
    ) -> Option<Args> {
        if !matches!(
            self.repr[list.index()].ty(),
            crate::check::INTS | crate::check::NATS
        ) {
            return None;
        }
        let &[
            ..,
            (initial, Inst::Num(0)),
            (made, Inst::Host(Host::Array, args)),
        ] = &self.code[before.range()]
        else {
            return None;
        };
        if made != list || self.args(args) != [size] || initial != zero {
            return None;
        }
        for b in earlier {
            let mut escapes = matches!(b.end, End::Return(_));
            let mut end = b.end;
            end.each_target(|t| escapes |= t.index() > earlier.len());
            if escapes {
                return None;
            }
        }
        Some(args)
    }

    fn series_step(self, step: &Block, list: Val, i: Val, next: Val) -> Option<(Val, Repr)> {
        let &[
            (item, Inst::Binary(Bin::Add, start, index)),
            (_, Inst::Store(xs, at, value, 0)),
            (one, Inst::Num(1)),
            (advanced, Inst::Binary(Bin::Add, counter, by)),
        ] = &self.code[step.range()]
        else {
            return None;
        };
        if index != i
            || at != i
            || advanced != next
            || counter != i
            || by != one
            || xs != list
            || value != item
            || start.index() >= list.index()
        {
            return None;
        }
        let item = self.repr[item.index()].owned();
        let base = self.repr[start.index()].owned();
        if !matches!(item, Repr::INT | Repr::NAT) || !(base == item || base == Repr::NUMERAL) {
            return None;
        }
        Some((start, item))
    }
}
