//! Write out each step of a short loop while inlining its calls. The index and
//! the items of a constant list are then constants in the step and its callees.
use super::{
    Args, Bin, Block, BlockId, Body, COPY_LIMIT, Calls, End, Host, Inst, LARGE, Repr, State, Val,
    Writer, replaces, wide,
};

/// A loop that counts up from zero to a constant.
struct Counted {
    index: Val,
    count: usize,
    /// The block that jumps back, and what it passes.
    last: usize,
    next: Args,
    items: Option<Items>,
    /// The blocks that stop the loop early, by setting the index to the count.
    stops: Vec<usize>,
}

/// What each step starts by reading from a constant list, or from a new one that
/// nothing else reads.
#[derive(Clone, Copy)]
struct Items {
    list: Val,
    /// What makes the list.
    from: Inst,
    /// How many words an item has.
    width: usize,
    /// How many instructions find the first word of an item, and then read words.
    first: usize,
    reads: usize,
}

impl Body<'_> {
    /// The instruction before block `end` that gives `x`.
    fn defined(self, end: usize, x: Val) -> Option<Inst> {
        let code = self.blocks[..end]
            .iter()
            .rev()
            .map(|b| &self.code[b.range()])
            .find(|code| code.first().is_some_and(|c| c.0 <= x))?;
        code.iter().find(|c| c.0 == x).map(|c| c.1)
    }

    /// Whether to write out the steps of some loop.
    pub(super) fn unrolls(self, calls: &Calls<'_>) -> bool {
        (1..self.blocks.len()).any(|i| self.short(i, calls).is_some())
    }

    /// The loop whose body starts at block `i`, if it's worth writing out.
    fn short(self, i: usize, calls: &Calls<'_>) -> Option<Counted> {
        let counted = self.counted(i)?;
        let known = counted.items.is_some();
        let body = &self.blocks[i..=counted.last];
        let mut size = 0;
        let mut constant = vec![counted.index];
        for block in body {
            size += block.code.len() + usize::from(!block.code.is_empty());
            for &(v, inst) in &self.code[block.range()] {
                // Arithmetic on the index and constants is done while compiling.
                let fixed = |v: &Val| {
                    constant.contains(v) || matches!(self.defined(i - 1, *v), Some(Inst::Num(_)))
                };
                if match inst {
                    Inst::Num(_) => true,
                    Inst::Binary(_, a, b) => [a, b].iter().all(fixed),
                    _ => false,
                } {
                    constant.push(v);
                    size -= 1;
                }
                if let Inst::Call(to, _) = inst {
                    let callee = calls.functions[to.index()];
                    if !known && !matches!(callee.state, State::Inline(_)) {
                        return None;
                    }
                    size += calls.all.get(wide(callee.body)).code.len();
                }
            }
        }
        // Without known items a copy only saves the counting, so the loop must
        // be small and run often. A step that can stop the loop saves more.
        let limit = match (counted.stops.is_empty(), known) {
            (false, _) => 3 * LARGE,
            (_, true) => COPY_LIMIT,
            _ => LARGE,
        };
        let around = |b: &Block| matches!(b.end, End::Jump(to, _) if to.index() < i - 1);
        (counted.count.saturating_mul(size) <= limit
            && (known || calls.often || self.blocks[counted.last + 1..].iter().any(around)))
        .then_some(counted)
    }

    /// `Builder::loop_start` gives a loop one entry and one back edge. Require a
    /// body from block `i` that only jumps forward and advances by one.
    fn counted(self, i: usize) -> Option<Counted> {
        let [pre, header, ..] = self.blocks.get(i.checked_sub(2)?..)? else {
            return None;
        };
        if header.code.len() != 1 {
            return None;
        }
        let (Bin::Lt, index, limit, yes, no) = header.test(self.code)? else {
            return None;
        };
        let last = no.index().checked_sub(1)?;
        let tail = self.blocks.get(last).filter(|_| last >= i)?;
        let (End::Jump(to, init), End::Jump(back, next)) = (pre.end, tail.end) else {
            return None;
        };
        let op = |x| self.defined(i - 1, x);
        let start = op(*self.args(init).first()?)?;
        let (Inst::Num(0), Inst::Num(count @ 1..)) = (start, op(limit)?) else {
            return None;
        };
        if (yes.index(), to.index(), back.index()) != (i, i - 1, i - 1)
            || header.params().next() != Some(index)
            || !self.forward(i..last)
        {
            return None;
        }
        let stops = self.stops(i..last, (index, count), next)?;
        Some(Counted {
            index,
            count: usize::try_from(count).ok()?,
            last,
            next,
            items: self.items_read(i, index, count),
            stops,
        })
    }

    /// The blocks of a loop's body that stop it early. They jump to the last one,
    /// which either advances the index or takes it from every block before it.
    fn stops(
        self,
        body: std::ops::Range<usize>,
        (index, count): (Val, i64),
        next: Args,
    ) -> Option<Vec<usize>> {
        let last = body.end;
        let advances = |v: Val| {
            matches!(self.defined(last + 1, v), Some(Inst::Binary(Bin::Add, a, one))
                if a == index && matches!(self.defined(last + 1, one), Some(Inst::Num(1))))
        };
        let mut stops = vec![];
        if advances(*self.args(next).first()?) {
            return Some(stops);
        }
        let (header, tail) = (&self.blocks[body.start - 1], &self.blocks[last]);
        let mut params = tail.params().zip(header.params());
        if !tail.params().eq(self.args(next).iter().copied())
            || params.any(|(a, b)| self.repr[a.index()] != self.repr[b.index()])
        {
            return None;
        }
        for j in body {
            if let End::Jump(to, args) = self.blocks[j].end
                && to.index() == last
            {
                let to = self.args(args)[0];
                if matches!(self.defined(last, to), Some(Inst::Num(n)) if n == count) {
                    stops.push(j);
                } else if !advances(to) {
                    return None;
                }
            }
        }
        Some(stops)
    }

    /// Whether these blocks only jump to later ones, up to the next.
    fn forward(self, blocks: std::ops::Range<usize>) -> bool {
        blocks.clone().all(|i| {
            let mut end = self.blocks[i].end;
            let mut forward = !matches!(end, End::Return(_));
            end.each_target(|to| forward &= (i + 1..=blocks.end).contains(&to.index()));
            forward
        })
    }

    /// The items that block `i` starts by reading from a constant list.
    fn items_read(self, i: usize, index: Val, count: i64) -> Option<Items> {
        let code = &self.code[self.blocks[i].range()];
        let (first, at, width) = match *code {
            [
                (n, Inst::Num(width)),
                (at, Inst::Binary(Bin::Mul, x, y)),
                ..,
            ] if (x, y) == (index, n) => (2, at, width),
            _ => (0, index, 1),
        };
        let width = usize::try_from(width).ok()?;
        let size = usize::try_from(count).ok()?.checked_mul(width)?;
        let Inst::Read(list, ..) = code.get(first)?.1 else {
            return None;
        };
        let read = |c: &&(Val, Inst)| matches!(c.1, Inst::Read(x, i, _) if (x, i) == (list, at));
        let reads = code[first..].iter().take_while(read).count();
        let from = self.defined(i - 1, list).filter(|_| reads > 0)?;
        let known = match from {
            Inst::Global(_) | Inst::Literal(..) => true,
            Inst::Host(Host::Array, _) => {
                self.replaceable(list, &code[first..][..reads], width, size)
            }
            _ => false,
        };
        known.then_some(Items {
            list,
            from,
            width,
            first,
            reads,
        })
    }

    /// Whether the words of a new list can replace these reads in each copy of a loop.
    /// Its `size` words are stored right after the allocation, and nothing else uses it.
    fn replaceable(self, list: Val, reads: &[(Val, Inst)], width: usize, size: usize) -> bool {
        // A record or a result of another type can have its fields elsewhere.
        let fits =
            |from: Repr, to: Repr| from == to || (to.exact() || to.wraps()) && replaces(from, to);
        let reads_as = |(at, x): (usize, Val)| {
            reads.iter().all(|&(v, inst)| {
                !matches!(inst, Inst::Read(_, _, i) if usize::from(i) == at % width)
                    || fits(self.repr[x.index()], self.repr[v.index()])
            })
        };
        self.writes(list).map(|w| w.0).eq(0..size)
            && self.writes(list).all(reads_as)
            && self.uses(list) == size + reads.len()
    }

    /// The words stored right after the allocation of a list, and where they go.
    fn writes(self, list: Val) -> impl Iterator<Item = (usize, Val)> {
        let start = self.code.partition_point(|c| c.0 <= list);
        let block = self.blocks.iter().map(Block::range);
        let end = block.map(|b| b.end).find(|&end| end >= start);
        let mut place = (list, 0);
        self.code[start..end.unwrap_or(start)]
            .iter()
            .map_while(move |&(v, inst)| {
                Some(match inst {
                    Inst::Num(n) => {
                        place = (v, usize::try_from(n).ok()?);
                        None
                    }
                    Inst::Store(to, at, x, i) if (to, at) == (list, place.0) => {
                        Some((place.1 + usize::from(i), x))
                    }
                    _ => return None,
                })
            })
            .flatten()
    }

    /// How many times a function names a value.
    fn uses(self, x: Val) -> usize {
        let mut uses = 0;
        let mut count = |v: Val| uses += usize::from(v == x);
        for &(_, inst) in self.code {
            inst.inputs(self.operands, &mut count);
        }
        for block in self.blocks {
            match block.end {
                End::Jump(_, args) | End::Return(args) => {
                    self.args(args).iter().copied().for_each(&mut count);
                }
                End::Branch(v, ..) => count(v),
            }
        }
        uses
    }
}

impl Writer {
    /// For an array initialized in order, copy the words of its items without the
    /// stores.
    fn records_from(&mut self, table: Body<'_>, list: Val) -> Option<Vec<Val>> {
        let array = table.code.iter().position(|c| c.0 == list)?;
        let (fields, [(_, Inst::Host(Host::Array, _)), writes @ ..]) = table.code.split_at(array)
        else {
            return None;
        };
        if !fields
            .iter()
            .all(|x| matches!(x.1, Inst::Num(_) | Inst::Record(_)))
        {
            return None;
        }
        let mut items = Vec::with_capacity(writes.len());
        let mut place = (list, 0);
        for &(v, inst) in writes {
            match inst {
                Inst::Num(i) => place = (v, i),
                Inst::Store(to, at, x, i)
                    if (to, at) == (list, place.0)
                        && x < list
                        && usize::try_from(place.1).ok()? + usize::from(i) == items.len() =>
                {
                    items.push(x);
                }
                _ => return None,
            }
        }
        let base = self.names.len();
        self.names.resize(base + table.repr.len(), Val::NONE);
        for &pair in fields {
            self.instruction(table, base, 0, pair);
        }
        for item in &mut items {
            *item = self.names[base + item.index()];
        }
        self.names.truncate(base);
        Some(items)
    }

    /// The words of every item, which are all that the list has.
    fn words(
        &mut self,
        f: Body<'_>,
        x: Items,
        count: usize,
        repr: Repr,
        calls: &Calls<'_>,
    ) -> Option<Vec<Val>> {
        let words = match x.from {
            Inst::Host(..) => self.forwarded(f, x.list),
            _ => self.items(f, x.from, count, repr, calls)?,
        };
        (words.len() == count * x.width).then_some(words)
    }

    /// The words of a new list that only an unrolled loop reads. Leave out the list.
    fn forwarded(&mut self, f: Body<'_>, list: Val) -> Vec<Val> {
        let words = f.writes(list).map(|w| self.names[w.1.index()]).collect();
        let list = self.names[list.index()];
        let start = self.ssa.code.partition_point(|c| c.0 < list);
        for (v, inst) in &mut self.ssa.code[start..] {
            if *v == list || matches!(inst, Inst::Store(to, ..) if *to == list) {
                *inst = Inst::Num(0);
                self.ssa.repr[v.index()] = Repr::NUMERAL;
            }
        }
        words
    }

    fn items(
        &mut self,
        f: Body<'_>,
        list: Inst,
        count: usize,
        repr: Repr,
        calls: &Calls<'_>,
    ) -> Option<Vec<Val>> {
        let Inst::Global(slot) = list else {
            let Inst::Literal(start, end) = list else {
                return None;
            };
            if repr.pointer() || wide(end - start) != count {
                return None;
            }
            return Some(
                f.literals[wide(start)..wide(end)]
                    .iter()
                    .map(|&n| self.push(Inst::Num(n), repr))
                    .collect(),
            );
        };
        let id = calls.constants[usize::from(slot) - 1];
        let table = calls.all.get(wide(calls.functions[id].body));
        let [block] = table.blocks else { return None };
        let End::Return(args) = block.end else {
            return None;
        };
        let &[array] = table.args(args) else {
            return None;
        };
        if table.code.len() > COPY_LIMIT {
            return None;
        }
        if let [(_, literal @ Inst::Literal(..))] = table.code {
            return self.items(table, *literal, count, repr, calls);
        }
        self.records_from(table, array)
    }

    /// Write out every step of a loop whose body starts at block `i`. Return the
    /// last block of the body.
    pub(super) fn unroll(&mut self, f: Body<'_>, i: usize, calls: &Calls<'_>) -> Option<usize> {
        let Counted {
            index,
            count,
            last,
            next,
            items,
            stops,
        } = f.short(i, calls)?;
        let limit = i64::try_from(count).ok()?;
        let (start, reads, words) = match items {
            Some(x) => {
                let (start, code) = f.code[f.blocks[i].range()].split_at(x.first);
                let words = self.words(f, x, count, f.repr[code[0].0.index()], calls)?;
                (start, &code[..x.reads], words)
            }
            None => (&[][..], &[][..], vec![]),
        };
        let width = words.len() / count;
        self.ssa.blocks[self.starts[i - 1].index()].end =
            End::Jump(BlockId::new(i), Args::default());
        let first = wide(f.blocks[i - 1].params.start);
        let mut stopped = vec![];
        for (step, n) in (0..count).zip(0..) {
            self.names[index.index()] = self.push(Inst::Num(n), f.repr[index.index()]);
            self.code(f, 0, 0, start, None);
            for &(v, inst) in reads {
                if let Inst::Read(_, _, word) = inst {
                    self.names[v.index()] = words[step * width + usize::from(word)];
                }
            }
            let skip = start.len() + reads.len();
            self.append_step(f, i..last + 1, skip, calls, (&stops, &mut stopped));
            self.carry(f, next, first);
        }
        if !stopped.is_empty() {
            self.meet(f, first..first + next.len(), limit, &stopped);
        }
        self.end(End::Jump(BlockId::new(last + 1), Args::default()), true);
        // The blocks after the first are part of the copies.
        self.starts.resize(last + 1, self.starts[i]);
        Some(last)
    }

    /// Name the parameters of a loop, from `first`, after what a step passes on.
    fn carry(&mut self, f: Body<'_>, next: Args, first: usize) {
        let end = self.names.len();
        for x in f.args(next) {
            self.names.push(self.names[x.index()]);
        }
        self.names.copy_within(end.., first);
        self.names.truncate(end);
        self.convert(first, &f.repr[first..], next.len());
    }

    /// Start a block for what follows a loop. Its parameters are the values that the
    /// last step leaves in `names`, or that the blocks in `stopped` pass. The first of
    /// both is an index, which is now `count`.
    fn meet(&mut self, f: Body<'_>, names: std::ops::Range<usize>, count: i64, stopped: &[usize]) {
        let index = names.start;
        let names = index + 1..names.end;
        let args = self.names[names.clone()].iter().copied();
        let args = self.ssa.arguments(args);
        let exit = BlockId::new(self.ssa.blocks.len());
        self.end(End::Jump(exit, args), true);
        let first = self.start(f.repr[names.clone()].iter().copied());
        for (k, i) in names.enumerate() {
            self.names[i] = first + k;
        }
        for &block in stopped {
            let end = &mut self.ssa.blocks[block].end;
            if let End::Jump(_, args) = *end {
                let args = args.range();
                *end = End::Jump(exit, Args::new(args.start + 1..args.end));
            }
        }
        self.names[index] = self.push(Inst::Num(count), f.repr[index]);
    }

    /// Append the body of a loop to the current block, without its first `skip`
    /// instructions or the jump back. Add the copies of the blocks in `stops` to
    /// `stopped`, without deciding where they jump.
    fn append_step(
        &mut self,
        f: Body<'_>,
        body: std::ops::Range<usize>,
        skip: usize,
        calls: &Calls<'_>,
        (stops, stopped): (&[usize], &mut Vec<usize>),
    ) {
        self.unrolling = true;
        let first = self.starts.len();
        for i in body.clone() {
            let block = &f.blocks[i];
            let mut code = &f.code[block.range()];
            if i == body.start {
                code = &code[skip..];
            } else {
                self.enter(f, 0, i, None);
            }
            self.code(f, 0, 0, code, Some(calls));
            if i + 1 != body.end {
                let end = self.renamed_end(f, 0, block.end);
                self.end(end, !block.code.is_empty());
                if stops.contains(&i) {
                    stopped.push(self.block().index());
                }
            }
        }
        let starts = &self.starts[first..];
        for start in starts {
            if stopped.last().is_some_and(|&b| b + 1 >= start.index())
                && stopped.contains(&(start.index() - 1))
            {
                continue;
            }
            self.ssa.blocks[start.index() - 1]
                .end
                .each_target(|t| *t = starts[t.index() - body.start - 1]);
        }
        self.starts.truncate(first);
        self.unrolling = false;
    }
}
