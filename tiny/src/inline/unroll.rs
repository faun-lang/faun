//! Copy a short traversal at the same time we inline its calls. The
//! arguments that come from the table are then constants in the callee.
use super::{
    Args, Bin, BlockId, Body, COPY_LIMIT, Calls, End, Host, Inst, Repr, Val, Writer, wide,
};

impl Body<'_> {
    /// `Builder::loop_start` gives a loop one entry and one back edge.
    /// Require a single block that reads at the index and advances by one.
    fn traversal(self, i: usize, args: Args) -> Option<(Val, Inst, usize)> {
        let [pre, header, step] = &self.blocks[i.checked_sub(2)?..=i] else {
            return None;
        };
        let End::Jump(to, init) = pre.end else {
            return None;
        };
        let End::Branch(test, yes, no) = header.end else {
            return None;
        };
        let &[(v, Inst::Binary(Bin::Lt, index, bound))] = &self.code[header.range()] else {
            return None;
        };
        if (to.index(), yes.index(), no.index(), test, index)
            != (i - 1, i, i + 1, v, header.params().next()?)
        {
            return None;
        }
        let &[
            (item, Inst::Read(list, at, 0)),
            ..,
            (one, Inst::Num(1)),
            (next, Inst::Binary(Bin::Add, left, right)),
        ] = &self.code[step.range()]
        else {
            return None;
        };
        if (at, left, right, next) != (index, index, one, self.args(args)[0]) {
            return None;
        }
        let op = |x| {
            self.code[pre.range()]
                .iter()
                .rev()
                .find(|pair| pair.0 == x)
                .map(|pair| pair.1)
        };
        let (Inst::Num(0), Inst::Num(n)) = (op(self.args(init)[0])?, op(bound)?) else {
            return None;
        };
        let count = usize::try_from(n).ok()?;
        (count != 0).then_some((item, op(list)?, count))
    }
}

impl Writer {
    /// For an array initialized in order, copy the values without the stores.
    fn records_from(&mut self, table: Body<'_>, list: Val, count: usize) -> Option<Vec<Val>> {
        let (made, writes) = table
            .code
            .split_at_checked(table.code.len().checked_sub(2 * count)?)?;
        let [fields @ .., (array, Inst::Host(Host::Array, _))] = made else {
            return None;
        };
        if *array != list
            || !fields
                .iter()
                .all(|x| matches!(x.1, Inst::Num(_) | Inst::Record(_)))
        {
            return None;
        }
        let mut items = Vec::with_capacity(count);
        for pair in writes.chunks_exact(2) {
            let &[(at, Inst::Num(i)), (_, Inst::Store(dst, index, item, 0))] = pair else {
                return None;
            };
            if dst != list || index != at || item >= list || usize::try_from(i).ok()? != items.len()
            {
                return None;
            }
            items.push(item);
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
        self.records_from(table, array, count)
    }

    pub(super) fn unroll(
        &mut self,
        f: Body<'_>,
        i: usize,
        calls: &Calls<'_>,
        args: Args,
    ) -> Option<()> {
        let (item, list, count) = f.traversal(i, args)?;
        let code = &f.code[f.blocks[i].range()];
        let mut size = code.len();
        for &(_, inst) in code {
            if let Inst::Call(to, _) = inst {
                let callee = calls.functions[to.index()];
                size += calls.all.get(wide(callee.body)).code.len();
            }
        }
        if count > COPY_LIMIT / size {
            return None;
        }
        let items = self.items(f, list, count, f.repr[item.index()], calls)?;
        self.ssa.blocks[self.starts[i - 1].index()].end =
            End::Jump(BlockId::new(i), Args::default());
        let first = wide(f.blocks[i - 1].params.start);
        for value in items {
            self.names[item.index()] = value;
            self.code(f, 0, 0, &code[1..], Some(calls));
            let end = self.names.len();
            for x in f.args(args) {
                self.names.push(self.names[x.index()]);
            }
            self.names.copy_within(end.., first);
            self.names.truncate(end);
            self.convert(first, &f.repr[first..], args.len());
        }
        self.end(End::Jump(BlockId::new(i + 1), Args::default()), true);
        Some(())
    }
}
