//! Walk a list by its position instead of copying its tail.
//!
//! In `f([x, *rest], n) -> f(rest, n + x)` the tail only goes back to `f`.
//! The body moves to a second function, which also takes the position where
//! each such list starts. `f` calls it with zeros, so its callers don't change.

use super::{Builder, End, Host, Inst, Ssa, Ty, U64, Val, narrow, wide};
use crate::{
    check::item,
    check::{Types, numerals},
    ssa::{Args, Bin, FunId, Repr},
};

/// A value that is the end of a parameter's list, or all of it.
#[derive(Clone, Copy)]
struct View {
    param: usize,
    shorter: bool,
}

struct Plan {
    views: Vec<Option<View>>,
    /// The views to copy where they start, because the same block or a loop
    /// needs a list. Other blocks copy the views that they need as lists.
    early: Vec<bool>,
    /// The parameters that get the end of their own list in a call.
    passed: Vec<bool>,
    /// The parameters that a loop would copy.
    kept: Vec<bool>,
    /// The first value of the block.
    first: usize,
}

impl Plan {
    fn new(ssa: &Ssa, this: FunId) -> Self {
        let arity = ssa.arity();
        let mut plan = Self {
            views: vec![None; ssa.repr.len()],
            early: vec![false; ssa.repr.len()],
            passed: vec![false; arity],
            kept: vec![false; arity],
            first: 0,
        };
        for (param, slot) in plan.views[..arity].iter_mut().enumerate() {
            let shorter = false;
            *slot = Some(View { param, shorter });
        }
        let blocks = ssa.blocks.iter().enumerate();
        let loops: Vec<_> = blocks
            .clone()
            .filter_map(|(last, b)| match b.end {
                End::Jump(to, _) if to.index() <= last => Some(to.index()..=last),
                _ => None,
            })
            .collect();
        for (i, block) in blocks {
            let looped = loops.iter().any(|l| l.contains(&i));
            plan.first = wide(block.params.start);
            for &(v, inst) in &ssa.code[block.range()] {
                plan.instruction(ssa, this, (v, inst), looped);
            }
            if let End::Jump(_, args) | End::Return(args) = block.end {
                for &x in ssa.args(args) {
                    plan.escape(x, looped);
                }
            }
        }
        plan
    }

    fn escape(&mut self, v: Val, looped: bool) {
        self.early[v.index()] |= looped || v.index() >= self.first;
        if looped && let Some(kept) = self.kept.get_mut(v.index()) {
            *kept = true;
        }
    }

    fn instruction(&mut self, ssa: &Ssa, this: FunId, (v, inst): (Val, Inst), looped: bool) {
        match inst {
            Inst::Length(_) | Inst::Read(..) | Inst::Host(Host::Prefix | Host::Sublist, _) => {}
            Inst::Host(Host::Suffix, args) => {
                let view = self.views[ssa.args(args)[0].index()];
                self.views[v.index()] = view.map(|view| View {
                    shorter: true,
                    ..view
                });
            }
            Inst::Call(f, args) if f == this => {
                for (param, &x) in ssa.args(args).iter().enumerate() {
                    match self.views[x.index()] {
                        Some(v) if v.param == param => self.passed[param] |= v.shorter,
                        _ => self.escape(x, looped),
                    }
                }
            }
            _ => inst.inputs(&ssa.operands, |x| self.escape(x, looped)),
        }
    }
}

struct Walk<'b> {
    builder: &'b mut Builder,
    this: FunId,
    walker: FunId,
    early: Vec<bool>,
    lists: Vec<Val>,
    /// The parameter and the start of each view of it.
    views: Vec<Option<(Val, Val)>>,
    /// The views that this block has copied.
    copies: Vec<(Val, Val)>,
    /// The last index that `word` computed in this block, after what it's for.
    words: Option<(Val, Val, Val)>,
    types: &'b mut Types,
}

impl Builder {
    /// Move the body to `walker` if it can walk a parameter. Return the
    /// function that calls it. No call has changed yet.
    pub(crate) fn walk(&mut self, this: FunId, walker: FunId, types: &mut Types) -> Option<Self> {
        let plan = Plan::new(&self.ssa, this);
        let arity = self.ssa.arity();
        let lists: Vec<_> = (0..arity)
            .filter(|&p| plan.passed[p] && !plan.kept[p])
            .map(Val::new)
            .collect();
        if lists.is_empty() {
            return None;
        }
        let caller = self.caller(walker, lists.len(), None);
        let values = self.ssa.repr.len();
        let mut views = vec![None; values];
        for &p in &lists {
            views[p.index()] = Some((p, self.value(U64)));
        }
        let count = lists.len();
        let mut walk = Walk {
            builder: self,
            this,
            walker,
            early: plan.early,
            lists,
            views,
            copies: vec![],
            words: None,
            types,
        };
        for block in 0..walk.builder.ssa.blocks.len() {
            walk.block(block);
        }
        self.add_parameters(arity, values, count);
        Some(caller)
    }

    /// The type of a value, which the checker can still have to decide.
    pub(super) fn ty(&self, v: Val) -> Ty {
        let repr = self.ssa.repr[v.index()];
        let open = self.open.iter().rev().find(|o| o.0 == v);
        open.filter(|_| repr == Repr::PENDING || numerals(repr.ty()))
            .map_or_else(|| repr.ty(), |o| o.1)
    }

    /// A function that calls `walker` with its parameters, `count` zeros and maybe
    /// an empty list.
    pub(super) fn caller(&self, walker: FunId, count: usize, list: Option<Ty>) -> Self {
        let mut caller = Self::default();
        caller.begin(false);
        let mut args: Vec<_> = self.ssa.blocks[0]
            .params()
            .map(|p| caller.value(self.ty(p)))
            .collect();
        caller.entry();
        if count != 0 {
            args.resize(args.len() + count, caller.int(0));
        }
        args.extend(list.map(|t| caller.literal([], t)));
        let last = self.ssa.blocks.last().map(|b| b.end);
        let Some(End::Return(results)) = last else {
            unreachable!("a function returns from its last block")
        };
        let results = self.ssa.args(results).iter().map(|&v| self.ty(v));
        let args = caller.arguments(args);
        let reads = [Inst::Call(walker, args), Inst::Result(1), Inst::Result(2)];
        let results: Vec<_> = reads
            .into_iter()
            .zip(results)
            .map(|(read, ty)| caller.bind(read, ty))
            .collect();
        caller.finish(results);
        caller
    }

    /// Number the `count` values from `first` as parameters after `arity`, and
    /// the other values in the order of the code. The rest of the compiler can
    /// then tell from its number whether a value is from before a loop.
    pub(super) fn add_parameters(&mut self, arity: usize, first: usize, count: usize) {
        let ssa = &mut self.ssa;
        let mut order: Vec<usize> = (0..arity).chain(first..first + count).collect();
        ssa.blocks[0].params = 0..narrow(order.len());
        for (i, block) in ssa.blocks.iter_mut().enumerate() {
            if i != 0 {
                let params = block.params.clone().map(wide);
                block.params.start = narrow(order.len());
                order.extend(params);
                block.params.end = narrow(order.len());
            }
            let values = ssa.code[block.range()].iter().map(|c| c.0);
            order.extend(values.filter(|&v| v != Val::NONE).map(Val::index));
        }
        // The values that nothing computes now go last.
        let mut to = vec![Val::NONE; ssa.repr.len()];
        for (new, &old) in order.iter().enumerate() {
            to[old] = Val::new(new);
        }
        for (old, new) in to.iter_mut().enumerate() {
            if *new == Val::NONE {
                *new = Val::new(order.len());
                order.push(old);
            }
        }
        self.renumber(&order, &to);
    }

    /// Give each value its number in `to`. `order` has the old numbers.
    fn renumber(&mut self, order: &[usize], to: &[Val]) {
        let ssa = &mut self.ssa;
        let to = |v: Val| to.get(v.index()).copied().unwrap_or(v);
        ssa.repr = order.iter().map(|&old| ssa.repr[old]).collect();
        for (v, inst) in &mut ssa.code {
            *v = to(*v);
            inst.rename(to);
        }
        for v in &mut ssa.operands {
            *v = to(*v);
        }
        for block in &mut ssa.blocks {
            if let End::Branch(test, ..) = &mut block.end {
                *test = to(*test);
            }
        }
        for (v, _) in &mut self.open {
            *v = to(*v);
        }
        let arithmetic = std::mem::take(&mut self.arithmetic);
        for v in (0..order.len()).map(Val::new) {
            if arithmetic & v.bit() != 0 {
                self.arithmetic |= to(v).bit();
            }
        }
    }
}

impl Walk<'_> {
    fn block(&mut self, i: usize) {
        self.copies.clear();
        self.words = None;
        let first = self.builder.ssa.code.len();
        for j in self.builder.ssa.blocks[i].range() {
            let (v, inst) = self.builder.ssa.code[j];
            if let Some(inst) = self.instruction(v, inst) {
                self.builder.emit(v, inst);
            }
        }
        let end = match self.builder.ssa.blocks[i].end {
            End::Jump(to, args) => End::Jump(to, self.arguments(args)),
            End::Return(args) => End::Return(self.arguments(args)),
            end @ End::Branch(..) => end,
        };
        let block = &mut self.builder.ssa.blocks[i];
        block.end = end;
        block.code = narrow(first)..narrow(self.builder.ssa.code.len());
    }

    /// What computes a value now, unless nothing needs it.
    fn instruction(&mut self, v: Val, mut inst: Inst) -> Option<Inst> {
        match inst {
            Inst::Length(x) if let Some((list, start)) = self.view(x) => {
                let size = self.builder.bind(Inst::Length(list), U64);
                return Some(Inst::Binary(Bin::Sub, size, start));
            }
            Inst::Read(x, at, i) if let Some((list, start)) = self.view(x) => {
                return Some(Inst::Read(list, self.word(list, start, at), i));
            }
            Inst::Host(op @ (Host::Prefix | Host::Suffix | Host::Sublist), args)
                if let args = args.range()
                    && let Some((list, start)) =
                        self.view(self.builder.ssa.operands[args.start]) =>
            {
                let offset = self.builder.ssa.operands[args.start + 1];
                if op == Host::Prefix {
                    let args = self.builder.arguments([list, start, offset]);
                    return Some(Inst::Host(Host::Sublist, args));
                }
                let start = self.after(start, offset);
                if op == Host::Sublist {
                    let size = self.builder.ssa.operands[args.start + 2];
                    let args = self.builder.arguments([list, start, size]);
                    return Some(Inst::Host(op, args));
                }
                self.views[v.index()] = Some((list, start));
                return self.early[v.index()].then(|| self.rest(list, start));
            }
            Inst::Call(f, args) if f == self.this => return Some(self.recur(args)),
            _ => {}
        }
        if let Some(args) = inst.args() {
            *args = self.arguments(*args);
        } else {
            inst.rename(|x| self.list(x));
        }
        Some(inst)
    }

    fn view(&self, v: Val) -> Option<(Val, Val)> {
        self.views[v.index()]
    }

    /// The position `n` items after `start`.
    fn after(&mut self, start: Val, n: Val) -> Val {
        match self.builder.ssa.code.last() {
            Some(&(v, Inst::Num(0))) if v == n => start,
            _ => self.builder.bind(Inst::Binary(Bin::Add, start, n), U64),
        }
    }

    /// The index in a list for `at` in the items after `start`.
    fn word(&mut self, list: Val, start: Val, at: Val) -> Val {
        let list = self.types.layout(self.builder.ty(list));
        let item = item(list).and_then(|t| self.types.width(t));
        let Some(words) = item else {
            return self.after(start, at);
        };
        if let Some((s, a, word)) = self.words
            && (s, a) == (start, at)
        {
            return word;
        }
        let words = self.builder.int(words.into());
        let first = Inst::Binary(Bin::Mul, start, words);
        let first = self.builder.bind(first, U64);
        let word = self.builder.bind(Inst::Binary(Bin::Add, first, at), U64);
        self.words = Some((start, at, word));
        word
    }

    /// The items of a list from `start`.
    fn rest(&mut self, list: Val, start: Val) -> Inst {
        Inst::Host(Host::Suffix, self.builder.arguments([list, start]))
    }

    /// Whether a value needs a copy where it escapes.
    fn copied(&self, v: Val) -> bool {
        self.lists.contains(&v) || self.view(v).is_some() && !self.early[v.index()]
    }

    /// A value to use as a list of its own.
    fn list(&mut self, v: Val) -> Val {
        if !self.copied(v) {
            return v;
        }
        if let Some(copy) = self.copies.iter().find(|c| c.0 == v) {
            return copy.1;
        }
        let Some((list, start)) = self.view(v) else {
            unreachable!("a view has a start")
        };
        let inst = self.rest(list, start);
        let copy = self.builder.bind(inst, self.builder.ty(v));
        self.copies.push((v, copy));
        copy
    }

    fn arguments(&mut self, args: Args) -> Args {
        let values = self.builder.ssa.args(args);
        if !values.iter().any(|&v| self.copied(v)) {
            return args;
        }
        let values: Vec<_> = args
            .range()
            .map(|i| self.list(self.builder.ssa.operands[i]))
            .collect();
        self.builder.arguments(values)
    }

    /// A call to the function itself, with the start of each list it walks.
    fn recur(&mut self, args: Args) -> Inst {
        let mut values = self.builder.ssa.args(args).to_vec();
        let mut starts = vec![];
        for (i, v) in values.iter_mut().enumerate() {
            let param = Val::new(i);
            match self.view(*v) {
                Some((list, start)) if list == param => {
                    *v = list;
                    starts.push(start);
                }
                _ => {
                    *v = self.list(*v);
                    if self.lists.contains(&param) {
                        starts.push(self.builder.int(0));
                    }
                }
            }
        }
        values.extend(starts);
        Inst::Call(self.walker, self.builder.arguments(values))
    }
}

#[test]
fn copy_only_what_escapes() {
    let copies = |functions: &str| {
        let text = format!(
            "{functions}\nmain!(h) -> h.exit!(U8.wrap(f(List.range(3).map(|i| i * 2), 4)))"
        );
        let program = crate::verify::build("main.fn", &text).unwrap();
        let blocks = program.functions.values();
        let blocks = blocks.flat_map(|f| f.blocks.iter().map(|b| &f.code[b.range()]));
        let copy = |c: &&_| {
            matches!(
                c,
                (
                    _,
                    Inst::Host(Host::Prefix | Host::Suffix | Host::Sublist, _)
                )
            )
        };
        blocks.flatten().filter(copy).count()
    };
    for walks in [
        "f([], n) -> n\nf([x, *rest], n) -> f(rest, n + x)",
        "f(xs, n) -> g(n, xs)\ng(n, xs) -> xs is ([] then n [x, *ys] then x + g(n, ys))",
        "f([a, b, *rest], n) -> f(rest, n + a * b)\nf([a], n) -> n + a\nf([], n) -> n",
        "f([x, *rest], n) -> if x > 2 then rest.size() + n else f(rest, n + 1)\nf([], n) -> n",
        "f([x, *rest], n) -> rest is ([y, *more] then f(more, n + x * y) _ then n)\nf([], n) -> n",
        "f(xs, n) -> if xs.is_empty() then n else f(xs.drop(n), n + xs.size())",
        "f(xs, n) -> g(xs, xs, n)\ng([x, *xs], [y, *ys], n) -> g(xs, ys, n + x * y)\ng(_, _, n) -> n",
    ] {
        assert_eq!(copies(walks), 0, "{walks}");
    }
    for keeps in [
        "f([], n) -> n\nf([x, *rest], n) -> g(rest, n + x)\ng(xs, n) -> f(xs, n)",
        "f([x, *rest], n) -> f(rest, n + x) + rest.append(n).size()\nf([], n) -> n",
    ] {
        assert_ne!(copies(keeps), 0, "{keeps}");
    }
}
