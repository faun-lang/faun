//! A walk from `i` to `end` may read both `xs[i]` and `xs[i + gap]`. If
//! `end + gap <= xs.size()`, turn that path into one counted loop.
//! Other calls follow the original body, including its fallback values.
use super::{Body, Writer};
use crate::ssa::{Args, Bin, BlockId, End, FunId, Host, Inst, Repr, Ssa, Val};

struct Window {
    index: Val,
    end: Val,
    offsets: Vec<Val>,
    limit: Inst,
    result: Val,
    next: Args,
    path: Vec<usize>,
}

fn definition(f: &Ssa, v: Val) -> Option<Inst> {
    let i = f.code.binary_search_by_key(&v, |c| c.0).ok()?;
    Some(f.code[i].1)
}

/// Several exits can share the jump that passes a parameter to the return.
fn exit(f: &Ssa, mut i: usize) -> Option<Val> {
    loop {
        let b = &f.blocks[i];
        let End::Jump(to, args) = b.end else {
            return None;
        };
        if to.index() <= i
            || !f.code[b.range()]
                .iter()
                .all(|c| matches!(c.1, Inst::Num(_)))
        {
            return None;
        }
        if to.index() + 1 == f.blocks.len() && f.forwards(&f.blocks[to.index()]) {
            let &[v] = f.args(args) else { return None };
            return (v.index() < f.arity()).then_some(v);
        }
        if !args.is_empty() {
            return None;
        }
        i = to.index();
    }
}

/// The exit must return one parameter unchanged. Its test must be
/// the only work before the first step.
fn entry(f: &Ssa) -> Option<(Val, Val, usize, Val)> {
    let (op, index, end, yes, no) = f.blocks[0].test(&f.code)?;
    let (done, step) = match op {
        Bin::Ge | Bin::Eq => (yes.index(), no.index()),
        Bin::Lt | Bin::Ne => (no.index(), yes.index()),
        _ => return None,
    };
    let param = |x: Val| x.index() < f.arity() && f.repr[x.index()] == Repr::NAT;
    let plain = |code: &[(Val, Inst)]| code.iter().all(|c| matches!(c.1, Inst::Num(_)));
    let result = exit(f, done)?;
    let (_, setup) = f.code[f.blocks[0].range()].split_last()?;
    let constant = matches!(f.repr[end.index()], Repr::NAT | Repr::NUMERAL)
        && matches!(definition(f, end), Some(Inst::Num(n)) if (0..1 << 48).contains(&n));
    (param(index) && plain(setup) && (param(end) || constant)).then_some((index, end, step, result))
}

/// Follow the in-bounds arm of each check until the recursive call.
fn trace(f: &Ssa, id: usize, mut i: usize, result: Val) -> Option<(Vec<usize>, Args)> {
    let mut path = vec![0];
    // One equality can stop the walk early and return the same accumulator.
    let mut tested = false;
    loop {
        path.push(i);
        let block = &f.blocks[i];
        let target = match block.end {
            End::Jump(to, args) if to.index() + 1 == f.blocks.len() => {
                let &(v, Inst::Call(callee, next)) = f.code[block.range()].last()? else {
                    return None;
                };
                return (id == callee.index() && f.args(args) == [v] && next.len() == f.arity())
                    .then_some((path, next));
            }
            End::Jump(to, args) => {
                for (param, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                    if !super::replaces(f.repr[x.index()], f.repr[param.index()]) {
                        return None;
                    }
                }
                to.index()
            }
            End::Branch(..) => match block.test(&f.code)? {
                (Bin::Eq, _, _, yes, no) if !tested && exit(f, no.index()) == Some(result) => {
                    tested = true;
                    yes.index()
                }
                (Bin::Lt, _, _, yes, _) => yes.index(),
                (Bin::Ge, _, _, _, no) => no.index(),
                _ => return None,
            },
            End::Return(_) => return None,
        };
        if target <= i {
            return None;
        }
        i = target;
    }
}

impl Window {
    fn find(f: &Ssa, id: usize) -> Option<Self> {
        if f.code.len() > super::LARGE || !f.literals.is_empty() {
            return None;
        }
        let (index, end, step, result) = entry(f)?;
        let (path, next) = trace(f, id, step, result)?;
        let fixed = |v: Val| v.index() < f.arity() && f.args(next)[v.index()] == v;
        let increment = f.args(next)[index.index()];
        let Inst::Binary(Bin::Add, a, b) = definition(f, increment)? else {
            return None;
        };
        if (end.index() < f.arity() && !fixed(end))
            || a != index
            || !matches!(definition(f, b), Some(Inst::Num(1)))
            || f.repr[increment.index()] != Repr::NAT
        {
            return None;
        }
        let (limit, offsets) = bounds(f, &path, index, fixed)?;
        Some(Self {
            index,
            end,
            offsets,
            limit,
            result,
            next,
            path,
        })
    }

    fn updates_result(&self, f: Body<'_>) -> bool {
        for &i in &self.path {
            for &(_, op) in &f.code[f.blocks[i].range()] {
                match op {
                    Inst::Num(_)
                    | Inst::Read(..)
                    | Inst::Length(_)
                    | Inst::Global(_)
                    | Inst::Binary(..) => {}
                    Inst::Host(Host::Private, args) => {
                        return f.args(args) == [self.result]
                            && self.varying(f).any(|p| p == self.result);
                    }
                    _ => return false,
                }
            }
        }
        false
    }

    fn varying(&self, f: Body<'_>) -> impl Iterator<Item = Val> {
        f.blocks[0]
            .params()
            .filter(move |&p| f.args(self.next)[p.index()] != p)
    }
}

/// The distance from the loop index to a checked position.
fn offset(f: &Ssa, x: Val, index: Val) -> Option<Val> {
    let Inst::Binary(Bin::Add, a, b) = definition(f, x)? else {
        return None;
    };
    let (i, gap) = if b == index { (b, a) } else { (a, b) };
    (i == index
        && f.repr[gap.index()] == Repr::NAT
        && matches!(f.repr[x.index()], Repr::NAT | Repr::WORD))
    .then_some(gap)
}

fn bounds(
    f: &Ssa,
    path: &[usize],
    index: Val,
    fixed: impl Fn(Val) -> bool,
) -> Option<(Inst, Vec<Val>)> {
    let mut limit = None;
    let mut offsets = Vec::new();
    for &i in &path[1..] {
        let Some((Bin::Lt | Bin::Ge, x, size, ..)) = f.blocks[i].test(&f.code) else {
            continue;
        };
        if f.repr[size.index()] != Repr::WORD {
            return None;
        }
        limit = Some(match (limit, definition(f, size)?) {
            (None, Inst::Num(n)) if (0..1 << 48).contains(&n) => Inst::Num(n),
            (Some(Inst::Num(m)), Inst::Num(n)) if n >= 0 => Inst::Num(m.min(n)),
            (None, Inst::Length(v)) if fixed(v) && !f.repr[v.index()].can_fail() => Inst::Length(v),
            (Some(Inst::Length(v)), Inst::Length(w)) if v == w => Inst::Length(v),
            _ => return None,
        });
        if x != index {
            let y = offset(f, x, index)?;
            if !fixed(y) {
                return None;
            }
            if !offsets.contains(&y) {
                offsets.push(y);
            }
        }
    }
    let limit = limit?;
    if let Inst::Length(xs) = limit
        && f.code
            .iter()
            .any(|c| matches!(c.1, Inst::Store(x, ..) if x == xs))
    {
        return None;
    }
    Some((limit, offsets))
}

impl Writer {
    pub(super) fn windows(&mut self, id: usize, spare: &mut Ssa, inline: bool) -> bool {
        let Some(mut run) = Window::find(&self.ssa, id) else {
            return false;
        };
        std::mem::swap(&mut self.ssa, spare);
        self.clear();
        let f = Body::of(spare);
        self.names.clear();
        self.names.extend((0..f.repr.len()).map(Val::new));
        self.start(f.repr[..f.arity()].iter().copied());
        if run.end.index() >= f.arity() {
            run.end = self.push(definition(spare, run.end).unwrap(), f.repr[run.end.index()]);
        }
        let order = self.push(Inst::Binary(Bin::Lt, run.index, run.end), Repr::BOOL);
        let order_block = self.block();
        self.start(std::iter::empty());
        let fits = self.fits_window(&run);
        let guard = self.block();

        let start = self.window(f, &run);
        let done = self.block();
        let fast = self.ssa.arguments([self.names[run.result.index()]]);
        // Each branch arm has one predecessor. Join the misses before the fallback.
        let fallback = BlockId::new(self.ssa.blocks.len() + 2);
        for (from, test, yes) in [(order_block, order, guard), (guard, fits, start)] {
            self.start(std::iter::empty());
            self.ssa.blocks[from.index()].end = End::Branch(test, yes, self.block());
            self.end(End::Jump(fallback, Args::default()), false);
        }
        self.start(std::iter::empty());
        let slow = if inline {
            self.fallback(f, id, f.repr[run.result.index()])
        } else {
            for p in f.blocks[0].params() {
                self.names[p.index()] = p;
            }
            self.copy(f, 0, None, None)
        };
        self.ssa.blocks[done.index()].end = End::Jump(self.block(), fast);
        self.finish(slow);
        true
    }

    /// The largest offset covers every read up to the end.
    fn fits_window(&mut self, run: &Window) -> Val {
        let offset = run
            .offsets
            .iter()
            .copied()
            .reduce(|a, b| self.push(Inst::Binary(Bin::Max, a, b), Repr::NAT));
        let high = offset.map_or(run.end, |v| {
            self.push(Inst::Binary(Bin::Add, run.end, v), Repr::NAT)
        });
        let limit = self.push(run.limit, Repr::WORD);
        self.push(Inst::Binary(Bin::Le, high, limit), Repr::BOOL)
    }

    fn fallback(&mut self, f: Body<'_>, id: usize, ty: Repr) -> Args {
        let args = self.ssa.arguments(f.blocks[0].params());
        let value = self.push(Inst::Call(FunId::new(id), args), ty);
        let out = self.ssa.arguments([value]);
        self.end(End::Jump(BlockId::new(self.ssa.blocks.len()), out), false);
        let join = self.start(std::iter::once(ty));
        self.ssa.arguments([join])
    }

    /// The loop will run at least once. If its first update takes the
    /// result list, start with a private copy. The check inside the loop
    /// stays until ownership proves that later steps keep the list private.
    fn window(&mut self, f: Body<'_>, run: &Window) -> BlockId {
        self.start(std::iter::empty());
        let start = self.block();
        if run.updates_result(f) {
            let arg = self.ssa.arguments([run.result]);
            self.names[run.result.index()] =
                self.push(Inst::Host(Host::Private, arg), f.repr[run.result.index()]);
        }
        let initial = self
            .ssa
            .arguments(run.varying(f).map(|p| self.names[p.index()]));
        let first = self.start(run.varying(f).map(|p| {
            if p == run.index {
                Repr::NUMERAL
            } else {
                f.repr[p.index()]
            }
        }));
        let header = self.block();
        self.ssa.blocks[start.index()].end = End::Jump(header, initial);
        for (i, p) in run.varying(f).enumerate() {
            self.names[p.index()] = first + i;
        }
        let test = self.push(
            Inst::Binary(Bin::Lt, self.names[run.index.index()], run.end),
            Repr::BOOL,
        );

        self.start(std::iter::empty());
        let step = self.block();
        let miss = self.step(f, run);
        let back = self.ssa.arguments(
            run.varying(f)
                .map(|p| self.names[f.args(run.next)[p.index()].index()]),
        );
        self.end(End::Jump(header, back), false);
        self.start(std::iter::empty());
        let done = self.block();
        self.ssa.blocks[header.index()].end = End::Branch(test, step, done);
        if let Some((from, cond, yes)) = miss {
            self.stop_early(from, cond, yes);
        }
        start
    }

    /// The unequal pair and the end of the interval return the same value.
    fn stop_early(&mut self, from: BlockId, cond: Val, yes: BlockId) {
        let done = self.block();
        self.start(std::iter::empty());
        let no = self.block();
        self.ssa.blocks[from.index()].end = End::Branch(cond, yes, no);
        self.start(std::iter::empty());
        let join = End::Jump(self.block(), Args::default());
        self.ssa.blocks[done.index()].end = join;
        self.ssa.blocks[no.index()].end = join;
    }

    fn step(&mut self, f: Body<'_>, run: &Window) -> Option<(BlockId, Val, BlockId)> {
        let mut miss = None;
        for (at, &i) in run.path.iter().enumerate() {
            let block = &f.blocks[i];
            let mut code = block.range();
            if Some(&i) == run.path.last() {
                code.next_back();
            }
            if let End::Branch(cond, yes, _) = block.end {
                code.next_back();
                if i != 0 && matches!(block.test(f.code), Some((Bin::Eq, ..))) {
                    self.code(f, 0, 0, &f.code[block.range()], None);
                    let from = self.block();
                    self.start(std::iter::empty());
                    miss = Some((from, self.names[cond.index()], self.block()));
                    continue;
                }
                let taken = run.path[at + 1] == yes.index();
                self.names[cond.index()] = self.push(Inst::Num(i64::from(taken)), Repr::BOOL);
            }
            self.code(f, 0, 0, &f.code[code], None);
            // The guard proves the sum of the index and each offset fits.
            if i != 0
                && let Some((_, x, ..)) = block.test(f.code)
                && x != run.index
                && f.repr[x.index()] == Repr::NAT
            {
                self.ssa.repr[self.names[x.index()].index()] = Repr::NUMERAL;
            }

            if let End::Jump(to, args) = block.end {
                for (p, x) in f.blocks[to.index()].params().zip(f.args(args)) {
                    self.names[p.index()] = self.names[x.index()];
                }
            }
        }
        // The final increment gives end, which fits in a list index.
        let next = self.names[f.args(run.next)[run.index.index()].index()];
        self.ssa.repr[next.index()] = Repr::WORD;
        miss
    }
}

#[test]
fn only_stable_offsets_allow_a_single_check() {
    let source = "read : (List(U32), Nat, Nat, Nat, U32) -> U32
read(_, i, end, _, total) if i == end then total
read(xs, i, end, gap, total) -> (
  x = xs.get(i).ok_or(3)
  y = xs.get(i + gap).ok_or(5)
  read(xs, i + 1, end, gap, total + x + y)
)
main!(h) -> (
  n = h.args!().size()
  h.exit!(U8.wrap(read(List.repeat(U32.wrap(1), n), 0, n, 1, 0)))
)";
    for (gap, loops) in [("gap", 1), ("gap + 1", 0)] {
        let text = source.replace("end, gap, total +", &format!("end, {gap}, total +"));
        let program = crate::verify::build("main.fn", &text).unwrap();
        let reader = &program.functions[&1];
        let steps = reader
            .blocks
            .iter()
            .enumerate()
            .filter(|(i, b)| matches!(b.end, End::Jump(to, _) if to.index() < *i));
        assert_eq!(steps.count(), loops);
    }
}
