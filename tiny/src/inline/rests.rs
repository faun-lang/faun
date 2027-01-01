//! Keep the rest of a list as a place in the list, while the code only looks at it.
//!
//! A parser often skips spaces, tests the next bytes, and then drops those too. Each
//! step would make a list, or copy one that something else still needs. Instead, a
//! function that returns the rest of its first argument returns how many items to
//! drop, as `drop_while` does. Later reads and drops then add to that number. So do
//! calls to a function that walks a list from a place that it's given.
use super::{Body, Functions, Gives, Writer, wide};
use crate::ssa::{Args, Bin, End, FunId, Host, Inst, Repr, Ssa, Val};

/// The list and the number of items before its rest, for each value that has no list.
#[derive(Default)]
pub(super) struct Rests {
    /// Which values of the function being copied have no list of their own.
    lazy: Vec<bool>,
    places: Vec<Option<(Val, Val)>>,
    /// The calls that can start at a place in a list. Each has the positions of the
    /// list and of the place in its arguments.
    walks: Vec<(Val, [u8; 2])>,
}

impl Body<'_> {
    /// Whether it ends with a call that may return the rest of its first argument.
    pub(super) fn passes_first(self) -> bool {
        self.code.last().is_some_and(|&(v, inst)| {
            matches!(inst, Inst::Call(_, args) if self.args(args).first() == Some(&Val::new(0)))
                && self.repr[v.index()].owned() == self.repr[0].owned()
        })
    }

    /// The instructions and block parameters that are the result of the function, if
    /// each is the rest of its first argument. `rests` has the functions that return one.
    fn rest_results(self, id: usize, rests: &[usize]) -> Option<Vec<Val>> {
        let End::Return(args) = self.blocks.last()?.end else {
            return None;
        };
        let &[result] = self.args(args) else {
            return None;
        };
        let mut results = vec![result];
        let mut next = 0;
        while let Some(&v) = results.get(next) {
            next += 1;
            let Ok(at) = self.code.binary_search_by_key(&v, |c| c.0) else {
                self.arguments(v, &mut results)?;
                continue;
            };
            let args = match self.code[at].1 {
                Inst::Host(Host::Suffix, args) => args,
                Inst::Call(to, args) if rests.contains(&to.index()) => args,
                _ => return None,
            };
            (self.args(args).first() == Some(&Val::new(0))).then_some(())?;
        }
        self.only_returns(id, &results).then_some(results)
    }

    /// Add what each jump passes for the block parameter `v`.
    fn arguments(self, v: Val, values: &mut Vec<Val>) -> Option<()> {
        let mut blocks = self.blocks.iter().map(|b| b.params().position(|p| p == v));
        let (i, place) = (0..).zip(&mut blocks).find_map(|(i, p)| Some((i, p?)))?;
        (i != 0).then_some(())?;
        for b in self.blocks {
            if let End::Jump(to, args) = b.end
                && to.index() == i
            {
                let x = self.args(args)[place];
                if !values.contains(&x) {
                    values.push(x);
                }
            }
        }
        Some(())
    }

    /// The list that a function walks and the parameter that says where it starts. It
    /// can only compare places with each other and with the end, so a call for the rest
    /// of a list can pass the list and a later place. `known` has those of others.
    fn walk(self, id: usize, known: impl Walks) -> Option<[u8; 2]> {
        let params = || self.blocks[0].params().take(usize::from(u8::MAX));
        let mut starts = params().filter(|&p| self.repr[p.index()] == Repr::WORD);
        let list = params().find(|&p| self.repr[p.index()].pointer())?;
        let start = starts.find(|&start| self.walks(id, [list, start], &known))?;
        Some([list, start].map(|v| v.index().to_le_bytes()[0]))
    }

    fn walks(self, id: usize, [list, start]: [Val; 2], known: &impl Walks) -> bool {
        let mut walk = Walk {
            list,
            places: vec![start],
            sizes: vec![],
        };
        let mut code = self.blocks.iter().flat_map(|b| &self.code[b.range()]);
        code.all(|&(v, inst)| {
            if let Inst::Call(to, args) = inst {
                let itself = [list, start].map(Val::index);
                let others = || known(to).map(|walk| walk.map(usize::from));
                let to = (to.index() == id).then_some(itself).or_else(others);
                walk.passes(self.args(args), to)
            } else {
                walk.allows(self, v, inst)
            }
        }) && self.blocks.iter().all(|b| {
            let (End::Jump(_, args) | End::Return(args)) = b.end else {
                return true;
            };
            walk.passes(self.args(args), None)
        })
    }

    /// Whether nothing but the return uses `results`, which have each call to itself.
    fn only_returns(self, id: usize, results: &[Val]) -> bool {
        let code = self.code.iter().all(|&(v, inst)| {
            let mut read = false;
            inst.inputs(self.operands, |x| read |= results.contains(&x));
            let itself = matches!(inst, Inst::Call(to, _) if to.index() == id);
            !read && (!itself || results.contains(&v))
        });
        code && self.blocks.iter().all(|b| {
            let End::Jump(to, args) = b.end else {
                return true;
            };
            let params = self.blocks[to.index()].params();
            let mut pairs = self.args(args).iter().zip(params);
            pairs.all(|(x, p)| !results.contains(x) || results.contains(&p))
        })
    }
}

impl Functions {
    /// Remember a function that may return the rest of its first argument, before it's
    /// added. `suffix` says whether it makes the rest of a list.
    pub(super) fn note_rest(&mut self, id: usize, f: &Ssa, suffix: bool) {
        self.parts |= suffix;
        let plain = f.arity() != 0 && !f.constant && !f.framed;
        if plain && (suffix || Body::of(f).passes_first()) {
            self.rests.push(id);
        }
    }

    /// Let functions that return the rest of a list return where it starts instead.
    pub(super) fn return_places(&mut self) {
        let mut rests = std::mem::take(&mut self.rests);
        let mut count = usize::MAX;
        while rests.len() < count {
            count = rests.len();
            let known = rests.clone();
            rests.retain(|&id| {
                let f = self.all.get(wide(self.table[id].body));
                f.rest_results(id, &known).is_some()
            });
        }
        for &id in &rests {
            let body = wide(self.table[id].body);
            let results = self.all.get(body).rest_results(id, &rests).unwrap();
            self.table[id].gives = Gives::Place;
            let [values, _, code, operands, ..] = self.all.start(body);
            let end = self.all.ends[body];
            let all = &mut self.all.all;
            for v in results {
                all.repr[values + v.index()] = Repr::WORD;
                let Ok(at) = all.code[code..end[2]].binary_search_by_key(&v, |c| c.0) else {
                    continue;
                };
                let (_, inst) = &mut all.code[code + at];
                if let Inst::Host(_, args) = *inst {
                    // The jump still passes this value, which now is the place.
                    let place = all.operands[operands + args.range().start + 1];
                    *inst = Inst::Binary(Bin::Or, place, place);
                }
            }
        }
    }
}

/// The result of `Body::walk` for other functions.
trait Walks: Fn(FunId) -> Option<[u8; 2]> {}
impl<T: Fn(FunId) -> Option<[u8; 2]>> Walks for T {}

/// The values of a function that depend on where the list starts.
struct Walk {
    list: Val,
    places: Vec<Val>,
    /// Each is the size of the list.
    sizes: Vec<Val>,
}

impl Walk {
    /// Whether an instruction gives the same for the rest of the list, or another place.
    fn allows(&mut self, f: Body<'_>, v: Val, inst: Inst) -> bool {
        let place = |x: Val| self.places.contains(&x);
        let size = |x: Val| self.sizes.contains(&x);
        match inst {
            Inst::Length(x) if x == self.list => self.sizes.push(v),
            Inst::Read(x, at, _) if x == self.list => return place(at),
            Inst::Binary(Bin::Add, a, b) if place(a) && !place(b) && !size(b) => {
                self.places.push(v);
            }
            Inst::Binary(Bin::Sub | Bin::Lt | Bin::Ge | Bin::Eq | Bin::Ne, a, b)
                if (size(a) || place(a)) && place(b) || place(a) && size(b) => {}
            _ => {
                let mut other = true;
                inst.inputs(f.operands, |x| other &= self.other(x));
                return other;
            }
        }
        true
    }

    fn other(&self, x: Val) -> bool {
        x != self.list && !self.places.contains(&x) && !self.sizes.contains(&x)
    }

    /// Whether these arguments have the list and a place only where the function that
    /// takes them walks a list, and then both.
    fn passes(&self, args: &[Val], to: Option<[usize; 2]>) -> bool {
        let Some([list, start]) = to else {
            return args.iter().all(|&x| self.other(x));
        };
        let place = self.places.contains(&args[start]);
        let mut others = (0..).zip(args).filter(|&(i, _)| i != list && i != start);
        others.all(|(_, &x)| self.other(x))
            && (args[list] == self.list) == place
            && (place || self.other(args[list]) && self.other(args[start]))
    }
}

/// How an instruction uses the list `v`.
#[derive(PartialEq, Eq)]
enum Use {
    Look,
    /// It makes another part of the list.
    Part,
    /// It needs the list itself.
    List,
}

fn usage(ssa: &Ssa, inst: Inst, v: Val) -> Use {
    match inst {
        Inst::Length(_) => Use::Look,
        Inst::Read(_, at, _) if at != v => Use::Look,
        Inst::Host(op, args) if ssa.args(args).iter().filter(|&&x| x == v).count() == 1 => {
            let first = ssa.args(args)[0] == v;
            match op {
                Host::Prefix | Host::Suffix | Host::Sublist | Host::EqualPart if first => Use::Part,
                _ => Use::List,
            }
        }
        _ => Use::List,
    }
}

/// Where `x` is in `args`, if it's there once.
fn only(args: &[Val], x: Val) -> Option<usize> {
    let mut places = (0..).zip(args).filter(|a| *a.1 == x).map(|a| a.0);
    places.next().filter(|_| places.next().is_none())
}

/// What the code does with the rest of a list.
struct Rest {
    v: Val,
    /// The block that makes it.
    home: usize,
    /// Whether something takes a part of it. Otherwise a loop that reads every item
    /// would add the place each time.
    part: bool,
    /// The blocks that use it, and whether each needs the list itself.
    users: Vec<(usize, bool)>,
    /// Whether a block needs the list and then uses it again.
    again: bool,
}

impl Rest {
    fn read(&mut self, block: usize, usage: &Use) {
        self.part |= *usage == Use::Part;
        let list = *usage == Use::List;
        match self.users.last_mut() {
            Some((b, before)) if *b == block => {
                self.again |= *before;
                *before = list;
            }
            _ => self.users.push((block, list)),
        }
    }

    /// Whether it can stay a place in the list. No path may need the rest itself and
    /// then use it again.
    fn lazy(&self, ssa: &Ssa) -> bool {
        let mut lists = self.users.iter().filter(|u| u.1);
        !self.again && self.part && lists.all(|&(b, _)| !used_after(ssa, &self.users, b, self.home))
    }
}

impl Rests {
    /// Find the lists that the code doesn't need. Return whether there are any.
    fn find(&mut self, ssa: &Ssa, known: impl Walks) -> bool {
        self.lazy.clear();
        self.walks.clear();
        let suffix = |c: &(Val, Inst)| matches!(c.1, Inst::Host(Host::Suffix, _));
        let Some(first) = ssa.code.iter().position(suffix) else {
            return false;
        };
        let mut rests = self.all(ssa, first, known);
        rests.retain(|rest| rest.lazy(ssa));
        if rests.is_empty() {
            return false;
        }
        self.lazy.resize(ssa.repr.len(), false);
        for rest in &rests {
            self.lazy[rest.v.index()] = true;
        }
        true
    }

    /// Every rest of a list, and how the code uses it. The first is at `first`.
    fn all(&mut self, ssa: &Ssa, first: usize, known: impl Walks) -> Vec<Rest> {
        let mut rests: Vec<Rest> = vec![];
        for (b, block) in ssa.blocks.iter().enumerate() {
            let code = block.range();
            if code.end <= first {
                continue;
            }
            for &(v, inst) in &ssa.code[code] {
                inst.inputs(&ssa.operands, |x| {
                    if let Some(rest) = rests.iter_mut().find(|r| r.v == x) {
                        let walk = match inst {
                            Inst::Call(to, args) => known(to)
                                .filter(|walk| only(ssa.args(args), x) == Some(walk[0].into())),
                            _ => None,
                        };
                        self.walks.extend(walk.map(|walk| (v, walk)));
                        let usage = walk.map_or_else(|| usage(ssa, inst, x), |_| Use::Part);
                        rest.read(b, &usage);
                    }
                });
                if matches!(inst, Inst::Host(Host::Suffix, _)) && !ssa.repr[v.index()].packed() {
                    rests.push(Rest {
                        v,
                        home: b,
                        part: false,
                        users: vec![],
                        again: false,
                    });
                }
            }
            if let End::Jump(_, args) | End::Return(args) = block.end {
                for &x in ssa.args(args) {
                    if let Some(rest) = rests.iter_mut().find(|r| r.v == x) {
                        rest.read(b, &Use::List);
                    }
                }
            }
        }
        rests
    }

    pub(super) const fn any(&self) -> bool {
        !self.lazy.is_empty()
    }

    fn lazy(&self, v: Val) -> bool {
        self.lazy.get(v.index()).is_some_and(|&x| x)
    }
}

/// Whether a path from the end of block `from` gets to one of `users` before `home`.
fn used_after(ssa: &Ssa, users: &[(usize, bool)], from: usize, home: usize) -> bool {
    let mut seen = vec![false; ssa.blocks.len()];
    let mut open = vec![from];
    while let Some(b) = open.pop() {
        let mut used = false;
        ssa.blocks[b].end.clone().each_target(|t| {
            let t = t.index();
            if t != home && !std::mem::replace(&mut seen[t], true) {
                used |= users.iter().any(|u| u.0 == t);
                open.push(t);
            }
        });
        if used {
            return true;
        }
    }
    false
}

impl Functions {
    /// Read the rests of lists in place where that saves a list.
    pub(super) fn read_rests(&mut self, id: usize) {
        let known = |to: FunId| self.table[to.index()].walk;
        self.out.read_rests(&mut self.spare, known);
        self.table[id].walk = Body::of(&self.out.ssa).walk(id, known);
    }
}

impl Writer {
    fn read_rests(&mut self, spare: &mut Ssa, known: impl Walks) {
        let mut rests = std::mem::take(&mut self.rests);
        if rests.find(&self.ssa, known) {
            std::mem::swap(&mut self.ssa, spare);
            self.clear();
            rests.places.clear();
            rests.places.resize(spare.repr.len(), None);
            self.rests = rests;
            self.again(spare);
            self.rests.lazy.clear();
        } else {
            self.rests = rests;
        }
    }

    /// The rest of a list that a call returned as a place.
    pub(super) fn rest(&mut self, list: Val, place: Val, repr: Repr) -> Val {
        if self.number(place) == Some(0) {
            return list;
        }
        let args = self.ssa.arguments([list, place]);
        self.push(Inst::Host(Host::Suffix, args), repr)
    }

    /// The place `n` items after another one.
    fn after(&mut self, place: Val, n: Val) -> Val {
        let inst = self.evaluate(Inst::Binary(Bin::Add, place, n), Repr::WORD);
        self.push(inst, Repr::WORD)
    }

    /// Make the lists that the end of a block passes on.
    pub(super) fn pass_rests(&mut self, f: Body<'_>, end: End) {
        if self.rests.lazy.is_empty() {
            return;
        }
        if let End::Jump(_, args) | End::Return(args) = end {
            for &v in f.args(args) {
                self.make_rest(f, v);
            }
        }
    }

    /// Make the list for a value that has only a place.
    fn make_rest(&mut self, f: Body<'_>, v: Val) {
        if self.rests.lazy(v) {
            let (list, place) = self.rests.places[v.index()].unwrap();
            self.names[v.index()] = self.rest(list, place, f.repr[v.index()]);
        }
    }

    /// Change an instruction that reads the rest of a list. Return nothing if it
    /// only makes another one.
    pub(super) fn in_place(&mut self, f: Body<'_>, (v, inst): (Val, Inst)) -> Option<Inst> {
        let name = |v: Val| self.names[v.index()];
        let place = |v: Val| self.rests.places[v.index()].filter(|_| self.rests.lazy(v));
        match inst {
            Inst::Length(x) if let Some((list, start)) = place(x) => {
                let size = self.push(Inst::Length(list), Repr::WORD);
                Some(Inst::Binary(Bin::Sub, size, start))
            }
            Inst::Read(x, at, i) if let Some((list, start)) = place(x) => {
                let at = self.after(start, name(at));
                Some(Inst::Read(list, at, i))
            }
            Inst::Host(
                op @ (Host::Prefix | Host::Suffix | Host::Sublist | Host::EqualPart),
                args,
            ) if let &[x, ..] = f.args(args)
                && (self.rests.lazy(v) || place(x).is_some()) =>
            {
                self.part_of_rest(f, v, op, args)
            }
            _ => Some(self.with_lists(f, v, inst)),
        }
    }

    /// Make the lists that an instruction needs.
    fn with_lists(&mut self, f: Body<'_>, v: Val, mut inst: Inst) -> Inst {
        let mut lists = vec![];
        inst.inputs(f.operands, |x| lists.push(x));
        if let Inst::Call(to, args) = inst
            && let Some(&(_, walk)) = self.rests.walks.iter().find(|w| w.0 == v)
            && let [list, start] = walk.map(usize::from)
            && self.rests.lazy(lists[list])
        {
            return Inst::Call(to, self.walk(f, args, [list, start]));
        }
        for x in lists {
            self.make_rest(f, x);
        }
        if let Some(args) = inst.args() {
            *args = self.renamed(f, 0, *args);
        } else {
            inst.rename(|x| self.names[x.index()]);
        }
        inst
    }

    /// Pass the whole list and a later place to a call.
    fn walk(&mut self, f: Body<'_>, args: Args, [list, start]: [usize; 2]) -> Args {
        for (i, &x) in f.args(args).iter().enumerate() {
            if i != list {
                self.make_rest(f, x);
            }
        }
        let mut names: Vec<_> = f.args(args).iter().map(|x| self.names[x.index()]).collect();
        let (whole, place) = self.rests.places[f.args(args)[list].index()].unwrap();
        names[list] = whole;
        names[start] = self.after(place, names[start]);
        self.ssa.arguments(names)
    }

    /// Take a part of a list that can be the rest of another one.
    fn part_of_rest(&mut self, f: Body<'_>, v: Val, op: Host, args: Args) -> Option<Inst> {
        let (x, at) = (f.args(args)[0], self.names[f.args(args)[1].index()]);
        let (list, start) = match self.rests.places[x.index()] {
            Some((list, start)) if self.rests.lazy(x) => {
                if op == Host::Prefix {
                    let args = self.ssa.arguments([list, start, at]);
                    return Some(Inst::Host(Host::Sublist, args));
                }
                (list, self.after(start, at))
            }
            _ => (self.names[x.index()], at),
        };
        if self.rests.lazy(v) {
            self.rests.places[v.index()] = Some((list, start));
            return None;
        }
        let others = f.args(args)[2..].iter().map(|v| self.names[v.index()]);
        let args = self.ssa.arguments([list, start].into_iter().chain(others));
        Some(Inst::Host(op, args))
    }
}
