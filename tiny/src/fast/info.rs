//! Facts about the whole program that decide what to expand in place: the
//! size of each function, which ones call each other in a cycle, which have
//! effects, and which values are only needed right where they are used.
use crate::ssa::id;
use barb::{
    Atom, Body, ConstantView, CtorId, Definition, Expr, ExprId, Facts, FnId, Program, TypeShape,
    type_shape,
};

#[derive(Clone, Copy, Default)]
pub(crate) struct Fact {
    /// Expressions in the body.
    pub(crate) size: u32,
    /// The number of its cycle. Functions in different cycles can't recurse.
    pub(crate) cycle: u32,
    pub(crate) effect: bool,
    /// Can take longer than a few operations.
    pub(crate) deep: bool,
    /// Two parameters that the function only counts down together.
    pub(crate) pair: Option<(u8, u8)>,
    /// Calls itself directly.
    pub(crate) loops: bool,
    /// Bits for parameters that are read once, before anything else happens.
    pub(crate) lazy: u32,
}

pub(crate) struct Info {
    pub(crate) facts: Vec<Fact>,
    /// The number of functions in each cycle.
    pub(crate) members: Vec<u32>,
    /// The bindings to compute where they are used.
    pub(crate) lazy: Vec<bool>,
    /// For each constructor, whether application code uses it.
    pub(crate) exposed: Vec<bool>,
}

struct Scan<'a> {
    p: &'a Program,
    meanings: &'a Facts,
    info: Info,
    /// The callees of each function, as ranges of `calls`.
    calls: Vec<FnId>,
    ranges: Vec<(usize, usize)>,
    /// The locals in scope: the number that each is known to be.
    scope: Vec<Option<u64>>,
}

pub(crate) fn scan(p: &Program, meanings: &Facts) -> Info {
    let count = p.functions().len();
    let ctors = p.type_ids().map(|t| p.ctors(t).len()).sum();
    let mut s = Scan {
        p,
        meanings,
        info: Info {
            facts: vec![Fact::default(); count],
            members: vec![0],
            lazy: vec![false; p.exprs_count()],
            exposed: vec![false; ctors],
        },
        calls: vec![],
        ranges: vec![],
        scope: vec![],
    };
    for f in p.function_ids() {
        let start = s.calls.len();
        match p.function(f).definition {
            Definition::Body(body) => {
                let library = p.function(f).in_library();
                s.scope.clear();
                s.scope.resize(p.params(f).len(), None);
                let size = s.body(body, library);
                s.info.facts[f.index()].size = size;
            }
            Definition::External { symbol } => {
                s.info.facts[f.index()].effect = p.name(symbol).ends_with('!');
            }
        }
        let loops = s.calls[start..].contains(&f);
        let pair = loops.then(|| s.pair(f)).flatten();
        let simple = meanings.operation(f).is_some() || pair.is_some();
        let fact = &mut s.info.facts[f.index()];
        fact.loops = loops && pair.is_none();
        fact.pair = pair;
        fact.deep = loops && !simple;
        s.ranges.push((start, s.calls.len()));
    }
    s.cycles();
    let mut uses = Uses::default();
    for f in p.function_ids() {
        if let Some(body) = p.function(f).body() {
            uses.function(p, &mut s.info, f, body);
        }
    }
    s.info
}

/// The most that a library word type of this name holds, or 0.
pub(crate) fn library_word(p: &Program, ctor: CtorId) -> u64 {
    match p.name(p.type_(p.ctor(ctor).owner).name) {
        "U8" => 0xff,
        "U16" => 0xffff,
        "U32" => 0xffff_ffff,
        "U64" => u64::MAX,
        _ => 0,
    }
}

impl Scan<'_> {
    fn body(&mut self, body: Body, library: bool) -> u32 {
        let p = self.p;
        let base = self.scope.len();
        let mut size = 0;
        for id in p.expressions(body) {
            size += 1;
            let mut known = None;
            match p.expr(id) {
                Expr::Call(callee, _) => self.calls.push(callee),
                // A literal such as `'a'` is a number that fits.
                Expr::Con(ctor, args) if !library => {
                    let most = library_word(p, ctor);
                    let mut args = p.atoms(args).iter().map(|a| self.scope[a.0.index()]);
                    if !args.all(|n| n.is_some_and(|n| n <= most)) {
                        self.info.exposed[ctor.index()] = true;
                    }
                }
                Expr::Static(c) => {
                    if let ConstantView::Natural(n) = p.constant(c).view() {
                        known = n.try_u64().ok();
                    }
                }
                Expr::Match(_, arms) => {
                    for arm in p.arms(arms) {
                        let outer = self.scope.len();
                        let fields = p.fields(arm.ctor).len();
                        self.scope.resize(outer + fields, None);
                        size += self.body(arm.body, library);
                        self.scope.truncate(outer);
                    }
                }
                Expr::Atom(_) | Expr::Con(..) => {}
            }
            self.scope.push(known);
        }
        self.scope.truncate(base);
        size
    }

    // `difference(a, b)` goes on with `a - 1` and `b - 1` until one of them is
    // zero, and does nothing else on the way. So it can start where it stops.
    fn pair(&self, f: FnId) -> Option<(u8, u8)> {
        let p = self.p;
        let count = p.params(f).len();
        let mut body = p.function(f).body()?;
        // For each parameter, the local that is one less.
        let mut less = vec![None; count];
        let mut next = count;
        loop {
            if !p.bindings(body.bindings).is_empty() {
                return None;
            }
            match p.expr(body.tail) {
                Expr::Match(on, arms) => {
                    let on = on.0.index();
                    if on >= count || less[on].is_some() {
                        return None;
                    }
                    let TypeShape::Natural { push, .. } = type_shape(p, p.params(f)[on]) else {
                        return None;
                    };
                    less[on] = Some(next);
                    next += 1;
                    let mut arms = p.arms(arms).iter();
                    let other = arms.clone().find(|a| a.ctor != push)?;
                    if self.mentions(other.body, f) {
                        return None;
                    }
                    body = arms.find(|a| a.ctor == push)?.body;
                }
                Expr::Call(g, args) if g == f => {
                    let mut args = p.atoms(args).iter().zip(&less).enumerate();
                    let steps = args.all(|(i, (a, less))| a.0.index() == less.unwrap_or(i));
                    let mut pair = (0..count).filter(|&i| less[i].is_some());
                    let (a, b) = (pair.next()?, pair.next()?);
                    let two = steps && pair.next().is_none();
                    return two.then_some((u8::try_from(a).ok()?, u8::try_from(b).ok()?));
                }
                _ => return None,
            }
        }
    }

    fn mentions(&self, body: Body, f: FnId) -> bool {
        let p = self.p;
        p.expressions(body).any(|e| match p.expr(e) {
            Expr::Call(g, _) => g == f,
            Expr::Match(_, arms) => p.arms(arms).iter().any(|a| self.mentions(a.body, f)),
            _ => false,
        })
    }

    // Tarjan's algorithm with an explicit stack. Callees finish first, so an
    // effect reaches every caller in the same walk.
    fn cycles(&mut self) {
        let count = self.ranges.len();
        let mut order = vec![0u32; count];
        let mut low = vec![0u32; count];
        let mut open = Vec::new();
        let mut on = vec![false; count];
        let mut work: Vec<(usize, usize)> = Vec::new();
        let (mut next, mut cycle) = (0, 0);
        for root in 0..count {
            if order[root] != 0 {
                continue;
            }
            work.push((root, self.ranges[root].0));
            while let Some(&mut (f, ref mut at)) = work.last_mut() {
                if order[f] == 0 {
                    next += 1;
                    order[f] = next;
                    low[f] = next;
                    on[f] = true;
                    open.push(f);
                }
                if *at < self.ranges[f].1 {
                    let callee = self.calls[*at].index();
                    *at += 1;
                    if order[callee] == 0 {
                        work.push((callee, self.ranges[callee].0));
                    } else if on[callee] {
                        low[f] = low[f].min(order[callee]);
                    }
                    continue;
                }
                work.pop();
                if let Some(&(caller, _)) = work.last() {
                    low[caller] = low[caller].min(low[f]);
                }
                if low[f] == order[f] {
                    cycle += 1;
                    self.close(&mut open, &mut on, f, cycle);
                }
            }
        }
    }

    fn close(&mut self, open: &mut Vec<usize>, on: &mut [bool], f: usize, cycle: u32) {
        let first = open.iter().rposition(|&g| g == f).unwrap();
        let effect = open[first..].iter().any(|&g| {
            let (start, end) = self.ranges[g];
            self.info.facts[g].effect
                || self.calls[start..end]
                    .iter()
                    .any(|c| self.info.facts[c.index()].effect)
        });
        let deep = open.len() - first > 1
            || self.info.facts[f].deep
            || self
                .meanings
                .operation(self.p.function_ids().nth(f).unwrap())
                .is_none()
                && self.calls[self.ranges[f].0..self.ranges[f].1]
                    .iter()
                    .any(|c| self.info.facts[c.index()].deep);
        self.info.members.push(id(open.len() - first));
        for g in open.drain(first..) {
            on[g] = false;
            self.info.facts[g].cycle = cycle;
            self.info.facts[g].effect = effect;
            self.info.facts[g].deep = deep;
        }
    }
}

/// How often a local is read, and by which item of its own body.
#[derive(Clone, Copy)]
struct Use {
    count: u32,
    depth: u32,
    item: u32,
    /// When it was last read, among all the reads of the function.
    time: u32,
}

/// Whether a binding computes nothing where it stands.
fn still(p: &Program, info: &Info, e: ExprId) -> bool {
    info.lazy[e.index()] || matches!(p.expr(e), Expr::Static(_) | Expr::Atom(_))
}

const NESTED: u32 = u32::MAX;

#[derive(Default)]
struct Uses {
    locals: Vec<Use>,
    /// The item that is being read at each depth.
    items: Vec<u32>,
    reads: u32,
}

impl Uses {
    fn function(&mut self, p: &Program, info: &mut Info, id: FnId, body: Body) {
        self.locals.clear();
        self.items.clear();
        let count = p.params(id).len();
        for _ in 0..count {
            self.bind(1);
        }
        self.body(p, info, body);
        let ready = p.bindings(body.bindings);
        // Arguments are computed in order too.
        let mut last = u32::MAX;
        for (i, u) in self.locals.iter().take(count.min(32)).enumerate().rev() {
            let near = u.count == 1
                && u.item != NESTED
                && ready[..u.item as usize].iter().all(|&e| still(p, info, e));
            let near = near && u.time < last && info.facts[id.index()].pair.is_none();
            if near {
                last = u.time;
            }
            info.facts[id.index()].lazy |= u32::from(near) << i;
        }
    }

    fn bind(&mut self, depth: usize) {
        self.locals.push(Use {
            count: 0,
            depth: id(depth),
            item: NESTED,
            time: 0,
        });
    }

    fn read(&mut self, atom: Atom) {
        let depth = self.items.len();
        let item = self.items[depth - 1];
        let local = &mut self.locals[atom.0.index()];
        local.count += 1;
        self.reads += 1;
        local.time = self.reads;
        local.item = if local.depth as usize == depth {
            item
        } else {
            NESTED
        };
    }

    // Returns whether the body has no effects.
    fn body(&mut self, p: &Program, info: &mut Info, body: Body) -> bool {
        self.items.push(0);
        let depth = self.items.len();
        let base = self.locals.len();
        let bindings = p.bindings(body.bindings);
        let mut pure = true;
        let mut quiet = Vec::with_capacity(bindings.len());
        for id in p.expressions(body) {
            let one = self.expression(p, info, id);
            pure &= one;
            quiet.push(one);
            *self.items.last_mut().unwrap() += 1;
            if quiet.len() <= bindings.len() {
                self.bind(depth);
            }
        }
        for (i, id) in bindings.iter().enumerate().rev() {
            let u = self.locals[base + i];
            // Delayed values are computed in the order that they stand in.
            // Otherwise one could keep a list that the next changes in place.
            let ordered = |j: usize| {
                let v = self.locals[base + j];
                !info.lazy[bindings[j].index()]
                    || v.item < u.item
                    || v.item == u.item && u.time < v.time
            };
            info.lazy[id.index()] = quiet[i]
                && u.count == 1
                && u.item != NESTED
                && matches!(p.expr(*id), Expr::Call(..) | Expr::Match(..))
                && bindings[i + 1..u.item as usize]
                    .iter()
                    .all(|&b| still(p, info, b))
                && (i + 1..u.item as usize).all(ordered);
        }
        self.locals.truncate(base);
        self.items.pop();
        pure
    }

    fn expression(&mut self, p: &Program, info: &mut Info, id: ExprId) -> bool {
        match p.expr(id) {
            Expr::Atom(a) => self.read(a),
            Expr::Static(_) => {}
            Expr::Con(_, args) => p.atoms(args).iter().for_each(|&a| self.read(a)),
            Expr::Call(f, args) => {
                p.atoms(args).iter().for_each(|&a| self.read(a));
                return !info.facts[f.index()].effect;
            }
            Expr::Match(on, arms) => {
                self.read(on);
                let mut pure = true;
                for arm in p.arms(arms) {
                    let base = self.locals.len();
                    for _ in p.fields(arm.ctor) {
                        self.bind(self.items.len() + 1);
                    }
                    pure &= self.body(p, info, arm.body);
                    self.locals.truncate(base);
                }
                return pure;
            }
        }
        true
    }
}
