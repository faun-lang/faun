//! Builds only the first elements of a list that is matched against a few exact
//! lengths.
//!
//! The producer is copied once for each length, up to the longest. A smaller
//! producer can therefore be copied for longer patterns. After it passes the
//! longest length, the producer keeps running but drops its elements, so its
//! effects still happen. Readers with the same longest length share the copies.
use super::{Change, Origin, Walk, scoped};
use crate::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, TypeId, copy, walk};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

/// The size limit for one set of copies of a producer.
const WRITTEN: usize = 2304;

fn at(i: usize) -> Atom {
    Atom(Local::at(i))
}

/// A match on the result of the walk that reads at most a few elements.
struct Reader {
    base: usize,
    branches: Vec<Body>,
    leaves: Vec<ExprId>,
    test: ExprId,
    source: ExprId,
}

/// The type that holds a prefix and the walk that returns it, for each longest
/// length.
type Workers = HashMap<usize, (TypeId, FnId)>;

/// Rewrites each of `callers` that matches the result of `builder` against a
/// few exact lengths, and adds it to `rewritten`. Returns whether no calls of
/// `builder` are left.
pub(super) fn fuse(
    p: &mut Program,
    callers: &[FnId],
    builder: &Walk,
    rewritten: &mut HashSet<FnId>,
) -> bool {
    let list = p.params(builder.id)[builder.accumulator];
    if p.function(builder.id).result != list || p.entry() == builder.id || !safe(p, builder) {
        return false;
    }
    let size = p.code_size(p.function(builder.id).body().unwrap());
    let most = WRITTEN / size.max(1);
    let mut workers = Workers::default();
    for &caller in callers {
        while let Some(reader) = Reader::next(p, caller, builder, most) {
            reader.install(p, caller, builder, &mut workers);
            rewritten.insert(caller);
        }
    }
    callers
        .iter()
        .all(|&caller| !walk::calls(p, p.function(caller).body().unwrap(), builder.id))
}

fn safe(p: &Program, builder: &Walk) -> bool {
    let b = p.function(builder.id).body().unwrap();
    let mut ok = true;
    scoped::visit(p, b, &mut scoped::parameters(p, builder.id), &mut |e, s| {
        if let Expr::Call(f, args) = p.expr(e)
            && f == builder.id
        {
            let a = p.atoms(args)[builder.accumulator];
            ok &= a == at(builder.accumulator)
                || matches!(s[a.0.index()],Origin::Binding(x) if matches!(builder.changes.get(&x),Some(Change::Append{..})));
        }
        if let Expr::Match(on, _) = p.expr(e) {
            ok &= on != at(builder.accumulator)
                && !matches!(s[on.0.index()],Origin::Binding(x) if builder.changes.contains_key(&x));
        }
    });
    let mut ends = 0;
    ok && walk::tails(p, b.tail, &mut |e| {
        ends += 1;
        matches!(p.expr(e),Expr::Call(f,_) if f==builder.id)
            || matches!(builder.changes.get(&e), Some(Change::Built))
    }) && ends
        == walk::within(p, b)
            .filter(|&e| {
                matches!(p.expr(e),Expr::Call(f,_) if f==builder.id)
                    || matches!(builder.changes.get(&e), Some(Change::Built))
            })
            .count()
}
impl Reader {
    /// Finds the first match in `caller` that distinguishes at most `most`
    /// lengths.
    fn next(p: &Program, caller: FnId, builder: &Walk, most: usize) -> Option<Self> {
        let body = p.function(caller).body()?;
        let mut found = None;
        scoped::visit(
            p,
            body,
            &mut scoped::parameters(p, caller),
            &mut |test, origins| {
                if found.is_none()
                    && let Expr::Match(on, arms) = p.expr(test)
                    && let Origin::Binding(source) = origins[on.0.index()]
                {
                    found = Self::find(p, builder, origins, source, test, arms, most)
                        .filter(|reader| reader.single(p, caller, body));
                }
            },
        );
        found
    }

    fn find(
        p: &Program,
        builder: &Walk,
        s: &[Origin],
        source: ExprId,
        test: ExprId,
        arms: crate::Range,
        most: usize,
    ) -> Option<Self> {
        let shape = crate::sequence::sequence(p, p.function(builder.id).result)?;
        if shape.recursive != 1 {
            return None;
        }
        let mut leaves = vec![];
        let mut saw = false;
        if !walk::tails(p, source, &mut |e| {
            leaves.push(e);
            match p.expr(e) {
                Expr::Call(f, _) if f == builder.id => {
                    saw = true;
                    true
                }
                Expr::Con(c, _) => c == shape.push,
                _ => false,
            }
        }) || !saw
        {
            return None;
        }
        Some(Self {
            base: s.len(),
            branches: Self::branches(p, s.len(), shape, arms, most)?,
            leaves,
            test,
            source,
        })
    }

    /// Returns the body for each length from zero up, and then the body for all
    /// greater lengths. Returns nothing if there are more than `most` of them.
    fn branches(
        p: &Program,
        base: usize,
        shape: super::SequenceConstructors,
        mut arms: crate::Range,
        most: usize,
    ) -> Option<Vec<Body>> {
        let mut branches = vec![];
        while branches.len() + 2 <= most {
            let n = branches.len();
            let [nil, cons] = walk::split_arms(p, arms, shape.empty, shape.push)?;
            branches.push(nil.body);
            let rest = base + 2 * n + 1;
            let reads = walk::reads(p, walk::within(p, cons.body), rest);
            if reads == 0 {
                if n == 0 || walk::reads(p, walk::within(p, cons.body), rest - 1) != 0 {
                    return None;
                }
                branches.push(cons.body);
                return Some(branches);
            }
            let top = walk::top_match(p, cons.body)?;
            if reads != 1 || top.subject != rest {
                return None;
            }
            arms = top.arms;
        }
        None
    }

    fn single(&self, p: &Program, id: FnId, b: Body) -> bool {
        let mut reads = 0;
        let mut valid = true;
        scoped::visit(p, b, &mut scoped::parameters(p, id), &mut |e, s| {
            for a in walk::operands(p, e) {
                if matches!(s[a.0.index()],Origin::Binding(x) if x==self.source) {
                    reads += 1;
                }
            }
            if self.leaves.contains(&e)
                && let Expr::Con(_, args) = p.expr(e)
            {
                valid &= scoped::is_empty(p, s, p.atoms(args)[1]);
            }
        });
        valid
            && reads == 1
            && self
                .leaves
                .iter()
                .chain([&self.test, &self.source])
                .all(|&id| walk::within(p, b).filter(|&e| e == id).count() == 1)
    }
    fn install(&self, p: &mut Program, caller: FnId, builder: &Walk, workers: &mut Workers) {
        let overflow = self.branches.len() - 1;
        let (ty, first) = *workers
            .entry(overflow)
            .or_insert_with(|| Self::workers(p, builder, overflow));
        self.reader(p, caller, builder, ty, first);
    }

    fn workers(p: &mut Program, builder: &Walk, overflow: usize) -> (TypeId, FnId) {
        let list = p.params(builder.id)[builder.accumulator];
        let shape = crate::sequence::sequence(p, list).unwrap();
        let elem = p.fields(shape.push)[0];
        let ty = p.declare_type("Prefix");
        let fields = vec![elem; overflow];
        let mut ctors = (0..overflow)
            .map(|n| crate::constructor("Exact", &fields[..n]))
            .collect::<Vec<_>>();
        ctors.push(crate::constructor("More", &fields[..overflow - 1]));
        p.define_type(ty, &ctors);

        let mut base = p.params(builder.id).to_vec();
        base.remove(builder.accumulator);
        // A step that adds nothing calls the same copy again. A step that
        // appends an element calls the next copy and passes the element as a
        // parameter.
        let mut workers = vec![];
        for n in 0..=overflow {
            let mut inputs = base.clone();
            inputs.extend_from_slice(
                p.fields(p.ctor_at(ty, u32::try_from(n).expect("bounded length"))),
            );
            workers.push(p.declare(
                &format!("{}.prefix{n}", p.name(p.function(builder.id).name)),
                &inputs,
                ty,
            ));
        }
        for n in 0..workers.len() {
            Self::worker(p, builder, ty, &workers, base.len(), n);
        }
        (ty, workers[0])
    }

    fn worker(
        p: &mut Program,
        builder: &Walk,
        ty: TypeId,
        workers: &[FnId],
        fixed: usize,
        n: usize,
    ) {
        let worker = workers[n];
        let body = p.function(builder.id).body().unwrap();
        let count = p.params(worker).len();
        let mut edit = |p: &mut Program, _: &mut copy::Scope, e, x| {
            if let (Some(Change::Append { element }), Expr::Con(_, xs)) =
                (builder.changes.get(&e), x)
            {
                return Expr::Atom(p.atoms(xs)[*element]);
            }
            let Expr::Call(f, xs) = x else { return x };
            let end = matches!(builder.changes.get(&e), Some(Change::Built));
            if !end && f != builder.id {
                return x;
            }
            let mut args = p.atoms(xs).to_vec();
            let pos = if end { 0 } else { builder.accumulator };
            let Expr::Call(_, original) = p.expr(e) else {
                unreachable!()
            };
            let added = p.atoms(original)[pos] != at(builder.accumulator);
            let item = args.remove(pos);
            let mut stored = (fixed..count).map(at).collect::<Vec<_>>();
            if added && n + 2 < workers.len() {
                stored.push(item);
            }
            let k = (n + usize::from(added)).min(workers.len() - 1);
            if end {
                Expr::Con(
                    p.ctor_at(ty, u32::try_from(k).expect("bounded length")),
                    p.terms.store_atoms(stored.into_iter()),
                )
            } else {
                args.extend(stored);
                Expr::Call(workers[k], p.terms.store_atoms(args.into_iter()))
            }
        };
        let mut locals = (0..fixed).map(at).collect::<Vec<_>>();
        locals.insert(builder.accumulator, at(0));
        let new = copy::body(p, body, locals, count, Some(&mut edit));
        p.replace_body(worker, new);
    }
    fn reader(&self, p: &mut Program, caller: FnId, builder: &Walk, ty: TypeId, first: FnId) {
        let b = p.function(caller).body().unwrap();
        let mut arms = vec![];
        for (n, &branch) in self.branches.iter().enumerate() {
            let ctor = p.ctor_at(ty, u32::try_from(n).expect("bounded length"));
            let mut locals = (0..self.base).map(at).collect::<Vec<_>>();
            // Each pair of a head and a tail becomes one element. The tails are
            // never read, and neither is the extra head in the arm for greater
            // lengths.
            for i in 0..n {
                locals.extend([at(self.base + i), at(0)]);
            }
            let body = copy::body(p, branch, locals, self.base + p.fields(ctor).len(), None);
            arms.push(Arm { ctor, body });
        }
        let arms = p.terms.store_arms(&arms);
        let one = p.ctor_at(ty, 1);
        let new = p.terms.rewrite(b, &mut |t, e| match t.expr(e) {
            Expr::Call(_, args) if self.leaves.contains(&e) => {
                let mut args = t.atoms(args).to_vec();
                args.remove(builder.accumulator);
                Some(Expr::Call(first, t.store_atoms(args.into_iter())))
            }
            Expr::Con(_, xs) if self.leaves.contains(&e) => {
                let item = t.atoms(xs)[0];
                Some(Expr::Con(one, t.store_atoms(std::iter::once(item))))
            }
            Expr::Match(on, _) if e == self.test => Some(Expr::Match(on, arms)),
            _ => None,
        });
        p.replace_body(caller, new);
    }
}
