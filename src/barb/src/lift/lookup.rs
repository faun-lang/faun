//! For a single read of a fixed list, select among its elements directly.
//! Only the index varies. Each element stays at its original binding.

use crate::partial::Level;
use crate::recognised::Recognised;
use crate::{
    Arm, Atom, Body, CtorId, Expr, ExprId, Program, SequenceOperation, arithmetic, copy, sequence,
    walk,
};

pub(super) struct Lookup {
    pub site: ExprId,
    index: Atom,
    zero: CtorId,
    succ: CtorId,
    items: Vec<Atom>,
    level: usize,
    miss: Body,
    wrap: Option<CtorId>,
}

impl Lookup {
    pub(super) fn find(
        p: &Program,
        known: &Recognised,
        body: Body,
        base: usize,
        levels: &[Level],
        site: ExprId,
    ) -> Option<Self> {
        let (on, arms) = p.expr(site).matched()?;
        let binding = |atom: Atom| walk::bound(p, body, base, atom.0.index());
        let (drop, args) = p.expr(binding(on)?).call()?;
        if known.sequence(drop) != Some(SequenceOperation::Drop) {
            return None;
        }
        let [list, index] = p.operands(args)?;
        let seq = sequence::sequence(p, p.params(drop)[0])?;
        let (zero, succ) = arithmetic::natural(p, p.params(drop)[1])?;
        let level = levels.len();
        let [miss, hit] = walk::split_arms(p, arms, seq.empty, seq.push)?;
        let head = Atom::at(level + 1 - seq.recursive);
        let wrap = match p.expr(hit.body.tail) {
            Expr::Atom(a) if a == head => None,
            Expr::Con(c, fields) if p.atoms(fields) == [head] => Some(c),
            _ => return None,
        };
        if !hit.body.bindings.is_empty() || !matches!(levels[list.0.index()], Level::Closed { .. })
        {
            return None;
        }
        let reads = walk::live_reads(p, body, base);
        if reads[on.0.index() - base] != 1 {
            return None;
        }
        let items = elements(p, seq, list, |a| {
            let id = binding(a)?;
            (reads[a.0.index() - base] == 1 || p.constructor_of(id) == Some(seq.empty))
                .then_some(id)
        })?;
        (!items.is_empty()).then_some(Self {
            site,
            index,
            zero,
            succ,
            items,
            level,
            miss: miss.body,
            wrap,
        })
    }

    pub(super) fn apply(self, p: &mut Program, body: Body) -> Body {
        // Each successor arm binds the predecessor as the next index.
        let locals = (0..self.level).map(Atom::at).collect();
        let mut rest = copy::body(p, self.miss, locals, self.level + self.items.len(), None);
        let (zero, succ) = (self.zero, self.succ);
        for (i, item) in self.items.into_iter().enumerate().rev() {
            let hit = match self.wrap {
                Some(c) => Expr::Con(c, p.terms.store_atoms([item])),
                None => Expr::Atom(item),
            };
            let tail = p.terms.push(hit);
            let hit = p.terms.store_body(&[], tail);
            let mut arms = [
                Arm {
                    ctor: zero,
                    body: hit,
                },
                Arm {
                    ctor: succ,
                    body: rest,
                },
            ];
            arms.sort_by_key(|arm| p.tag(arm.ctor));
            let index = if i == 0 {
                self.index
            } else {
                Atom::at(self.level + i - 1)
            };
            let test = Expr::Match(index, p.terms.store_arms(&arms));
            let tail = p.terms.push(test);
            rest = p.terms.store_body(&[], tail);
        }
        let replacement = p.expr(rest.tail);
        p.terms
            .rewrite(body, &mut |_, e| (e == self.site).then_some(replacement))
    }
}

// Stop at the same limit as unfolding a fold. A packed nonempty tail would
// require decoding new elements, so leave it alone.
fn elements(
    p: &Program,
    seq: sequence::SequenceConstructors,
    mut list: Atom,
    binding: impl Fn(Atom) -> Option<ExprId>,
) -> Option<Vec<Atom>> {
    let mut items = Vec::new();
    for _ in 0..crate::partial::MAX_CALLS {
        let id = binding(list)?;
        if p.constructor_of(id)? == seq.empty {
            return Some(items);
        }
        let (ctor, fields) = p.expr(id).construction()?;
        if ctor != seq.push {
            return None;
        }
        items.push(p.atoms(fields)[1 - seq.recursive]);
        list = p.atoms(fields)[seq.recursive];
    }
    None
}
