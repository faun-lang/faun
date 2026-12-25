//! Values that something the function holds lends it.
//!
//! A value read out of a field lies in the cell or buffer it was read
//! from, and a value a cell was built from lies in that cell. While the
//! function holds a claim to the holder, the value is alive and needs no
//! claim of its own: testing a tag, a flag or a length through it counts
//! nothing. A use that takes a claim to it takes a new one.
//!
//! A region gives a claim up after its last use of the value, or hands it
//! to the arms of the branch that is that last use. So a lent value read
//! only before then stays lent, and one read after is claimed: where it
//! is read or built in, or on entering the arm that reads it past the
//! holder, and no sooner. The path that only tests a value never counts
//! it.

use super::{Placing, Scope, Site, top};
use crate::ir::liveness::Liveness;
use crate::ir::ownership::{self, managed};
use crate::ir::{Builder, Op, RegionId, ValueId};

/// A value that needs no claim while the function's claim to `root` lasts.
#[derive(Clone, Copy)]
pub(super) struct Lent {
    value: ValueId,
    /// The cell or buffer `value` lies in.
    holder: ValueId,
    /// The value whose claim keeps `holder`: itself, or what lends it.
    root: ValueId,
}

impl Scope {
    /// Whether the instruction just walked left `value` lent.
    pub(super) fn lends(&self, value: ValueId) -> bool {
        self.lent.last().is_some_and(|lent| lent.value == value)
    }
}

/// What lends `value`, where something does.
fn lent(scopes: &[Scope], value: ValueId) -> Option<Lent> {
    let found = |scope: &Scope| scope.lent.iter().find(|lent| lent.value == value).copied();
    scopes.iter().rev().find_map(found)
}

/// The lent values a region reads past the claims it was handed, and the
/// holders it takes apart to claim them.
struct Entered {
    /// Every value those claims lend.
    lent: Vec<Lent>,
    /// The values among them to claim.
    claimed: Vec<ValueId>,
    /// The holders among them that the region does not read, and whose
    /// root it gives up on entry: each is claimed, what it holds is
    /// claimed, and it is given up, which is a cell taken apart.
    apart: Vec<ValueId>,
}

impl Entered {
    fn idle(live: &Liveness<'_>, held: &Lent) -> bool {
        live.dead(held.value, None) && live.dead(held.root, None)
    }

    /// Whether `holder` holds a value to claim, itself or through holders
    /// the region does not read.
    fn holds(&self, live: &Liveness<'_>, holder: ValueId) -> bool {
        self.lent.iter().any(|held| {
            held.holder == holder
                && (self.claimed.contains(&held.value)
                    || Self::idle(live, held) && self.holds(live, held.value))
        })
    }

    /// Note the holders to take apart: those holding a value to claim,
    /// down from each root given up on entry.
    fn take_apart(&mut self, live: &Liveness<'_>) {
        loop {
            let reached =
                |held: &Lent| held.holder == held.root || self.apart.contains(&held.holder);
            let found = self.lent.iter().find(|held| {
                !self.apart.contains(&held.value)
                    && reached(held)
                    && Self::idle(live, held)
                    && self.holds(live, held.value)
            });
            match found {
                Some(held) => self.apart.push(held.value),
                None => return,
            }
        }
    }

    /// Whether the region gives `holder` up on entry: a root it does not
    /// read, or a holder taken apart.
    fn gives_up(&self, live: &Liveness<'_>, holder: ValueId) -> bool {
        let root = |lent: &Lent| lent.root == holder && live.dead(holder, None);
        self.apart.contains(&holder) || self.lent.iter().any(root)
    }
}

impl Placing<'_> {
    /// Claim `value`, just read out of `holder`, unless something the
    /// function holds lends it.
    pub(super) fn claim_read(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness<'_>,
        holder: ValueId,
        value: ValueId,
    ) {
        match self.lender(scopes, live, holder, value) {
            Some(root) => top(scopes).lent.push(Lent {
                value,
                holder,
                root,
            }),
            None => b.claim(self.rebuild.value(value)),
        }
    }

    /// Take a claim to each of `fields` for the cell `built` from them. A
    /// field the region holds and reads again only while it holds the
    /// cell passes its claim to the cell, which lends it back, and with it
    /// everything it lent.
    pub(super) fn take_fields(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        Site { live, index: at }: Site<'_>,
        built: ValueId,
        fields: &[ValueId],
    ) {
        for &old in fields {
            let once = fields.iter().filter(|&&field| field == old).count() == 1;
            if !once || !self.lends_built(scopes, live, at, built, old) {
                self.take(b, scopes, live, at, old);
                continue;
            }
            top(scopes).claim.retain(|&value| value != old);
            for lent in scopes.iter_mut().flat_map(|scope| &mut scope.lent) {
                if lent.root == old {
                    lent.root = built;
                }
            }
            top(scopes).lent.push(Lent {
                value: old,
                holder: built,
                root: built,
            });
        }
    }

    /// What lends `value`, read out of `holder`: the value whose claim
    /// this function holds past every reading of `value`, where one does.
    fn lender(
        &self,
        scopes: &[Scope],
        live: &Liveness<'_>,
        holder: ValueId,
        value: ValueId,
    ) -> Option<ValueId> {
        if !self.lends.get() {
            return None;
        }
        let held = || scopes.iter().any(|scope| scope.claim.contains(&holder));
        let root = lent(scopes, holder)
            .map(|lent| lent.root)
            .or_else(|| held().then_some(holder))?;
        let scope = scopes.last().expect("a region being walked");
        // A scope further out keeps its claim past the whole of this region.
        let lasts = !scope.claim.contains(&root) || self.outlasts(scope.region, live, root, value);
        (lasts && !self.taken_last(scope.region, live, value)).then_some(root)
    }

    /// Whether the cell `built` at `at` lends `old` back: the region
    /// holds the claim to `old` that the cell takes, and reads `old`
    /// again, only while it still holds the cell.
    fn lends_built(
        &self,
        scopes: &[Scope],
        live: &Liveness<'_>,
        at: usize,
        built: ValueId,
        old: ValueId,
    ) -> bool {
        let scope = scopes.last().expect("a region being walked");
        self.lends.get()
            && self.contains(built)
            && managed(self.source().class(old))
            && scope.claim.contains(&old)
            && !live.dead(old, Some(at))
            && self.outlasts(scope.region, live, built, old)
            && !self.taken_last(scope.region, live, old)
    }

    /// Whether `region`, holding a claim to `root`, reads `value` only
    /// while it still does: before its last use of `root`, or in the arms
    /// of the branch that is that last use, which each decide on entry.
    fn outlasts(
        &self,
        region: RegionId,
        live: &Liveness<'_>,
        root: ValueId,
        value: ValueId,
    ) -> bool {
        let branches = |at: usize| matches!(self.source().ops(region).get(at), Some(Op::If { .. }));
        match (live.last(value), live.last(root)) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(read), Some(held)) => read < held || read == held && branches(read),
        }
    }

    /// Whether the last use of `value` in `region` is an instruction of
    /// its own that takes a claim to it: the value is then claimed where
    /// it is met, and that use moves the claim, as for a borrowed one.
    fn taken_last(&self, region: RegionId, live: &Liveness<'_>, value: ValueId) -> bool {
        let source = self.source();
        let last = live.last_single_use(value);
        let Some((op, results)) = last.and_then(|last| source.walk(region).nth(last)) else {
            return false;
        };
        let ownership = ownership::Ownership {
            owned: &self.owned,
            borrows: &self.borrows,
        };
        let mut taken = Vec::new();
        ownership::taken_by(source, op, results, ownership, &mut taken);
        taken.contains(&value)
    }

    /// Claim, on entering a region, each lent value it reads after giving
    /// up or handing on the claim that lent it. The claims come first, so
    /// that claim is still held where they are taken.
    pub(super) fn claim_outlasting(
        &self,
        b: &mut Builder,
        scopes: &mut [Scope],
        live: &Liveness<'_>,
    ) {
        let (scope, outer) = scopes.split_last_mut().expect("a region being walked");
        if scope.claim.is_empty() {
            return;
        }
        let handed = |lent: &&Lent| scope.claim.contains(&lent.root);
        let lent: Vec<Lent> = outer
            .iter()
            .flat_map(|scope| scope.lent.iter().filter(handed))
            .copied()
            .collect();
        let outlasts = |lent: &Lent| self.outlasts(scope.region, live, lent.root, lent.value);
        let read_past = lent.iter().filter(|lent| !outlasts(lent));
        let claimed: Vec<ValueId> = read_past.map(|lent| lent.value).collect();
        if claimed.is_empty() {
            return;
        }
        let mut entered = Entered {
            lent,
            claimed,
            apart: Vec::new(),
        };
        entered.take_apart(live);
        self.claim_entered(b, scope, live, &entered);
        let owned = |lent: &Lent| {
            entered.claimed.contains(&lent.value) || entered.apart.contains(&lent.value)
        };
        for scope in outer {
            scope.lent.retain(|lent| !owned(lent));
        }
    }

    /// Write the claims `entered` names. Those to what lies in nothing
    /// given up here come first, while every claim handed in is held.
    /// Then each root the region gives up on entry is given up, after the
    /// claims to what it holds, and so in turn is each holder taken apart:
    /// the claims to a cell's fields and then the cell given up are a cell
    /// taken apart, which counts nothing where nothing else holds the
    /// cell.
    fn claim_entered(
        &self,
        b: &mut Builder,
        scope: &mut Scope,
        live: &Liveness<'_>,
        entered: &Entered,
    ) {
        let held_in = |holder: ValueId| {
            entered
                .lent
                .iter()
                .filter(move |lent| lent.holder == holder)
        };
        let holder_of = |value: ValueId| entered.lent.iter().find(|lent| lent.value == value);
        for &value in &entered.claimed {
            if holder_of(value).is_none_or(|lent| !entered.gives_up(live, lent.holder)) {
                self.claim(b, value);
            }
        }
        let roots = scope.claim.iter().copied();
        let mut holders: Vec<ValueId> =
            roots.filter(|&root| entered.gives_up(live, root)).collect();
        let mut next = 0;
        while let Some(&holder) = holders.get(next) {
            next += 1;
            for held in held_in(holder) {
                if entered.apart.contains(&held.value) {
                    self.claim(b, held.value);
                    holders.push(held.value);
                } else if entered.claimed.contains(&held.value) {
                    self.claim(b, held.value);
                }
            }
            scope.claim.retain(|&value| value != holder);
            self.release(b, holder);
        }
        scope.claim.extend(&entered.claimed);
    }
}
