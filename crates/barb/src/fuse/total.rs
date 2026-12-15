//! Moving a fold across effects needs a proof that it finishes. Check
//! every reachable arm, including the empty case of the outer walk.

use super::{Atom, Body, Expr, FnId, Fusion, SequenceOperation, walk};

#[derive(Clone, Copy)]
enum Fact {
    Unknown,
    One,
    DroppedOne(Atom),
    BeforeLast(Atom),
    Last(Atom, usize),
    Empty,
    Nonempty,
}

impl Fusion<'_> {
    pub(super) fn total_fold(&mut self, id: FnId) -> Option<()> {
        let step = self.fold(id)?.step;
        let n = self.program.params(id).len();
        let rest = n + step.recursive;
        if walk::calls(self.program, step.empty, id) {
            return None;
        }
        let mut facts = vec![Fact::Unknown; n];
        self.total(step.empty, id, rest, &mut facts)?;
        facts.resize(n + 2, Fact::Unknown);
        self.total(step.item, id, rest, &mut facts)
    }

    fn total(&self, body: Body, id: FnId, rest: usize, facts: &mut Vec<Fact>) -> Option<()> {
        let p = &*self.program;
        let base = facts.len();
        for &e in p.bindings(body.bindings).iter().chain([&body.tail]) {
            let fact = match p.expr(e) {
                Expr::Call(f, args) if f == id && p.atoms(args)[0].0.index() == rest => {
                    Fact::Unknown
                }
                Expr::Call(f, args) if self.recognised.operations.get(f.index())?.is_none() => {
                    self.sequence_fact(f, p.atoms(args), facts)?
                }
                Expr::Static(k) => match p.constant(k).view() {
                    crate::ConstantView::Natural(n) if n.try_u64().ok() == Some(1) => Fact::One,
                    _ => Fact::Unknown,
                },
                Expr::Match(on, arms) => {
                    self.total_arms(on, arms, id, rest, facts)?;
                    Fact::Unknown
                }
                _ => Fact::Unknown,
            };
            facts.push(fact);
        }
        facts.truncate(base);
        Some(())
    }

    fn sequence_fact(&self, f: FnId, args: &[Atom], facts: &[Fact]) -> Option<Fact> {
        let p = &*self.program;
        let xs = *args.first()?;
        Some(match self.recognised.sequences[f.index()]? {
            SequenceOperation::Length => match facts[xs.0.index()] {
                Fact::DroppedOne(source) => Fact::BeforeLast(source),
                _ => Fact::Unknown,
            },
            SequenceOperation::Drop => match facts[args[1].0.index()] {
                Fact::One => Fact::DroppedOne(xs),
                Fact::BeforeLast(source) if source == xs => {
                    let list = crate::sequence::sequence(p, p.function(f).result)?;
                    Fact::Last(xs, list.recursive)
                }
                _ => Fact::Unknown,
            },
            SequenceOperation::Take => Fact::Unknown,
            _ => return None,
        })
    }

    fn total_arms(
        &self,
        on: Atom,
        arms: crate::Range,
        id: FnId,
        rest: usize,
        facts: &mut Vec<Fact>,
    ) -> Option<()> {
        let p = &*self.program;
        if arms.is_empty() {
            return None;
        }
        let at = on.0.index();
        let old = facts[at];
        let level = facts.len();
        for arm in p.arms(arms) {
            let n = p.fields(arm.ctor).len();

            // xs.drop(xs.drop(1).len()) has at most one element,
            // and has one whenever xs is nonempty.
            if n == 0
                && matches!(old, Fact::Last(source, _) if matches!(facts[source.0.index()], Fact::Nonempty))
                || n != 0 && matches!(old, Fact::Empty)
            {
                continue;
            }
            facts.resize(level + n, Fact::Unknown);
            match old {
                Fact::Last(_, tail) if n != 0 => facts[level + tail] = Fact::Empty,
                _ if n != 0 => facts[at] = Fact::Nonempty,
                _ => {}
            }
            self.total(arm.body, id, rest, facts)?;
            facts.truncate(level);
            facts[at] = old;
        }
        Some(())
    }
}
