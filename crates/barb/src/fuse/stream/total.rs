//! Each recursive call must shrink its first argument. Calls between
//! definitions must be acyclic, including helpers called by the fold.
use super::{Body, CtorId, Expr, FnId, Program, local, walk};
use crate::{Operation, facts::Recognised};

#[derive(Clone, Copy, Default)]
enum Fact {
    #[default]
    Other,
    Smaller,
    Suffix(CtorId),
    Divisor,
    Quotient,
    Positive(CtorId),
}

pub(super) fn proves(p: &Program, k: &Recognised, id: FnId) -> bool {
    let mut proof = Proof {
        p,
        k,
        seen: vec![None; p.functions().len()],
    };
    proof.function(id).is_some()
}

struct Proof<'a> {
    p: &'a Program,
    k: &'a Recognised,
    seen: Vec<Option<bool>>,
}
impl Proof<'_> {
    fn function(&mut self, id: FnId) -> Option<()> {
        let p = self.p;
        if id.index() >= self.k.operations.len() {
            return None;
        }
        if self.k.is_recognised(id) {
            return Some(());
        }
        if let Some(ok) = self.seen[id.index()] {
            return ok.then_some(());
        }
        self.seen[id.index()] = Some(false);
        let body = p.function(id).body()?;
        self.body(id, body, &mut vec![Fact::Other; p.params(id).len()], false)?;
        self.seen[id.index()] = Some(true);
        Some(())
    }
    fn body(&mut self, id: FnId, b: Body, facts: &mut Vec<Fact>, positive: bool) -> Option<()> {
        let p = self.p;
        let base = facts.len();
        for &e in p.bindings(b.bindings).iter().chain([&b.tail]) {
            let fact = match p.expr(e) {
                Expr::Static(k) if matches!(p.constant(k).view(),crate::ConstantView::Natural(n) if n.try_u64().is_ok_and(|n|n>=2)) => {
                    Fact::Divisor
                }
                Expr::Call(f, args) => self.call(id, f, args, facts, positive)?,
                Expr::Match(on, arms) => {
                    if arms.is_empty() {
                        return None;
                    }
                    let test = facts[on.0.index()];
                    let at = facts.len();
                    for arm in p.arms(arms) {
                        let smaller =
                            on == local(0) || matches!(test,Fact::Suffix(c) if c==arm.ctor);
                        facts.resize(
                            at + p.fields(arm.ctor).len(),
                            if smaller { Fact::Smaller } else { Fact::Other },
                        );
                        self.body(
                            id,
                            arm.body,
                            facts,
                            positive || matches!(test,Fact::Positive(c) if c==arm.ctor),
                        )?;
                        facts.truncate(at);
                    }
                    Fact::Other
                }
                _ => Fact::Other,
            };
            facts.push(fact);
        }
        facts.truncate(base);
        Some(())
    }
    fn call(
        &mut self,
        id: FnId,
        f: FnId,
        args: crate::Range,
        facts: &[Fact],
        positive: bool,
    ) -> Option<Fact> {
        let p = self.p;
        if f == id {
            let first = p.atoms(args).first()?;
            return match facts[first.0.index()] {
                Fact::Smaller => Some(Fact::Other),
                Fact::Quotient if positive => Some(Fact::Other),
                _ => None,
            };
        }
        self.function(f)?;
        Some(match p.atoms(args) {
            [x, y] if *x == local(0) && matches!(facts[y.0.index()], Fact::Divisor) => {
                match self.k.operations[f.index()] {
                    Some(Operation::LessThan { no, .. }) => Fact::Positive(no),
                    Some(Operation::Div) => Fact::Quotient,
                    _ => Fact::Other,
                }
            }
            [x, ..] if matches!(facts[x.0.index()], Fact::Smaller) && !self.k.is_recognised(f) => {
                suffix(p, f).map_or(Fact::Other, Fact::Suffix)
            }
            _ => Fact::Other,
        })
    }
}

// A successful prefix remover either returns the input or forwards
// a recursive result from a smaller input. Other tags carry no proof.
fn suffix(p: &Program, id: FnId) -> Option<CtorId> {
    let b = p.function(id).body()?;
    let mut result = None;
    walk::tails(p, b.tail, &mut |e| {
        if let Expr::Con(c, args) = p.expr(e)
            && p.atoms(args) == [local(0)]
        {
            result = Some(c);
        }
        true
    });
    let c = result?;
    walk::tails(p, b.tail, &mut |e| match p.expr(e) {
        Expr::Call(f, _) => f == id,
        Expr::Con(tag, args) => tag != c || p.atoms(args) == [local(0)],
        Expr::Static(_) => p.constructor_of(e).is_some_and(|tag| tag != c),
        _ => false,
    })
    .then_some(c)
}
