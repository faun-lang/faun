//! A loop that saves a fold can take its answer from the list producer.
//! Leave the producer in place. The fold may move before a host call,
//! so it must finish on every finite list.

use super::{Atom, Body, Expr, ExprId, FnId, Fusion, HashMap, Local, copy, walk};
use crate::scoped::{self, Origin};
use crate::{ConstId, CtorId, Program};

pub(crate) struct Saved {
    pub worker: FnId,
    pub list: usize,
    pub empty: CtorId,
    pub fold: FnId,
    pub seeds: Vec<ConstId>,
    pub subject: usize,
    pub step: CtorId,
}

struct Site<'a> {
    reader: &'a Saved,
    source: ExprId,
    build: FnId,
    call: ExprId,
}

impl Fusion<'_> {
    pub(super) fn saved(&mut self, id: FnId, readers: &HashMap<FnId, Saved>) -> Option<Body> {
        let p = &*self.program;
        let body = p.function(id).body()?;
        let mut site = None;
        scoped::visit(p, body, &mut scoped::parameters(p, id), &mut |e, scope| {
            if let Expr::Call(f, args) = p.expr(e)
                && let Some(reader) = readers.get(&f)
                && let Some(found) = reader.site(self, e, p.atoms(args), scope)
            {
                site = Some(found);
            }
        });
        let site = site?;
        // Expression ids can occur in more than one scope.
        if walk::within(p, body)
            .filter(|&e| e == site.source || e == site.call)
            .count()
            != 2
        {
            return None;
        }
        self.producer(site.build)?;
        self.total_fold(site.reader.fold)?;
        let types = self.program.params(id).to_vec();
        let locals: Vec<_> = (0..types.len()).map(|i| Atom(Local::at(i))).collect();
        let exposed = site.expose(self.program, body, locals.clone());
        self.within = id;
        let fused = self.rewrite_body(exposed, locals, types);
        (!walk::calls(self.program, fused, site.build)).then_some(fused)
    }
}

impl Saved {
    // A sum of unbounded naturals is positive if either operand is.
    // Stop at direct constructors, so the check has bounded cost.
    fn is_step(
        &self,
        p: &Program,
        count: ExprId,
        scope: &[Origin],
        known: &super::Recognised,
    ) -> bool {
        let direct = |e| p.constructor_of(e) == Some(self.step);
        if direct(count) {
            return true;
        }
        let Expr::Call(f, args) = p.expr(count) else {
            return false;
        };
        known.operations.get(f.index()) == Some(&Some(crate::Operation::Add))
            && p.atoms(args)
                .iter()
                .any(|a| matches!(scope[a.0.index()], Origin::Binding(e) if direct(e)))
    }

    fn site(
        &self,
        fusion: &Fusion<'_>,
        call: ExprId,
        args: &[Atom],
        scope: &[Origin],
    ) -> Option<Site<'_>> {
        let p = &*fusion.program;
        if let Origin::Binding(count) = scope[args[self.subject].0.index()]
            && self.is_step(p, count, scope, &fusion.recognised)
            && let Origin::Binding(source) = scope[args[self.list].0.index()]
            && let Expr::Call(build, _) = p.expr(source)
        {
            return Some(Site {
                reader: self,
                source,
                build,
                call,
            });
        }
        None
    }
}

impl Site<'_> {
    fn expose(&self, p: &mut Program, body: Body, locals: Vec<Atom>) -> Body {
        let r = self.reader;
        let mut saved = None;
        let mut edit = |p: &mut Program, s: &mut copy::Scope, e: ExprId, expr: Expr| {
            if e == self.source {
                let list = copy::push(p, s, expr);
                let mut args = vec![list];
                for &seed in &r.seeds {
                    args.push(copy::push(p, s, Expr::Static(seed)));
                }
                let args = p.terms.store_atoms(args.into_iter());
                saved = Some(copy::push(p, s, Expr::Call(r.fold, args)));
                return Expr::Atom(list);
            }
            if e == self.call
                && let Expr::Call(_, args) = expr
            {
                let mut a = p.atoms(args).to_vec();
                let none = p.terms.store_atoms(std::iter::empty());
                a[r.list] = copy::push(p, s, Expr::Con(r.empty, none));
                a.push(saved.expect("the producer precedes its reader"));
                return Expr::Call(r.worker, p.terms.store_atoms(a.into_iter()));
            }
            expr
        };
        let n = locals.len();
        let exposed = copy::body(p, body, locals.clone(), n, Some(&mut edit));
        // Drop the alias returned for the producer so fusion sees its sole reader.
        copy::body(p, exposed, locals, n, None)
    }
}
