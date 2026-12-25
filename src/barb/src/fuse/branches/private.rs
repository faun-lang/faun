//! Computes the only fold of a tree while the tree is built.
//!
//! Every constructor of the tree is replaced by the arm of the fold for it, so
//! the producers return the fold's result instead of a tree. The type of the
//! tree changes wherever it is part of another type, such as the `(tree, rest)`
//! that a parser returns, even across mutually recursive calls. The final call
//! of the fold is then removed. Every producer still runs, in the same order.

use super::{Atom, Body, CtorId, Expr, FnId, HashMap, Local, Program, UseOfChildren, copy, walk};
use crate::{Arm, TypeId, program::FunctionBody};

pub(super) fn fuse(p: &mut Program) {
    while let Some((reader, arms, types)) = candidate(p) {
        Rewrite::apply(p, reader, &arms, &types);
        crate::sweep::sweep(p);
    }
}

// A fold that fails may skip a later child, but here every child is folded.
// That is safe because the fold uses only operations that always return, and
// calls itself only on smaller trees. It still chooses which error to return.
fn candidate(p: &mut Program) -> Option<(FnId, Vec<Arm>, Vec<TypeId>)> {
    let known = p.recognised().clone();
    p.function_ids().find_map(|id| {
        let &[input] = p.params(id) else { return None };
        let arms = super::reader(p, &known, id, UseOfChildren::Conditional)?;
        let types = containers(p, input);
        (types.len() > 1 && private(p, id, &types)).then(|| (id, p.arms(arms).to_vec(), types))
    })
}

fn containers(p: &Program, input: TypeId) -> Vec<TypeId> {
    let mut types = vec![input];
    loop {
        let before = types.len();
        for i in 0..p.types().len() {
            let ty = TypeId::at(i);
            if !types.contains(&ty)
                && p.ctors(ty).iter().any(|ctor| {
                    p.types_of(ctor.fields)
                        .iter()
                        .any(|field| types.contains(field))
                })
            {
                types.push(ty);
            }
        }
        if types.len() == before {
            return types;
        }
    }
}

// Returns whether each type contains only types before it in `types`. Copying
// them in any other order, or copying types that contain each other, would need
// forward declarations.
fn in_order(p: &Program, types: &[TypeId]) -> bool {
    types.iter().enumerate().skip(1).all(|(i, &ty)| {
        p.ctors(ty)
            .iter()
            .all(|c| p.types_of(c.fields).iter().all(|t| !types[i..].contains(t)))
    })
}

fn private(p: &Program, reader: FnId, types: &[TypeId]) -> bool {
    let input = types[0];
    if reader == p.entry() || !in_order(p, types) {
        return false;
    }
    let mut constructed = false;
    let mut called = false;
    for id in p.function_ids().filter(|&id| id != reader) {
        let f = p.function(id);
        if (id == p.entry() || f.body().is_none())
            && (types.contains(&f.result) || p.params(id).iter().any(|t| types.contains(t)))
        {
            return false;
        }
        let Some(body) = f.body() else { continue };
        for term in walk::within(p, body) {
            match p.expr(term) {
                Expr::Match(_, arms)
                    if p.arms(arms).iter().any(|a| p.ctor(a.ctor).owner == input) =>
                {
                    return false;
                }
                Expr::Con(c, _) if p.ctor(c).owner == input => constructed = true,
                Expr::Call(f, _) if f == reader => called = true,
                Expr::Static(v) => {
                    let value = p.constant(v);
                    if value.owner() == input
                        || types.contains(&value.owner())
                            && p.fields(value.constructor())
                                .iter()
                                .any(|t| types.contains(t))
                    {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    constructed && called
}

struct Rewrite {
    reader: FnId,
    types: HashMap<TypeId, TypeId>,
    steps: HashMap<CtorId, FnId>,
    workers: HashMap<FnId, FnId>,
}

impl Rewrite {
    fn apply(p: &mut Program, reader: FnId, arms: &[Arm], carriers: &[TypeId]) {
        let original: Vec<_> = p.function_ids().filter(|&id| id != reader).collect();
        let result = p.function(reader).result;
        let mut this = Self::new(p, reader, carriers, result);
        for &arm in arms {
            let step = this.step(p, arm, result);
            this.steps.insert(arm.ctor, step);
        }
        this.install(p, original);
    }

    // The type of the tree is replaced by the fold's result. The types that
    // contain it are copied in dependency order.
    fn new(p: &mut Program, reader: FnId, carriers: &[TypeId], result: TypeId) -> Self {
        let (&tree, enclosing) = carriers.split_first().expect("the tree is first");
        let mut this = Self {
            reader,
            types: HashMap::from_iter([(tree, result)]),
            steps: HashMap::default(),
            workers: HashMap::default(),
        };
        for &ty in enclosing {
            let new = p.copy_type(ty, ".fold", &mut |_, _, field, _| this.ty(field));
            this.types.insert(ty, new);
        }
        this
    }

    fn install(&mut self, p: &mut Program, original: Vec<FnId>) {
        for &id in &original {
            let params: Vec<_> = p.params(id).iter().map(|&t| self.ty(t)).collect();
            let ty = p.function(id).result;
            if params != p.params(id) || self.ty(ty) != ty {
                let name = format!("{}.fold", p.name(p.function(id).name));
                let f = p.declare(&name, &params, self.ty(ty));
                self.workers.insert(id, f);
            }
        }
        self.publish(p, original);
    }

    fn publish(&self, p: &mut Program, original: Vec<FnId>) {
        let mut bodies = Vec::new();
        for id in original {
            let Some(body) = p.function(id).body() else {
                continue;
            };
            let worker = self.workers.get(&id).copied().unwrap_or(id);
            if worker == id && !walk::within(p, body).any(|expr| self.affected(p, p.expr(expr))) {
                continue;
            }
            let body = self.body(p, body, p.params(id).len());
            bodies.push(FunctionBody::new(worker, body));
        }
        p.replace_bodies(bodies);
    }

    fn affected(&self, p: &Program, term: Expr) -> bool {
        match term {
            Expr::Call(f, _) => f == self.reader || self.workers.contains_key(&f),
            Expr::Con(c, _) => self.types.contains_key(&p.ctor(c).owner),
            Expr::Static(v) => self.types.contains_key(&p.constant(v).owner()),
            Expr::Match(_, arms) => p
                .arms(arms)
                .iter()
                .any(|a| self.types.contains_key(&p.ctor(a.ctor).owner)),
            Expr::Atom(_) => false,
        }
    }

    fn ty(&self, ty: TypeId) -> TypeId {
        self.types.get(&ty).copied().unwrap_or(ty)
    }

    fn step(&self, p: &mut Program, arm: Arm, result: TypeId) -> FnId {
        let params: Vec<_> = p.fields(arm.ctor).iter().map(|&t| self.ty(t)).collect();
        let name = format!(
            "{}.{}",
            p.name(p.function(self.reader).name),
            p.name(p.ctor(arm.ctor).name)
        );
        let id = p.declare(&name, &params, result);
        let mut locals = vec![super::super::UNREAD];
        locals.extend((0..params.len()).map(|i| Atom(Local::at(i))));
        let body = copy::body(
            p,
            arm.body,
            locals,
            params.len(),
            Some(&mut |p, _, _, term| match term {
                Expr::Call(f, args) if f == self.reader => Expr::Atom(p.atoms(args)[0]),
                _ => term,
            }),
        );
        p.replace_body(id, body);
        id
    }

    fn ctor(&self, p: &Program, c: CtorId) -> CtorId {
        p.ctor_at(self.ty(p.ctor(c).owner), p.tag(c))
    }

    fn construct(
        &self,
        p: &mut Program,
        scope: &mut copy::Scope,
        c: CtorId,
        args: crate::Range,
    ) -> Expr {
        match self.steps.get(&c) {
            // If the arm only returns a field or wraps fields in a constructor,
            // write it here instead of a call.
            Some(&f)
                if let Some(step) = p.function(f).body()
                    && step.bindings.is_empty()
                    && matches!(
                        p.expr(step.tail),
                        Expr::Atom(_) | Expr::Con(..) | Expr::Static(_)
                    ) =>
            {
                let actual = p.atoms(args).to_vec();
                Expr::Atom(copy::expr(p, step.tail, &actual, scope, None))
            }
            Some(&f) => Expr::Call(f, args),
            None => Expr::Con(self.ctor(p, c), args),
        }
    }

    fn body(&self, p: &mut Program, body: Body, arity: usize) -> Body {
        let locals = (0..arity).map(|i| Atom(Local::at(i))).collect();
        copy::body(
            p,
            body,
            locals,
            arity,
            Some(&mut |p, scope, _, term| match term {
                Expr::Call(f, args) if f == self.reader && !self.workers.contains_key(&f) => {
                    Expr::Atom(p.atoms(args)[0])
                }
                Expr::Call(f, args) => Expr::Call(self.workers.get(&f).copied().unwrap_or(f), args),
                Expr::Con(c, args) => self.construct(p, scope, c, args),
                Expr::Static(v)
                    if let Some(&empty) = self.steps.get(&p.constant(v).constructor())
                        && p.fields(p.constant(v).constructor()).is_empty() =>
                {
                    Expr::Call(empty, crate::Range::default())
                }
                Expr::Static(v) if self.types.contains_key(&p.constant(v).owner()) => {
                    let ty = self.ty(p.constant(v).owner());
                    Expr::Static(p.retype_constant(v, ty))
                }
                Expr::Match(on, arms) => {
                    let mut mapped = p.arms(arms).to_vec();
                    for arm in &mut mapped {
                        arm.ctor = self.ctor(p, arm.ctor);
                    }
                    Expr::Match(on, p.terms.store_arms(&mapped))
                }
                _ => term,
            }),
        )
    }
}
