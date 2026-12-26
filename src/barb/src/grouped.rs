//! Accumulate a count or sum in a field instead of keeping a list.
//!
//! After fusion a grouped reduction has two writes, append to an empty
//! list and append to the previous field. A match reads the field either
//! to reduce it or to put it into another constructor, for example a pair
//! passed through a sort. All connected fields must agree on the reduction.
//! The input list can have the same type and still keep its elements.

use super::program::FunctionBody;
use super::recognised::{Meaning, Recognised};
use super::scoped::{self, Origin};
use super::{
    Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Operation, Program, Scope,
    SequenceOperation, TypeId, TypeShape, copy, type_shape, walk,
};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Field(CtorId, usize);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    One,
    Element,
    Projection(Field),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Reduction {
    number: TypeId,
    term: Term,
}

#[derive(Default)]
struct Uses {
    blocked: bool,
    linked: Vec<Field>,
    reads: Vec<(ExprId, Reduction)>,
    stores: Vec<(ExprId, bool)>,
    extensions: Vec<ExprId>,
}

pub(crate) fn reduce(p: &mut Program) {
    let known = p.recognised();
    let fields = candidates(p, &known);
    if fields.is_empty() {
        return;
    }
    let mut flow = Flow {
        p,
        known: &known,
        fields,
        uses: vec![0; p.exprs_count()],
        shared: vec![0; p.exprs_count()],
    };
    flow.scan();
    if !flow
        .fields
        .values()
        .any(|f| !f.blocked && !f.extensions.is_empty())
    {
        return;
    }
    let mut plan = Plan::default();
    let protected = protected(p);
    while let Some(&start) = flow.fields.keys().next() {
        let group = flow.connected(start);
        if let Some(reduction) = flow.agree(&group, &protected)
            && let Some(add) =
                known.operation_over(p, Operation::Add, &[reduction.number; 2], reduction.number)
        {
            plan.record(group, reduction, add);
        }
    }
    plan.apply(p);
}

fn candidates(p: &Program, known: &Recognised) -> Map<Field, Uses> {
    let lists: Set<_> = known
        .iter()
        .filter(|&(_, meaning)| meaning == Meaning::Sequence(SequenceOperation::Append))
        .map(|(id, _)| p.function(id).result)
        .collect();
    let mut fields = Map::default();
    for (ctor, def) in p.ctors.iter_enumerated() {
        if !matches!(
            type_shape(p, def.owner),
            TypeShape::Product { .. } | TypeShape::Sum
        ) {
            continue;
        }
        for (i, ty) in p.fields(ctor).iter().enumerate() {
            if lists.contains(ty) {
                fields.insert(Field(ctor, i), Uses::default());
            }
        }
    }
    fields
}

struct Flow<'a> {
    p: &'a Program,
    known: &'a Recognised,
    fields: Map<Field, Uses>,
    uses: Vec<usize>,
    shared: Vec<usize>,
}

const fn field(origin: Origin) -> Option<Field> {
    if let Origin::Field { ctor, at, .. } = origin {
        Some(Field(ctor, at))
    } else {
        None
    }
}

impl Flow<'_> {
    fn scan(&mut self) {
        let p = self.p;
        for id in p.function_ids() {
            if let Some(body) = p.function(id).body() {
                scoped::visit(
                    p,
                    body,
                    &mut scoped::parameters(p, id),
                    &mut |expr, origins| self.visit(expr, origins),
                );
            }
        }
    }

    fn visit(&mut self, id: ExprId, origins: &[Origin]) {
        let p = self.p;
        self.shared[id.index()] += 1;
        for (i, atom) in walk::operands(p, id).enumerate() {
            let origin = origins[atom.0.index()];
            if let Origin::Binding(binding) = origin {
                self.uses[binding.index()] += 1;
            }
            let source = field(origin).filter(|key| self.fields.contains_key(key));
            if let Expr::Con(ctor, _) = p.expr(id) {
                let dest = Field(ctor, i);
                if self.fields.contains_key(&dest) {
                    if let Some(from) = source {
                        self.fields.get_mut(&from).unwrap().linked.push(dest);
                        self.fields.get_mut(&dest).unwrap().linked.push(from);
                    } else {
                        let append = self.store(dest, origin, origins);
                        let writes = self.fields.get_mut(&dest).unwrap();
                        if let Some(store) = append {
                            writes.stores.push(store);
                        } else {
                            writes.blocked = true;
                        }
                    }
                    continue;
                }
            }
            if let Some(from) = source {
                self.read(from, id, i, origins);
            }
        }
    }

    // An initial append may share the empty seed with unrelated lists.
    // Replace the append, leaving its input untouched.
    fn store(&self, dest: Field, origin: Origin, origins: &[Origin]) -> Option<(ExprId, bool)> {
        let id = origin.binding()?;
        let Expr::Call(f, args) = self.p.expr(id) else {
            return None;
        };
        if self.known.sequence(f) != Some(SequenceOperation::Append) {
            return None;
        }
        let base = self.p.atoms(args)[0];
        let empty = scoped::is_empty(self.p, origins, base);
        (empty || field(origins[base.0.index()]) == Some(dest)).then_some((id, empty))
    }

    fn read(&mut self, from: Field, id: ExprId, arg: usize, origins: &[Origin]) {
        let uses = self.fields.get_mut(&from).unwrap();
        let p = self.p;
        if let Expr::Call(f, args) = p.expr(id)
            && arg == 0
        {
            let number = p.function(f).result;
            match self.known.sequence(f) {
                Some(SequenceOperation::Append) => {
                    uses.extensions.push(id);
                    return;
                }
                Some(SequenceOperation::Length) => {
                    uses.reads.push((
                        id,
                        Reduction {
                            number,
                            term: Term::One,
                        },
                    ));
                    return;
                }
                _ => {}
            }
            if let &[_, seed] = p.atoms(args)
                && scoped::is_empty(p, origins, seed)
                && let Some(term) = sum(p, self.known, f)
            {
                uses.reads.push((id, Reduction { number, term }));
                return;
            }
        }
        uses.blocked = true;
    }

    fn connected(&mut self, start: Field) -> Vec<(Field, Uses)> {
        let mut pending = vec![start];
        let mut group = vec![];
        while let Some(key) = pending.pop() {
            if let Some(uses) = self.fields.remove(&key) {
                pending.extend(&uses.linked);
                group.push((key, uses));
            }
        }
        group
    }

    fn agree(&self, group: &[(Field, Uses)], protected: &Set<TypeId>) -> Option<Reduction> {
        let mut wanted = None;
        let mut grows = false;
        for (Field(ctor, _), u) in group {
            if u.blocked || protected.contains(&self.p.ctor(*ctor).owner) {
                return None;
            }
            for &(id, r) in &u.reads {
                if self.shared[id.index()] != 1 || wanted.is_some_and(|old| old != r) {
                    return None;
                }
                wanted = Some(r);
            }
            for &(id, _) in &u.stores {
                if self.shared[id.index()] != 1 || self.uses[id.index()] != 1 {
                    return None;
                }
            }
            for id in &u.extensions {
                if !u.stores.contains(&(*id, false)) {
                    return None;
                }
                grows = true;
            }
        }
        wanted.filter(|_| grows)
    }
}

// Only move a total, pure addition of a natural or one of the element's
// fields. The fold must consume the whole list from the front.
fn sum(p: &Program, known: &Recognised, id: FnId) -> Option<Term> {
    let &[list, nat] = p.params(id) else {
        return None;
    };
    if p.function(id).result != nat || !matches!(type_shape(p, nat), TypeShape::Natural { .. }) {
        return None;
    }
    let seq = super::sequence::sequence(p, list)?;
    let top = walk::top_match(p, p.function(id).body()?)?;
    let [nil, cons] = walk::split_arms(p, top.arms, seq.empty, seq.push)?;
    if top.subject != 0
        || !nil.body.bindings.is_empty()
        || p.expr(nil.body.tail) != Expr::Atom(Atom::at(1))
    {
        return None;
    }
    let rest = 2 + seq.recursive;
    let head = 3 - seq.recursive;
    let (step, base, ctor) = if let Some(open) = walk::top_match(p, cons.body) {
        let &[arm] = p.arms(open.arms) else {
            return None;
        };
        if open.subject != head {
            return None;
        }
        (arm.body, 4 + p.fields(arm.ctor).len(), Some(arm.ctor))
    } else {
        (cons.body, 4, None)
    };
    let value = addend(p, known, id, step, base, rest)?;
    match ctor {
        Some(product) if value >= 4 => Some(Term::Projection(Field(product, value - 4))),
        None if value == head => Some(Term::Element),
        _ => None,
    }
}

fn addend(
    p: &Program,
    known: &Recognised,
    id: FnId,
    step: Body,
    base: usize,
    rest: usize,
) -> Option<usize> {
    let &[add] = p.bindings(step.bindings) else {
        return None;
    };
    let Expr::Call(f, terms) = p.expr(add) else {
        return None;
    };
    let Expr::Call(next, args) = p.expr(step.tail) else {
        return None;
    };
    if known.operation(f) != Some(Operation::Add)
        || p.params(f) != [p.function(id).result; 2]
        || next != id
        || p.atoms(args) != [Atom::at(rest), Atom::at(base)]
    {
        return None;
    }
    let &[Atom(left), Atom(right)] = p.atoms(terms) else {
        return None;
    };
    match (left.index(), right.index()) {
        (1, other) | (other, 1) => Some(other),
        _ => None,
    }
}

// A host call or an encoded constant can supply a field with no visible
// constructor application. Protect those types, including nested fields.
fn protected(p: &Program) -> Set<TypeId> {
    let mut fixed = Set::default();
    let mut pending = Vec::new();
    for f in p.function_ids() {
        if f == p.entry() || p.function(f).body().is_none() {
            pending.extend(p.params(f));
            pending.push(p.function(f).result);
        }
    }
    for id in p.constants.ids() {
        let value = p.constant(id);
        if let ConstantView::Constructor(c) = value.view() {
            if !p.fields(c.constructor()).is_empty() {
                fixed.insert(value.owner());
            }
            for child in c.fields() {
                if !p.fields(child.constructor()).is_empty() {
                    pending.push(child.owner());
                }
            }
        } else if !p.fields(value.constructor()).is_empty() {
            pending.push(value.owner());
        }
    }
    let mut seen = Set::default();
    while let Some(ty) = pending.pop() {
        if seen.insert(ty) {
            fixed.insert(ty);
            for ctor in p.ctors(ty) {
                pending.extend(p.types_of(ctor.fields));
            }
        }
    }
    fixed
}

#[derive(Default)]
struct Plan {
    types: Vec<(Field, TypeId)>,
    edits: Map<ExprId, Change>,
}
#[derive(Clone, Copy)]
enum Change {
    Read,
    Add { add: FnId, term: Term, empty: bool },
}

impl Plan {
    fn record(&mut self, group: Vec<(Field, Uses)>, r: Reduction, add: FnId) {
        for (key, u) in group {
            self.types.push((key, r.number));
            for (id, _) in u.reads {
                self.edits.insert(id, Change::Read);
            }
            for (id, empty) in u.stores {
                self.edits.insert(
                    id,
                    Change::Add {
                        add,
                        term: r.term,
                        empty,
                    },
                );
            }
        }
    }

    fn apply(self, p: &mut Program) {
        if self.types.is_empty() {
            return;
        }
        let mut bodies = Vec::new();
        for f in p.function_ids() {
            let Some(body) = p.function(f).body() else {
                continue;
            };
            if !walk::within(p, body).any(|id| self.edits.contains_key(&id)) {
                continue;
            }
            let count = p.params(f).len();
            let params = (0..count).map(Atom::at).collect();
            let mut edit = |p: &mut Program, scope: &mut Scope, id, expr| {
                self.edits
                    .get(&id)
                    .map_or(expr, |change| change.write(p, scope, expr))
            };
            let new = copy::body(p, body, params, count, Some(&mut edit));
            bodies.push(FunctionBody::new(f, new));
        }
        p.replace_bodies(bodies);
        for (Field(ctor, i), ty) in self.types {
            p.retype_field(ctor, i, ty);
        }
    }
}

impl Change {
    fn write(self, p: &mut Program, scope: &mut Scope, expr: Expr) -> Expr {
        let Expr::Call(_, args) = expr else {
            unreachable!()
        };
        let first = p.atoms(args)[0];
        let Self::Add { add, term, empty } = self else {
            return Expr::Atom(first);
        };
        let element = p.atoms(args)[1];
        let contribution = match term {
            Term::One => Expr::Static(p.intern_number(p.function(add).result, 1).expect("natural")),
            Term::Element => Expr::Atom(element),
            Term::Projection(Field(ctor, i)) => {
                let tail = p.terms.push(Expr::Atom(Atom::at(scope.level() + i)));
                let body = p.terms.store_body(&[], tail);
                Expr::Match(element, p.terms.store_arms(&[Arm { ctor, body }]))
            }
        };
        if empty {
            return contribution;
        }
        let value = scope.push(p, contribution);
        Expr::Call(add, p.terms.store_atoms([first, value]))
    }
}
