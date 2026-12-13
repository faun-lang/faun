//! Avoid constructing values that only a callee destructures.
//!
//! Preserve eager effects. Keep a specialization only if simplification removes
//! a constructor test, and skip bodies that already run at most once.

use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::{Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, TypeId};

const COPIES: usize = 8;
/// Cap additional allocation across all copies of a construction.
const LARGEST: usize = 256;

pub(crate) fn constructions(program: &mut Program) {
    let count = program.functions().len();
    let recognised = program.recognised();
    let recognized_functions = (0..count)
        .map(|at| recognised.is_recognised(FnId::at(at)))
        .collect();
    let entry = program.entry();
    let reached = super::sweep::reached(program, entry).functions;
    let once = super::once::find_single_calls(program, entry, &reached);
    let mut unbuilt = Unbuilt {
        recognized_functions,
        copies: HashMap::default(),
        origins: HashMap::default(),
        redirects: Vec::new(),
        program,
    };
    for (at, &reached) in reached.iter().enumerate().take(count) {
        let id = FnId::at(at);
        if reached && !once[at] && !unbuilt.is_recognised(id) {
            unbuilt.rewrite(id);
        }
    }
    // A kept copy can expose another constructor to specialize.
    let mut first = count;
    // A copy of a copy past this is left as it was made, so that copies
    // cannot multiply without end. Programs here make a few in a hundred.
    let last = count.saturating_mul(2).saturating_add(256);
    loop {
        let end = unbuilt.program.functions().len();
        unbuilt.finish(first, end);
        if first >= end.min(last) {
            break;
        }
        for at in first..end.min(last) {
            let id = FnId::at(at);
            if unbuilt.origins.contains_key(&id) {
                unbuilt.rewrite(id);
            }
        }
        first = end;
    }
}

const NODES: usize = 8;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Shape {
    ctor: CtorId,
    fields: Vec<Option<Self>>,
}

impl Shape {
    fn nodes(&self) -> usize {
        1 + self.fields.iter().flatten().map(Self::nodes).sum::<usize>()
    }
}

type Key = Vec<Option<Shape>>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstructionSource {
    Built,
    Known,
}

#[derive(Clone, Copy)]
enum BodyOrigin {
    Original,
    Specialized,
}

#[derive(Clone)]
struct Construction {
    ctor: CtorId,
    fields: Vec<Atom>,
    source: ConstructionSource,
}

struct Site {
    expr: ExprId,
    callee: FnId,
    args: Vec<Atom>,
    shapes: Vec<Option<Shape>>,
    built: Vec<bool>,
    leaves: Vec<Vec<Atom>>,
}

struct Unbuilt<'a> {
    program: &'a mut Program,
    recognized_functions: Vec<bool>,
    /// A cached `None` means an attempted copy decided no match.
    copies: HashMap<(FnId, Key), Option<FnId>>,
    origins: HashMap<FnId, (FnId, Key)>,
    redirects: Vec<(ExprId, FnId, Vec<Atom>)>,
}

impl Unbuilt<'_> {
    fn is_recognised(&self, id: FnId) -> bool {
        self.recognized_functions.get(id.index()) == Some(&true)
    }

    fn rewrite(&mut self, id: FnId) {
        let Some(body) = self.program.function(id).body() else {
            return;
        };
        let mut sites = Vec::new();
        let mut known = vec![None; self.program.params(id).len()];
        // A specialized copy may expose the end of a recursive sequence.
        let origin = if self.origins.contains_key(&id) {
            BodyOrigin::Specialized
        } else {
            BodyOrigin::Original
        };
        self.sites(body, origin, &mut known, &mut sites);
        for site in sites {
            if site.callee == id && !self.origins.contains_key(&id) {
                continue;
            }
            let Some(key) = self.key(&site) else {
                continue;
            };
            // A recursive call with the same specialization key can reuse the
            // current copy.
            let copy = match self.origins.get(&id) {
                Some((origin, made_for)) if *origin == site.callee && *made_for == key => Some(id),
                _ => self.copy(site.callee, &key),
            };
            let Some(copy) = copy else {
                continue;
            };
            let mut args = Vec::new();
            for (at, leaves) in site.leaves.iter().enumerate() {
                match key[at] {
                    Some(_) => args.extend(leaves.iter().copied()),
                    None => args.push(site.args[at]),
                }
            }
            self.redirects.push((site.expr, copy, args));
        }
    }

    /// Simplify a generation together so purity and recognition are computed
    /// once. Publish calls only after deciding which copies removed a test.
    fn finish(&mut self, first: usize, end: usize) {
        let copies: Vec<_> = (first..end).map(FnId::at).collect();
        super::normalize::resimplify(self.program, &copies);
        for copy in copies {
            let (original, ref key) = self.origins[&copy];
            let branches = |id| {
                let body = self.program.function(id).body().expect("copied a body");
                super::specialize::branches(self.program, body)
            };
            // Charge the retained body. A known constructor can remove
            // most of the original, including entire recursive paths.
            let body = self.program.function(copy).body().expect("copied a body");
            // Fieldless arguments decide branches in this same copy.
            let nodes: usize = key
                .iter()
                .flatten()
                .filter(|shape| !shape.fields.is_empty())
                .map(Shape::nodes)
                .sum();
            if branches(copy) >= branches(original)
                || nodes
                    .max(1)
                    .saturating_mul(super::inline::cost(self.program, body))
                    > LARGEST
            {
                let key = self.origins.remove(&copy).expect("a copy has an origin");
                self.copies.insert(key, None);
            }
        }
        for (expr, copy, args) in self.redirects.drain(..) {
            if self.origins.contains_key(&copy) {
                let args = self.program.terms.store_atoms(args.into_iter());
                self.program.write(expr, Expr::Call(copy, args));
            }
        }
    }

    fn sites(
        &self,
        body: Body,
        origin: BodyOrigin,
        known: &mut Vec<Option<Construction>>,
        sites: &mut Vec<Site>,
    ) {
        let depth = known.len();
        let bindings = self.program.bindings(body.bindings);
        let reads = self.live_reads(body, depth);
        for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
            let construction = match self.program.expr(expr) {
                Expr::Con(ctor, fields) if reads.get(at) == Some(&1) => Some(Construction {
                    ctor,
                    fields: self.program.atoms(fields).to_vec(),
                    source: ConstructionSource::Built,
                }),
                Expr::Static(value) => self.fieldless(value, origin),
                Expr::Call(callee, args) => {
                    let args = self.program.atoms(args).to_vec();
                    sites.extend(site(known, expr, callee, args));
                    None
                }
                Expr::Match(_, arms) => {
                    for arm in self.program.arms(arms) {
                        let fields = self.program.fields(arm.ctor).len();
                        known.extend(std::iter::repeat_n(None, fields));
                        self.sites(arm.body, origin, known, sites);
                        known.truncate(known.len() - fields);
                    }
                    None
                }
                Expr::Con(..) | Expr::Atom(_) => None,
            };
            known.push(construction);
        }
        known.truncate(depth);
    }

    /// Fieldless known values need no field extraction.
    fn fieldless(&self, value: super::ConstId, origin: BodyOrigin) -> Option<Construction> {
        let ctor = self.program.constant(value).constructor();
        let owner = self.program.ctor(ctor).owner;
        let natural = matches!(
            super::type_shape(self.program, owner),
            super::TypeShape::Natural { .. }
        );
        (self.program.fields(ctor).is_empty() && !natural).then(|| Construction {
            ctor,
            fields: Vec::new(),
            source: match origin {
                BodyOrigin::Original => ConstructionSource::Known,
                BodyOrigin::Specialized => ConstructionSource::Built,
            },
        })
    }

    /// A dead construction does not count as reading its fields.
    fn live_reads(&self, body: Body, base: usize) -> Vec<usize> {
        let bindings = self.program.bindings(body.bindings);
        let mut reads = vec![0; bindings.len()];
        for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
            for inner in super::walk::nested(self.program, [expr]) {
                for atom in super::walk::operands(self.program, inner) {
                    let level = atom.0.index();
                    if (base..base + at).contains(&level) {
                        reads[level - base] += 1;
                    }
                }
            }
        }
        for at in (0..bindings.len()).rev() {
            if reads[at] == 0
                && let Expr::Con(_, fields) = self.program.expr(bindings[at])
            {
                for atom in self.program.atoms(fields) {
                    let level = atom.0.index();
                    if (base..base + at).contains(&level) {
                        reads[level - base] -= 1;
                    }
                }
            }
        }
        reads
    }

    fn key(&self, site: &Site) -> Option<Key> {
        let callee = site.callee;
        let body = self.program.function(callee).body()?;
        if self.is_recognised(callee) {
            return None;
        }
        let key: Key = site
            .shapes
            .iter()
            .enumerate()
            .map(|(param, shape)| shape.clone().filter(|_| self.destructures(body, param)))
            .collect();
        let built = key
            .iter()
            .zip(&site.built)
            .any(|(shape, &built)| built && shape.is_some());
        let cost = super::inline::cost(self.program, body);
        (built && cost <= LARGEST).then_some(key)
    }

    fn destructures(&self, body: Body, param: usize) -> bool {
        super::walk::within(self.program, body).any(|expr| {
            matches!(self.program.expr(expr),
                Expr::Match(on, arms) if on.0.index() == param && arms.len() > 1)
        })
    }

    fn copy(&mut self, id: FnId, key: &Key) -> Option<FnId> {
        if let Some(&known) = self.copies.get(&(id, key.clone())) {
            return known;
        }
        let copy_count = self
            .copies
            .keys()
            .filter(|(origin, _)| *origin == id)
            .count();
        let copy = (copy_count < COPIES)
            .then(|| self.copied(id, key))
            .flatten();
        self.copies.insert((id, key.clone()), copy);
        if let Some(copy) = copy {
            self.origins.insert(copy, (id, key.clone()));
        }
        copy
    }

    fn copied(&mut self, id: FnId, key: &Key) -> Option<FnId> {
        let body = self.program.function(id).body()?;
        let result = self.program.function(id).result;
        let originals = self.program.params(id).to_vec();
        let mut params: Vec<TypeId> = Vec::new();
        for (at, &ty) in originals.iter().enumerate() {
            match &key[at] {
                Some(shape) => leaf_types(self.program, shape, &mut params),
                None => params.push(ty),
            }
        }
        let name = format!(
            "{}.{}",
            self.program.name(self.program.function(id).name),
            self.program.functions().len()
        );
        let copy = self.program.declare(&name, &params, result);
        let mut scope = Scope::at(params.len());
        let mut taken = 0;
        let mut locals = Vec::new();
        for shape in key {
            let local = if let Some(shape) = shape {
                built(self.program, shape, &mut taken, &mut scope)
            } else {
                taken += 1;
                Atom(Local::at(taken - 1))
            };
            locals.push(local);
        }
        let result = copy::into(self.program, body, locals, &mut scope, None);
        let written = copy::close(self.program, scope, result);
        self.program.replace_body(copy, written);
        Some(copy)
    }
}

fn site(
    known: &[Option<Construction>],
    expr: ExprId,
    callee: FnId,
    args: Vec<Atom>,
) -> Option<Site> {
    let mut built = Vec::new();
    let (mut shapes, mut leaves) = (Vec::new(), Vec::new());
    for &atom in &args {
        let mut nodes = NODES;
        let mut fields = Vec::new();
        // A known flag can decide which path reads a constructed
        // argument. Include it in that copy, never as the sole reason
        // to create one.
        built.push(
            known[atom.0.index()]
                .as_ref()
                .is_some_and(|c| c.source == ConstructionSource::Built),
        );
        shapes.push(taken(known, atom, &mut nodes, &mut fields));
        leaves.push(fields);
    }
    built.iter().any(|&value| value).then_some(Site {
        expr,
        callee,
        args,
        shapes,
        built,
        leaves,
    })
}

fn taken(
    known: &[Option<Construction>],
    atom: Atom,
    nodes: &mut usize,
    leaves: &mut Vec<Atom>,
) -> Option<Shape> {
    let Some(Construction { ctor, fields, .. }) =
        known[atom.0.index()].as_ref().filter(|_| *nodes > 0)
    else {
        leaves.push(atom);
        return None;
    };
    *nodes -= 1;
    let fields = fields
        .iter()
        .map(|&field| taken(known, field, nodes, leaves))
        .collect();
    Some(Shape {
        ctor: *ctor,
        fields,
    })
}

fn leaf_types(program: &Program, shape: &Shape, types: &mut Vec<TypeId>) {
    for (at, field) in shape.fields.iter().enumerate() {
        match field {
            Some(inner) => leaf_types(program, inner, types),
            None => types.push(program.fields(shape.ctor)[at]),
        }
    }
}

fn built(program: &mut Program, shape: &Shape, next: &mut usize, scope: &mut Scope) -> Atom {
    let fields: Vec<Atom> = shape
        .fields
        .iter()
        .map(|field| {
            if let Some(inner) = field {
                built(program, inner, next, scope)
            } else {
                *next += 1;
                Atom(Local::at(*next - 1))
            }
        })
        .collect();
    let fields = program.terms.store_atoms(fields.into_iter());
    copy::push(program, scope, Expr::Con(shape.ctor, fields))
}
