//! Avoids building a value that is only passed to a call and destructured
//! there.
//!
//! The callee is copied for the known constructor, and the copy takes the
//! fields as parameters. The fields are still evaluated where they were, so
//! effects keep their order. A copy is kept only if simplifying it removes a
//! match on a constructor. Definitions that run at most once are skipped.

use rustc_hash::FxHashMap as HashMap;

use super::specialize::{self, Argument, Budget, Inputs};
use super::{Atom, Body, CtorId, Expr, ExprId, FnId, Program, TypeId};
use super::{Scope, copy};

const COPIES: usize = 8;

pub(crate) fn constructions(program: &mut Program) {
    let count = program.functions().len();
    let recognised = program.recognised();
    let recognized_functions = (0..count)
        .map(|at| recognised.is_recognised(FnId::at(at)))
        .collect();
    let entry = program.entry();
    let graph = program.graph();
    let reached = graph.reached(entry);
    let once = graph.run_once(entry);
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
    let mut first = count;
    // Stop rewriting copies of copies at this many functions, since they could
    // go on forever. In practice few functions are copied.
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

struct Site {
    expr: ExprId,
    callee: FnId,
    key: Key,
    args: Vec<Atom>,
}

struct Unbuilt<'a> {
    program: &'a mut Program,
    recognized_functions: Vec<bool>,
    /// Rejected copies count towards the per-definition limit too.
    copies: HashMap<FnId, HashMap<Key, Option<FnId>>>,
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
        let mut known = vec![Argument::Unknown; self.program.params(id).len()];
        let in_copy = self.origins.contains_key(&id);
        specialize::visit_calls(
            self.program,
            body,
            Inputs::Constructors,
            &mut known,
            &mut |expr, callee, args, known| {
                if (in_copy || callee != id) && !self.is_recognised(callee) {
                    sites.extend(self.site(expr, callee, args, known, in_copy));
                }
            },
        );
        for site in sites {
            // A recursive call with the same key can call this copy.
            let copy = match self.origins.get(&id) {
                Some((origin, key)) if *origin == site.callee && *key == site.key => Some(id),
                _ => self.copy(site.callee, &site.key),
            };
            if let Some(copy) = copy {
                self.redirects.push((site.expr, copy, site.args));
            }
        }
    }

    /// Simplifies a batch of copies together, so that purity and recognition
    /// are computed once. Calls are redirected only after it is known which
    /// copies removed a match.
    fn finish(&mut self, first: usize, end: usize) {
        let copies: Vec<_> = (first..end).map(FnId::at).collect();
        super::normalize::resimplify(self.program, &copies);
        for copy in copies {
            let (original, ref key) = self.origins[&copy];
            // A constructor without fields costs nothing to build, so it
            // doesn't count.
            let nodes: usize = key
                .iter()
                .flatten()
                .filter(|shape| !shape.fields.is_empty())
                .map(Shape::nodes)
                .sum();
            if !specialize::useful(self.program, original, copy, Budget::Constructions(nodes)) {
                let (id, key) = self.origins.remove(&copy).expect("a copy has an origin");
                self.copies.entry(id).or_default().insert(key, None);
            }
        }
        for (expr, copy, args) in self.redirects.drain(..) {
            if self.origins.contains_key(&copy) {
                let args = self.program.terms.store_atoms(args);
                self.program.write(expr, Expr::Call(copy, args));
            }
        }
    }

    fn site(
        &self,
        expr: ExprId,
        callee: FnId,
        args: &[Atom],
        known: &[Argument],
        in_copy: bool,
    ) -> Option<Site> {
        // In a copy, a known empty list may end a sequence the original built.
        let built = |atom: &Atom| match known[atom.0.index()] {
            Argument::Built(_) => true,
            Argument::Constant(_) => in_copy,
            Argument::Unknown => false,
        };
        if !args.iter().any(built) {
            return None;
        }
        let body = self.program.function(callee).body()?;
        let mut leaves = Vec::new();
        let mut key = Vec::new();
        let mut uses_built = false;
        for (param, &atom) in args.iter().enumerate() {
            // A known flag may decide which path reads a constructed argument.
            // Include it in the key, but don't make a copy for a flag alone.
            let shape = if !matches!(known[atom.0.index()], Argument::Unknown)
                && self.destructures(body, param)
            {
                let mut nodes = NODES;
                taken(self.program, known, atom, &mut nodes, &mut leaves)
            } else {
                leaves.push(atom);
                None
            };
            uses_built |= shape.is_some() && built(&atom);
            key.push(shape);
        }
        (uses_built && super::inline::cost(self.program, body) <= specialize::SMALL).then_some(
            Site {
                expr,
                callee,
                key,
                args: leaves,
            },
        )
    }

    fn destructures(&self, body: Body, param: usize) -> bool {
        super::walk::within(self.program, body).any(|expr| {
            matches!(self.program.expr(expr),
                Expr::Match(on, arms) if on.0.index() == param && arms.len() > 1)
        })
    }

    fn copy(&mut self, id: FnId, key: &Key) -> Option<FnId> {
        let copies = self.copies.entry(id).or_default();
        if let Some(&known) = copies.get(key) {
            return known;
        }
        if copies.len() >= COPIES {
            return None;
        }
        let copy = self.copied(id, key);
        self.copies.entry(id).or_default().insert(key.clone(), copy);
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
                Atom::at(taken - 1)
            };
            locals.push(local);
        }
        let result = copy::into(self.program, body, locals, &mut scope, None);
        let written = scope.close(self.program, result);
        self.program.replace_body(copy, written);
        Some(copy)
    }
}

fn constructor(program: &Program, argument: Argument) -> Option<(CtorId, &[Atom])> {
    match argument {
        Argument::Built(id) => {
            let Expr::Con(ctor, fields) = program.expr(id) else {
                unreachable!("built argument is a constructor");
            };
            Some((ctor, program.atoms(fields)))
        }
        Argument::Constant(value) => {
            let ctor = program.constant(value).constructor();
            let owner = program.ctor(ctor).owner;
            (program.fields(ctor).is_empty()
                && !matches!(
                    super::type_shape(program, owner),
                    super::TypeShape::Natural { .. }
                ))
            .then_some((ctor, &[]))
        }
        Argument::Unknown => None,
    }
}

fn taken(
    program: &Program,
    known: &[Argument],
    atom: Atom,
    nodes: &mut usize,
    leaves: &mut Vec<Atom>,
) -> Option<Shape> {
    let Some((ctor, fields)) = constructor(program, known[atom.0.index()]).filter(|_| *nodes > 0)
    else {
        leaves.push(atom);
        return None;
    };
    *nodes -= 1;
    let fields = fields
        .iter()
        .map(|&field| taken(program, known, field, nodes, leaves))
        .collect();
    Some(Shape { ctor, fields })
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
                Atom::at(*next - 1)
            }
        })
        .collect();
    scope.con(program, shape.ctor, fields)
}
