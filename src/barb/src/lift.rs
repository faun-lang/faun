//! Moves computations that don't depend on parameters into shared constants, so
//! that they aren't repeated in each call.
//!
//! If a helper is called with such arguments, it is copied for them, but only
//! if the copy contains a computation worth moving. Budgets limit the compile
//! time. The constants pass then decides how to evaluate the new definitions.

pub(super) mod invariant;
mod lookup;
pub(super) mod periodic;

use super::partial::{self, Level};
use super::program::FunctionBody;
use super::pure::Pure;
use std::collections::HashMap;

use super::{Atom, Body, Expr, ExprId, FnId, Program, TypeId};
use super::{Scope, copy};

const TRIES: usize = 64;

const DEPTH: usize = 3;

pub(super) fn lift(program: &mut Program) {
    periodic::lift(program);
    let entry = program.entry();
    let graph = program.graph();
    let reached = graph.reached(entry);
    let once = graph.run_once(entry);
    let recognised = program.recognised();
    let pure = Pure::of(program);
    let recursive = graph.recursive();
    let mut lifter = Lifter {
        pure,
        recursive,
        recognized: (0..reached.len())
            .map(|at| recognised.is_recognised(FnId::at(at)))
            .collect(),
        entry,
        lifted: HashMap::new(),
        copies: HashMap::new(),
        would: HashMap::new(),
        tries: TRIES,
    };
    let mut bodies = Vec::new();
    for at in 0..reached.len() {
        let id = FnId::at(at);
        // A definition without parameters is a constant already, which the
        // constants pass handles.
        if id == entry
            || !reached[at]
            || once[at]
            || lifter.recognized[at]
            || program.params(id).is_empty()
        {
            continue;
        }
        if let Some(body) = lifter.function(program, id, None, 0) {
            bodies.push(FunctionBody::new(id, body));
        }
    }
    if !bodies.is_empty() {
        program.replace_bodies(bodies);
    }
}

struct Lifter {
    pure: Pure,
    recursive: Vec<bool>,
    recognized: Vec<bool>,
    entry: FnId,
    lifted: HashMap<Vec<usize>, FnId>,
    copies: HashMap<(FnId, Vec<Vec<usize>>), Option<FnId>>,
    would: HashMap<(FnId, Vec<usize>), bool>,
    tries: usize,
}

impl Lifter {
    /// Moves the closed computations of `id` into constants. A copy of a helper
    /// is only kept if it has such a computation.
    fn function(
        &mut self,
        program: &mut Program,
        id: FnId,
        fresh: Option<&std::ops::Range<usize>>,
        depth: usize,
    ) -> Option<Body> {
        let (roots, calls) = self.analyzed(program, id, &[])?;
        let edits = self.edits(program, id, &roots, &calls, fresh, depth)?;
        let mut edit = |program: &mut Program, _: &mut Scope, original: ExprId, expr: Expr| match (
            edits.get(&original),
            expr,
        ) {
            (Some(Edit::Constant(constant)), _) => {
                Expr::Call(*constant, program.terms.store_atoms([]))
            }
            (Some(Edit::Copy(copy, kept)), Expr::Call(_, args)) => {
                let atoms = program.atoms(args).to_vec();
                let kept = kept.iter().map(|&at| atoms[at]);
                Expr::Call(*copy, program.terms.store_atoms(kept))
            }
            (_, expr) => expr,
        };
        let params = program.params(id).len();
        let body = program.function(id).body()?;
        let locals = (0..params).map(Atom::at).collect();
        Some(copy::body(program, body, locals, params, Some(&mut edit)))
    }

    fn analyzed(
        &self,
        program: &Program,
        id: FnId,
        given: &[usize],
    ) -> Option<(Vec<Root>, Vec<Closing>)> {
        let body = program.function(id).body()?;
        let params = program.params(id).len();
        let mut analysis = Analysis::new(&self.pure, params, |at| given.contains(&at));
        analysis.body(program, body);
        Some((analysis.roots, analysis.calls))
    }

    fn edits(
        &mut self,
        program: &mut Program,
        id: FnId,
        roots: &[Root],
        calls: &[Closing],
        fresh: Option<&std::ops::Range<usize>>,
        depth: usize,
    ) -> Option<HashMap<ExprId, Edit>> {
        let touches = |chain: &[(usize, ExprId)]| {
            fresh.is_none_or(|fresh| chain.iter().any(|(level, _)| fresh.contains(level)))
        };
        let mut edits: HashMap<ExprId, Edit> = HashMap::new();
        let mut productive = false;
        for root in roots {
            productive |= touches(&root.chain);
            let constant = self.constant(program, id, root);
            edits.insert(root.expr, Edit::Constant(constant));
        }
        if depth < DEPTH {
            for call in calls {
                if let Some(copy) = self.copy(program, call, depth) {
                    productive |= call.closed.iter().any(|argument| touches(&argument.chain));
                    let kept = (0..program.atoms(call.args).len())
                        .filter(|at| !call.closed.iter().any(|argument| argument.place == *at))
                        .collect();
                    edits.insert(call.expr, Edit::Copy(copy, kept));
                }
            }
        }
        (productive && !edits.is_empty()).then_some(edits)
    }

    fn constant(&mut self, program: &mut Program, id: FnId, root: &Root) -> FnId {
        let (body, result) = chain(program, root);
        let key = shape(program, body);
        *self.lifted.entry(key).or_insert_with(|| {
            let name = format!("{}.closed", program.name(program.function(id).name));
            let constant = program.declare(&name, &[], result);
            program.replace_body(constant, body);
            constant
        })
    }

    fn copy(&mut self, program: &mut Program, call: &Closing, depth: usize) -> Option<FnId> {
        let places: Vec<usize> = call.closed.iter().map(|argument| argument.place).collect();
        if !self.would_lift(program, call.callee, places, depth) {
            return None;
        }
        let bodies: Vec<(usize, Body)> = call
            .closed
            .iter()
            .map(|argument| (argument.place, chain_body(program, &argument.chain)))
            .collect();
        let shapes = bodies
            .iter()
            .map(|&(place, body)| {
                let mut shape = shape(program, body);
                shape.push(place);
                shape
            })
            .collect();
        let key = (call.callee, shapes);
        if let Some(&known) = self.copies.get(&key) {
            return known;
        }
        if self.tries == 0 {
            return None;
        }
        self.tries -= 1;
        let copy = self.specialized(program, call.callee, &bodies, depth);
        self.copies.insert(key, copy);
        copy
    }

    fn would_lift(
        &mut self,
        program: &Program,
        callee: FnId,
        places: Vec<usize>,
        depth: usize,
    ) -> bool {
        if depth >= DEPTH
            || callee == self.entry
            || self.recursive[callee.index()]
            || self.recognized[callee.index()]
        {
            return false;
        }
        let key = (callee, places);
        if let Some(&known) = self.would.get(&key) {
            return known;
        }
        let Some((roots, calls)) = self.analyzed(program, callee, &key.1) else {
            return false;
        };
        let would = roots.iter().any(|root| root.given)
            || calls.into_iter().any(|call| {
                let given: Vec<usize> = call
                    .closed
                    .iter()
                    .filter(|argument| argument.given)
                    .map(|argument| argument.place)
                    .collect();
                !given.is_empty() && self.would_lift(program, call.callee, given, depth + 1)
            });
        self.would.insert(key, would);
        would
    }

    fn specialized(
        &mut self,
        program: &mut Program,
        callee: FnId,
        closed: &[(usize, Body)],
        depth: usize,
    ) -> Option<FnId> {
        let params = program.params(callee).to_vec();
        let open: Vec<usize> = (0..params.len())
            .filter(|at| !closed.iter().any(|(param, _)| param == at))
            .collect();
        let types: Vec<TypeId> = open.iter().map(|&at| params[at]).collect();
        let name = format!("{}.with", program.name(program.function(callee).name));
        let result = program.function(callee).result;
        let copy = program.declare(&name, &types, result);
        let mut scope = Scope::at(open.len());
        let mut locals = vec![Atom::at(0); params.len()];
        for (place, &at) in open.iter().enumerate() {
            locals[at] = Atom::at(place);
        }
        for &(param, body) in closed {
            locals[param] = copy::into(program, body, Vec::new(), &mut scope, None);
        }
        let fresh = open.len()..scope.level();
        let body = program
            .function(callee)
            .body()
            .expect("a helper copied has a body");
        let result = copy::into(program, body, locals, &mut scope, None);
        let whole = scope.close(program, result);
        program.replace_body(copy, whole);
        let lifted = self.function(program, copy, Some(&fresh), depth + 1)?;
        program.replace_body(copy, lifted);
        Some(copy)
    }
}

enum Edit {
    Constant(FnId),
    Copy(FnId, Vec<usize>),
}

struct Closing {
    expr: ExprId,
    callee: FnId,
    args: super::Range,
    closed: Vec<Argument>,
}

struct Argument {
    place: usize,
    chain: Vec<(usize, ExprId)>,
    given: bool,
}

struct Analysis<'a> {
    pure: &'a Pure,
    levels: Vec<Level>,
    roots: Vec<Root>,
    calls: Vec<Closing>,
}

struct Root {
    expr: ExprId,
    chain: Vec<(usize, ExprId)>,
    given: bool,
}

impl<'a> Analysis<'a> {
    fn new(pure: &'a Pure, count: usize, given: impl Fn(usize) -> bool) -> Self {
        Self {
            pure,
            levels: Level::parameters(count, given),
            roots: Vec::new(),
            calls: Vec::new(),
        }
    }

    fn chain(&self, program: &Program, level: usize) -> Vec<(usize, ExprId)> {
        if matches!(self.levels[level], Level::Given) {
            return Vec::new();
        }
        let mut needed = vec![false; level + 1];
        needed[level] = true;
        let mut chain = Vec::new();
        for at in (0..=level).rev() {
            if needed[at]
                && let Level::Closed { expr, .. } = self.levels[at]
            {
                chain.push((at, expr));
                for atom in super::walk::operands(program, expr) {
                    needed[atom.0.index()] = true;
                }
            }
        }
        chain.reverse();
        chain
    }

    fn body(&mut self, program: &Program, body: Body) {
        let base = self.levels.len();
        for (at, id) in program.expressions(body).enumerate() {
            // Only straight-line bindings can be copied into a constant.
            let expr = program.expr(id);
            if at < body.bindings.len() && !matches!(expr, Expr::Atom(_) | Expr::Match(..)) {
                let value = partial::closed(program, self.pure, id, &mut self.levels);
                if matches!(value, Level::Closed { .. }) {
                    self.levels.push(value);
                    continue;
                }
            }
            self.reads(program, id);
            if let Expr::Match(_, arms) = expr {
                for arm in program.arms(arms) {
                    self.levels
                        .resize(base + at + program.fields(arm.ctor).len(), Level::Open);
                    self.body(program, arm.body);
                    self.levels.truncate(base + at);
                }
            }
            self.levels.push(Level::Open);
        }
    }

    fn closing(&mut self, program: &Program, id: ExprId, callee: FnId, args: super::Range) {
        let closed: Vec<_> = program
            .atoms(args)
            .iter()
            .enumerate()
            .filter_map(|(place, atom)| {
                let level = atom.0.index();
                let given = match self.levels[level] {
                    Level::Open => return None,
                    Level::Given => true,
                    Level::Closed { given, .. } => given,
                };
                Some(Argument {
                    place,
                    chain: self.chain(program, level),
                    given,
                })
            })
            .collect();
        if !closed.is_empty() {
            self.calls.push(Closing {
                expr: id,
                callee,
                args,
                closed,
            });
        }
    }

    fn reads(&mut self, program: &Program, id: ExprId) {
        if let Expr::Call(callee, args) = program.expr(id) {
            self.closing(program, id, callee, args);
        }
        for atom in super::walk::operands(program, id) {
            let level = atom.0.index();
            if let Level::Closed {
                work: true,
                expr,
                given,
            } = self.levels[level]
                && structured(program, result_type(program, expr))
                && !self.roots.iter().any(|root| root.expr == expr)
            {
                self.roots.push(Root {
                    expr,
                    chain: self.chain(program, level),
                    given,
                });
            }
        }
    }
}

fn result_type(program: &Program, expr: ExprId) -> TypeId {
    match program.expr(expr) {
        Expr::Call(callee, _) => program.function(callee).result,
        Expr::Con(ctor, _) => program.ctor(ctor).owner,
        Expr::Static(value) => program.constant(value).owner(),
        Expr::Atom(_) | Expr::Match(..) => unreachable!("a closed binding is no atom or match"),
    }
}

/// Leave scalars to folding and lists to fusion.
fn structured(program: &Program, ty: TypeId) -> bool {
    match super::type_shape(program, ty) {
        super::TypeShape::Wrapper { field, .. } => structured(program, field),
        super::TypeShape::Product { .. } | super::TypeShape::Sum => true,
        super::TypeShape::Uninhabited
        | super::TypeShape::Unit { .. }
        | super::TypeShape::Natural { .. }
        | super::TypeShape::Sequence { .. }
        | super::TypeShape::Spine { .. }
        | super::TypeShape::Enumeration => false,
    }
}

fn chain(program: &mut Program, root: &Root) -> (Body, TypeId) {
    (
        chain_body(program, &root.chain),
        result_type(program, root.expr),
    )
}

fn chain_body(program: &mut Program, chain: &[(usize, ExprId)]) -> Body {
    let last = chain.last().map_or(0, |&(level, _)| level);
    let mut scope = Scope::at(0);
    let mut locals = vec![Atom::at(0); last + 1];
    for &(level, expr) in chain {
        locals[level] = copy::expr(program, expr, &locals, &mut scope, None);
    }
    scope.close(program, locals[last])
}

/// Returns a key that is equal for bodies with the same structure, so that they
/// share a constant.
fn shape(program: &Program, body: Body) -> Vec<usize> {
    let mut out = Vec::new();
    for id in super::walk::within(program, body) {
        match program.expr(id) {
            Expr::Atom(atom) => out.extend([0, atom.0.index()]),
            Expr::Static(value) => out.extend([1, value.index()]),
            Expr::Con(ctor, fields) => {
                out.extend([2, ctor.index()]);
                out.extend(program.atoms(fields).iter().map(|a| a.0.index()));
            }
            Expr::Call(callee, args) => {
                out.extend([3, callee.index()]);
                out.extend(program.atoms(args).iter().map(|a| a.0.index()));
            }
            Expr::Match(on, arms) => {
                out.extend([4, on.0.index()]);
                out.extend(program.arms(arms).iter().map(|arm| arm.ctor.index()));
            }
        }
        out.push(usize::MAX);
    }
    out
}
