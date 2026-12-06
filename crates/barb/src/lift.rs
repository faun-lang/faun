//! Closed work, lifted out to a constant.
//!
//! A call whose arguments are all known where it is written, built from
//! literals and from other such calls, takes nothing from the definition it
//! is written in: `Regex.compile("err.*")` inside the definition a walk
//! calls for each line answers the same every time, and is worked out again
//! every time. Such a closed chain, where it does some work and something
//! open reads it, is lifted here into a definition taking nothing, and the
//! binding becomes a call of it. That definition is a constant, so the
//! constants stage after this one settles it as it settles any other:
//! folded where the budget allows, left where it runs once, and otherwise
//! worked out once in the entry and handed down
//! ([`once`](super::once)).
//!
//! Two chains copied alike are one constant, so the same pattern named in
//! two places is compiled once.
//!
//! A chain may be closed only once a helper is handed what it is called
//! with: `find("err.*", line)`, where `find(pattern, text)` compiles its
//! pattern, holds nothing closed in `find` itself. So a call handing a
//! helper some closed arguments goes to a copy of the helper with those
//! worked out in its body, where its chains are closed and lifted, kept
//! only where something it lifts reads them. A copy is made once for each
//! helper and arguments copied alike, follows helpers of helpers a few
//! deep, and is never made of a definition reaching itself, which the
//! specializer copies for the values its callers hold; and there are at
//! most so many tries in a program, so compiling stays quick.
//!
//! Only definitions that may run more than once are looked in: in one made
//! at most once, a closed chain runs at most once already. A field a match
//! takes apart is taken to be open, though the match may be on a closed
//! value, and a match is never lifted itself; its scrutinee may be.

use super::program::FunctionBody;
use std::collections::HashMap;

use super::copy::{self, Scope};
use super::{Atom, Body, Expr, ExprId, FnId, Local, Program, TypeId};

/// How many copies of helpers, kept or not, a program may try.
const TRIES: usize = 64;

/// How many helpers deep a copy follows closed arguments.
const DEPTH: usize = 3;

/// Lift every closed chain that does work, in every definition the entry
/// reaches that may run more than once, into a constant of its own.
pub(super) fn lift(program: &mut Program) {
    let entry = program.entry();
    let reached = super::sweep::reached(program, entry).functions;
    let once = super::once::find_single_calls(program, entry, &reached);
    let recognised = program.recognised().clone();
    let mut lifter = Lifter {
        pure: super::calls::pure(program, &recognised),
        recursive: super::calls::recursive(program),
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
        // A constant is settled whole by the stage after this one.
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

/// What lifting knows of the program, and what it has made so far.
struct Lifter {
    pure: Vec<bool>,
    recursive: Vec<bool>,
    recognized: Vec<bool>,
    entry: FnId,
    /// Each constant made, by the shape of its body.
    lifted: HashMap<Vec<usize>, FnId>,
    /// Each copy of a helper tried, by the helper and the shapes of the
    /// closed arguments worked out in it, and the copy where it was kept.
    copies: HashMap<(FnId, Vec<Vec<usize>>), Option<FnId>>,
    /// Whether a closed argument at each of these places of a helper would
    /// have something lifted read it, asked without copying anything.
    would: HashMap<(FnId, Vec<usize>), bool>,
    tries: usize,
}

impl Lifter {
    /// `id`'s body with each closed chain in it a call of its constant, and
    /// each call handing a helper closed arguments a call of a copy where
    /// that lifts something; nothing where neither is so. Where `fresh` is
    /// given, nothing too unless something lifted or copied reads one of
    /// those levels, the arguments a copy works out.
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
                Expr::Call(*constant, program.terms.store_atoms(std::iter::empty()))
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
        let locals = (0..params).map(|at| Atom(Local::at(at))).collect();
        Some(copy::body(program, body, locals, params, Some(&mut edit)))
    }

    /// The roots and closing calls of `id`'s body, its parameters at
    /// `given` taken to be closed and the rest open.
    fn analyzed(
        &self,
        program: &Program,
        id: FnId,
        given: &[usize],
    ) -> Option<(Vec<Root>, Vec<Closing>)> {
        let body = program.function(id).body()?;
        let params = program.params(id).len();
        let mut analysis = Analysis {
            pure: &self.pure,
            levels: (0..params)
                .map(|at| {
                    if given.contains(&at) {
                        Level::Given
                    } else {
                        Level::Open
                    }
                })
                .collect(),
            roots: Vec::new(),
            calls: Vec::new(),
        };
        analysis.body(program, body);
        Some((analysis.roots, analysis.calls))
    }

    /// What to write in place of each root and each call handing a helper
    /// closed arguments; nothing where there is nothing, or where nothing
    /// lifted or copied reads a level of `fresh`.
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

    /// The constant `root` is, made where no chain copied alike has one.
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

    /// A copy of the helper `call` calls with its closed arguments worked
    /// out in it, where that lifts something reading them, made once for
    /// each helper and arguments alike.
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

    /// Whether closed arguments at `places` of `callee` would have
    /// something lifted read them, in it or in a helper it hands them to:
    /// its body read once with those parameters given, nothing copied.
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

    /// `callee` copied with each of `closed`'s parameters worked out first
    /// in its body, where lifting in the copy reads them.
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
        let mut locals = vec![Atom(Local::at(0)); params.len()];
        for (place, &at) in open.iter().enumerate() {
            locals[at] = Atom(Local::at(place));
        }
        for &(param, body) in closed {
            locals[param] = copy::into(program, body, Vec::new(), &mut scope, None);
        }
        let fresh = open.len()..scope.level;
        let body = program
            .function(callee)
            .body()
            .expect("a helper copied has a body");
        let result = copy::into(program, body, locals, &mut scope, None);
        let whole = copy::close(program, scope, result);
        program.replace_body(copy, whole);
        let lifted = self.function(program, copy, Some(&fresh), depth + 1)?;
        program.replace_body(copy, lifted);
        Some(copy)
    }
}

/// What an edit writes where an expression was.
enum Edit {
    /// A call of the constant a closed chain became.
    Constant(FnId),
    /// A call of a helper's copy, handed the arguments at these places.
    Copy(FnId, Vec<usize>),
}

/// An open call handing its callee some closed arguments: the call, the
/// arguments, and for each closed one its place and its chain.
struct Closing {
    expr: ExprId,
    callee: FnId,
    args: super::Range,
    closed: Vec<Argument>,
}

/// A closed argument: its place, its chain, and whether it reads a given
/// parameter.
struct Argument {
    place: usize,
    chain: Vec<(usize, ExprId)>,
    given: bool,
}

/// What a local is: open, or closed, bound by the expression given, and
/// whether working it out does any work.
#[derive(Clone, Copy, Debug)]
enum Level {
    Open,
    /// A parameter taken to be closed, asking what lifting would do were
    /// it handed a closed argument there.
    Given,
    /// `given` where it reads a given parameter, however far back.
    Closed {
        expr: ExprId,
        work: bool,
        given: bool,
    },
}

struct Analysis<'a> {
    pure: &'a [bool],
    /// Each local so far, by level, of the body being read.
    levels: Vec<Level>,
    /// The closed locals that do work and something open reads.
    roots: Vec<Root>,
    /// The open calls handing their callee closed arguments.
    calls: Vec<Closing>,
}

/// A closed local to lift: the expression binding it, and those binding
/// what it reads, however far back, each with its level, in order.
struct Root {
    expr: ExprId,
    chain: Vec<(usize, ExprId)>,
    /// Whether it reads a given parameter.
    given: bool,
}

impl Analysis<'_> {
    fn expr_of(&self, level: usize) -> ExprId {
        match self.levels[level] {
            Level::Closed { expr, .. } => expr,
            Level::Open | Level::Given => unreachable!("a chain is of closed bindings"),
        }
    }

    /// Whether every one of `atoms` is closed, noting whether any does
    /// work or reads a given parameter.
    fn all_closed(&self, atoms: &[Atom], work: &mut bool, given: &mut bool) -> bool {
        atoms.iter().all(|atom| match self.levels[atom.0.index()] {
            Level::Open => false,
            Level::Given => {
                *given = true;
                true
            }
            Level::Closed {
                work: inner,
                given: reads,
                ..
            } => {
                *work |= inner;
                *given |= reads;
                true
            }
        })
    }

    /// Whether `level` is a given parameter or reads one.
    fn given(&self, level: usize) -> bool {
        match self.levels[level] {
            Level::Given => true,
            Level::Closed { given, .. } => given,
            Level::Open => false,
        }
    }

    /// The chain binding `level`, as the levels now stand.
    fn chain_of(&self, program: &Program, level: usize) -> Vec<(usize, ExprId)> {
        self.root(program, level).chain
    }

    /// `level` as a root, with what it reads, as the levels now stand.
    fn root(&self, program: &Program, level: usize) -> Root {
        let mut needed = vec![false; level + 1];
        needed[level] = true;
        for at in (0..=level).rev() {
            if needed[at] && !matches!(self.levels[at], Level::Given) {
                for atom in super::walk::operands(program, self.expr_of(at)) {
                    needed[atom.0.index()] = true;
                }
            }
        }
        let chain = (0..=level)
            .filter(|&at| needed[at] && !matches!(self.levels[at], Level::Given))
            .map(|at| (at, self.expr_of(at)))
            .collect();
        Root {
            expr: self.expr_of(level),
            chain,
            given: self.given(level),
        }
    }

    /// Read `body`, its levels following those already held, and leave
    /// them held: a body's own bindings are what a caller numbers next.
    fn body(&mut self, program: &Program, body: Body) {
        for &binding in program.bindings(body.bindings) {
            let level = self.binding(program, binding);
            self.levels.push(level);
        }
        self.reads(program, body.tail, false);
        if let Expr::Match(..) = program.expr(body.tail) {
            self.arms(program, body.tail);
        }
    }

    /// What binding `id` makes, having noted the closed locals an open one
    /// reads as roots.
    fn binding(&mut self, program: &Program, id: ExprId) -> Level {
        let level = self.closed(program, id);
        self.reads(program, id, matches!(level, Level::Closed { .. }));
        if let Expr::Match(..) = program.expr(id) {
            self.arms(program, id);
        }
        level
    }

    /// Read each arm of the match `id`, its fields open.
    fn arms(&mut self, program: &Program, id: ExprId) {
        let Expr::Match(_, arms) = program.expr(id) else {
            return;
        };
        let depth = self.levels.len();
        for arm in program.arms(arms).to_vec() {
            let fields = program.fields(arm.ctor).len();
            self.levels.extend((0..fields).map(|_| Level::Open));
            self.body(program, arm.body);
            self.levels.truncate(depth);
        }
    }

    /// Whether `id`, read where the levels held are in scope, is closed.
    fn closed(&self, program: &Program, id: ExprId) -> Level {
        let mut work = false;
        let mut given = false;
        let mut all = |atoms: &[Atom], work: &mut bool| self.all_closed(atoms, work, &mut given);
        let closed = match program.expr(id) {
            Expr::Static(_) => true,
            Expr::Con(_, fields) => all(program.atoms(fields), &mut work),
            Expr::Call(callee, args) => {
                // A constant is settled where it is; a chain calling one
                // goes with it.
                work = !program.params(callee).is_empty();
                self.pure[callee.index()]
                    && !matches!(
                        super::type_shape(program, program.function(callee).result),
                        super::TypeShape::Uninhabited
                    )
                    && all(program.atoms(args), &mut work)
            }
            Expr::Atom(_) | Expr::Match(..) => false,
        };
        if closed {
            Level::Closed {
                expr: id,
                work,
                given,
            }
        } else {
            Level::Open
        }
    }

    /// Note the call `id` as closing where it hands `callee` any closed
    /// arguments.
    fn closing(&mut self, program: &Program, id: ExprId, callee: FnId, args: super::Range) {
        let closed: Vec<_> = program
            .atoms(args)
            .iter()
            .enumerate()
            .filter(|(_, atom)| !matches!(self.levels[atom.0.index()], Level::Open))
            .map(|(at, atom)| {
                let level = atom.0.index();
                let chain = if matches!(self.levels[level], Level::Given) {
                    Vec::new()
                } else {
                    self.chain_of(program, level)
                };
                Argument {
                    place: at,
                    chain,
                    given: self.given(level),
                }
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

    /// Note as roots the closed locals that do work and `id` reads, unless
    /// `id` is closed itself, when what it reads goes with it.
    fn reads(&mut self, program: &Program, id: ExprId, closed: bool) {
        if closed {
            return;
        }
        if let Expr::Call(callee, args) = program.expr(id) {
            self.closing(program, id, callee, args);
        }
        for atom in super::walk::operands(program, id) {
            let level = atom.0.index();
            if let Level::Closed {
                work: true, expr, ..
            } = self.levels[level]
                && structured(program, result_type(program, expr))
                && !self.roots.iter().any(|root| root.expr == expr)
            {
                let root = self.root(program, level);
                self.roots.push(root);
            }
        }
    }
}

/// The type a closed binding, a call or a construction, answers.
fn result_type(program: &Program, expr: ExprId) -> TypeId {
    match program.expr(expr) {
        Expr::Call(callee, _) => program.function(callee).result,
        Expr::Con(ctor, _) => program.ctor(ctor).owner,
        Expr::Static(value) => program.constant(value).owner(),
        Expr::Atom(_) | Expr::Match(..) => unreachable!("a closed binding is no atom or match"),
    }
}

/// Whether a value of `ty` is a structure worth working out once: not a
/// number, a flag or a word, which simplifying folds where it is written,
/// and not a list, which fusion would rather walk where it is read than
/// have built.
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

/// The body of the constant `root` is, every closed local it reads copied
/// before it, and the type it answers.
fn chain(program: &mut Program, root: &Root) -> (Body, TypeId) {
    (
        chain_body(program, &root.chain),
        result_type(program, root.expr),
    )
}

/// A chain of closed bindings as a body of its own, answering its last.
fn chain_body(program: &mut Program, chain: &[(usize, ExprId)]) -> Body {
    let last = chain.last().map_or(0, |&(level, _)| level);
    let mut scope = Scope::at(0);
    let mut locals = vec![Atom(Local::at(0)); last + 1];
    for &(level, expr) in chain {
        locals[level] = copy::expr(program, expr, &locals, &mut scope, None);
    }
    copy::close(program, scope, locals[last])
}

/// A body written out as numbers, alike where two bodies are copied alike.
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
