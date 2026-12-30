//! What waits in a task, and what is left to do after each wait.

use rustc_hash::FxHashMap as HashMap;

use super::{Routines, has_no_values};
use crate::ConstantView;
use crate::walk;
use crate::{Body, ConstId, CtorId, Expr, ExprId, FnId, Program, Range, TypeId};

/// Where a waiting expression is bound: the function, and its place in the
/// pool of bindings.
pub(super) type At = (FnId, usize);

/// What a value is given to: the callers of a function, or the rest of one from
/// where it binds a waiting expression. Two are one where a call in tail position
/// passes on what follows it.
#[derive(Default)]
pub(super) struct Classes(Vec<usize>);

impl Classes {
    pub(super) fn of(&self, mut at: usize) -> usize {
        while self.0[at] != at {
            at = self.0[at];
        }
        at
    }

    fn join(&mut self, one: usize, other: usize) {
        let (one, other) = (self.of(one), self.of(other));
        self.0[one.max(other)] = one.min(other);
    }

    fn add(&mut self) -> usize {
        self.0.push(self.0.len());
        self.0.len() - 1
    }
}

/// A place where a function waits before its end.
pub(super) struct Site {
    pub(super) function: FnId,
    /// What the function does after the wait.
    pub(super) rest: Body,
    /// The locals in scope there, the bound one last, and which of them are read and are
    /// no literals.
    pub(super) locals: Locals,
    pub(super) live: Vec<usize>,
    /// The node of what the rest returns.
    pub(super) outer: usize,
    /// The node of what this binds.
    pub(super) node: usize,
    /// What a pause bound here never returns in a task.
    pub(super) alone: Option<CtorId>,
}

#[derive(Clone, Default)]
pub(super) struct Locals {
    pub(super) types: Vec<TypeId>,
    /// Those that are literals, written again rather than kept.
    pub(super) literals: Vec<Option<ConstId>>,
}

impl Locals {
    fn unknown(types: Vec<TypeId>) -> Self {
        let literals = vec![None; types.len()];
        Self { types, literals }
    }

    /// The same with the fields of a constructor.
    fn with(&self, fields: &[TypeId]) -> Self {
        let mut all = self.clone();
        all.types.extend(fields);
        all.literals.resize(all.types.len(), None);
        all
    }

    fn bind(&mut self, program: &Program, expr: ExprId) {
        let ty = type_of(program, expr, &mut self.types);
        self.types.push(ty);
        self.literals.push(match program.expr(expr) {
            Expr::Static(value) => Some(value),
            _ => None,
        });
    }

    /// The locals that `rest` reads, but for the last and for literals.
    fn read_by(&self, program: &Program, rest: Body) -> Vec<usize> {
        let mut live: Vec<usize> = walk::within(program, rest)
            .flat_map(|id| walk::operands(program, id).collect::<Vec<_>>())
            .map(|atom| atom.0.index())
            .filter(|&at| at + 1 < self.types.len() && self.literals[at].is_none())
            .collect();
        live.sort_unstable();
        live.dedup();
        live
    }
}

/// What tasks run, and where that waits.
pub(super) struct Sites {
    /// The functions that wait in a task, those that start one first.
    pub(super) functions: Vec<FnId>,
    pub(super) all: HashMap<At, Site>,
    pub(super) classes: Classes,
}

/// A function, and the node of what an expression in it returns.
#[derive(Clone, Copy)]
struct Within {
    function: FnId,
    node: usize,
}

struct Search<'a> {
    program: &'a Program,
    routines: &'a Routines,
    found: Sites,
    unread: Vec<FnId>,
}

pub(super) fn find(program: &Program, routines: &Routines) -> Sites {
    let mut classes = Classes((0..program.functions().len()).collect());
    // What follows two requests is one type where their answers have one.
    for (at, (one, request)) in routines.requests.iter().enumerate() {
        let rest = Routines::rest_of(program, request);
        let same = |(_, other): &&(FnId, _)| Routines::rest_of(program, other) == rest;
        if let Some((other, _)) = routines.requests[..at].iter().find(same) {
            classes.join(one.index(), other.index());
        }
    }
    let mut search = Search {
        program,
        routines,
        found: Sites {
            functions: routines.starts.clone(),
            all: HashMap::default(),
            classes,
        },
        unread: routines.starts.clone(),
    };
    while let Some(function) = search.unread.pop() {
        let body = program.function(function).body().expect("a waiting body");
        let locals = Locals::unknown(program.params(function).to_vec());
        let node = function.index();
        search.body(Within { function, node }, body, locals);
    }
    search.found
}

impl Search<'_> {
    fn body(&mut self, within: Within, body: Body, mut locals: Locals) {
        let program = self.program;
        let bindings = body.bindings.range();
        for slot in bindings.clone() {
            let expr = program.terms.binding(slot);
            if !self.routines.may_pause(program, expr) {
                locals.bind(program, expr);
                continue;
            }
            let node = self.found.classes.add();
            self.expr(Within { node, ..within }, expr, &locals);
            let alone = self.alone(expr, &locals);
            locals.bind(program, expr);
            let rest = Body {
                bindings: Range::of(slot + 1, bindings.end - slot - 1),
                tail: body.tail,
            };
            let site = Site {
                function: within.function,
                rest,
                live: locals.read_by(program, rest),
                locals: locals.clone(),
                outer: within.node,
                node,
                alone,
            };
            let before = self.found.all.insert((within.function, slot), site);
            assert!(before.is_none(), "shared terms");
        }
        if self.routines.may_pause(program, body.tail) {
            self.expr(within, body.tail, &locals);
        }
    }

    /// What a pause returns outside a task alone, where that is a constructor by itself.
    fn alone(&self, expr: ExprId, locals: &Locals) -> Option<CtorId> {
        match self.program.expr(expr) {
            Expr::Call(callee, args) if Some(callee) == self.routines.pause => {
                let alone = locals.literals[self.program.atoms(args)[1].0.index()]?;
                match self.program.constant(alone).view() {
                    ConstantView::Constructor(alone) => Some(alone.constructor()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// An expression that waits, whose result is given to the node.
    fn expr(&mut self, within: Within, expr: ExprId, locals: &Locals) {
        let program = self.program;
        match program.expr(expr) {
            Expr::Call(callee, _) => {
                if !has_no_values(program, program.function(callee).result) {
                    self.found.classes.join(within.node, callee.index());
                }
                if self.routines.request(callee).is_none()
                    && !self.found.functions.contains(&callee)
                {
                    self.found.functions.push(callee);
                    self.unread.push(callee);
                }
            }
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    self.body(within, arm.body, locals.with(program.fields(arm.ctor)));
                }
            }
            _ => unreachable!("only a call or a match waits"),
        }
    }
}

/// The type of an expression whose locals have `types`.
fn type_of(program: &Program, expr: ExprId, types: &mut Vec<TypeId>) -> TypeId {
    match program.expr(expr) {
        Expr::Atom(atom) => types[atom.0.index()],
        Expr::Static(value) => program.constant(value).owner(),
        Expr::Con(ctor, _) => program.ctor(ctor).owner,
        Expr::Call(callee, _) => program.function(callee).result,
        Expr::Match(_, arms) => {
            let mut found = None;
            for arm in program.arms(arms) {
                let outer = types.len();
                types.extend(program.fields(arm.ctor));
                for &binding in program.bindings(arm.body.bindings) {
                    let ty = type_of(program, binding, types);
                    types.push(ty);
                }
                let ty = type_of(program, arm.body.tail, types);
                types.truncate(outer);
                if !has_no_values(program, ty) {
                    return ty;
                }
                found = Some(ty);
            }
            found.expect("a match with an arm")
        }
    }
}
