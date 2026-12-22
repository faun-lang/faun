//! Which constructors a program ever builds.
//!
//! Each family of a tagged number is a type of its own, and many hold only
//! one sign. An arm for a constructor nothing builds is never taken, and its
//! fields need no storage: left in, an unbounded natural there would make
//! every value of the type hold a claim.

use super::model::{CtorId, Expr, FnId, TypeId};
use super::program::Program;
use super::{Constant, ConstantView, TypeShape, type_shape};

/// Whether each constructor is built in reached code, by constructor. One
/// whose values can come from outside the program counts as built, and so
/// does each of a type nothing builds, so that a match keeps an arm.
pub(super) fn analyze(program: &Program) -> Vec<bool> {
    let mut found = Constructed {
        program,
        built: vec![false; program.ctors.len()],
        outside: vec![false; program.types().len()],
        holds_sum: holds_sum(program),
    };
    for &param in program.params(program.entry()) {
        found.outside(param);
    }
    let reached = super::sweep::reached(program, program.entry()).functions;
    for (at, _) in reached.iter().enumerate().filter(|&(_, &reached)| reached) {
        let function = program.function(FnId::at(at));
        match function.body() {
            Some(body) => found.body(body),
            None => found.outside(function.result),
        }
    }
    found.count_unbuilt_types();
    found.built
}

struct Constructed<'a> {
    program: &'a Program,
    built: Vec<bool>,
    outside: Vec<bool>,
    holds_sum: Vec<bool>,
}

impl Constructed<'_> {
    fn body(&mut self, body: super::Body) {
        let program = self.program;
        for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
            match program.expr(expr) {
                Expr::Con(ctor, _) => self.built[ctor.index()] = true,
                Expr::Static(value) => self.constant(program.constant(value)),
                Expr::Match(_, arms) => {
                    for arm in program.arms(arms) {
                        self.body(arm.body);
                    }
                }
                Expr::Atom(_) | Expr::Call(..) => {}
            }
        }
    }

    fn constant(&mut self, value: Constant<'_>) {
        if !self.holds_sum[value.owner().index()] {
            return;
        }
        match value.view() {
            ConstantView::Natural(_) => {}
            ConstantView::Constructor(constructor) => {
                self.built[constructor.constructor().index()] = true;
                for field in constructor.fields() {
                    self.constant(field);
                }
            }
            ConstantView::Spine(spine) => {
                for field in spine.elements().into_iter().flatten() {
                    self.constant(field);
                }
            }
        }
    }

    /// Only code that never runs matches on a type nothing builds, such as
    /// that of a field of a constructor nothing builds.
    fn count_unbuilt_types(&mut self) {
        let program = self.program;
        for ty in (0..program.types().len()).map(TypeId::at) {
            let ctors = program.type_(ty).constructors().range();
            if !self.built[ctors.clone()].contains(&true) {
                self.built[ctors].fill(true);
            }
        }
    }

    fn outside(&mut self, ty: TypeId) {
        if std::mem::replace(&mut self.outside[ty.index()], true) {
            return;
        }
        let program = self.program;
        for ctor in program.ctors(ty) {
            for &field in program.types_of(ctor.fields) {
                self.outside(field);
            }
        }
        for tag in 0..program.ctors(ty).len() {
            let tag = u32::try_from(tag).expect("a sane tag");
            self.built[program.ctor_at(ty, tag).index()] = true;
        }
    }
}

/// Which types are sums or have one within them.
fn holds_sum(program: &Program) -> Vec<bool> {
    let types = || (0..program.types().len()).map(TypeId::at);
    let mut holds: Vec<_> = types()
        .map(|ty| type_shape(program, ty) == TypeShape::Sum)
        .collect();
    loop {
        let mut grew = false;
        for ty in types() {
            if !holds[ty.index()]
                && program
                    .ctors(ty)
                    .iter()
                    .flat_map(|ctor| program.types_of(ctor.fields))
                    .any(|field| holds[field.index()])
            {
                holds[ty.index()] = true;
                grew = true;
            }
        }
        if !grew {
            return holds;
        }
    }
}

impl super::Facts {
    /// Whether anything builds `ctor`, where its type is a sum. Other
    /// shapes are told by their values' bounds.
    #[must_use]
    pub fn is_built(&self, ctor: CtorId) -> bool {
        self.built.get(ctor.index()).copied().unwrap_or(true)
    }
}
