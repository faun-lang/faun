//! Finds every place where a program stores a list, and bounds the length of
//! each.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    Atom, Body, Bounds, Constant, ConstantView, CtorId, Expr, ExprId, Facts, FnId, Program,
    SequenceOperation, TypeId, TypeShape,
};
use num_traits::ToPrimitive as _;

use super::peeled;

use crate::flow::reachable;

/// The first store to each field that holds a list.
#[derive(Debug, Default)]
pub struct Stores {
    /// Fields a constant fills.
    pub constants: BTreeMap<(CtorId, usize), Site>,
    pub positions: BTreeMap<(CtorId, usize), StoredBounds>,
}

#[derive(Debug)]
pub struct StoredBounds {
    pub bounds: Bounds,
    /// The store that set the upper bound.
    pub site: Site,
}

/// The function and line of a store.
#[derive(Clone, Debug)]
pub struct Site {
    pub function: String,
    pub location: Option<String>,
}

/// Trace list lengths through reachable calls to stored fields.
#[must_use]
pub fn stores(program: &Program, facts: &Facts) -> Stores {
    let mut flow = Flow {
        program,
        facts,
        list_fields: BTreeMap::new(),
        stores: Stores::default(),
    };
    for id in program.function_ids() {
        if facts.is_called(id) || program.entry() == id {
            flow.function(id);
        }
    }
    flow.stores
}

#[derive(Clone, Copy)]
struct At {
    function: FnId,
    expression: Option<ExprId>,
}

struct Flow<'a> {
    program: &'a Program,
    facts: &'a Facts,
    list_fields: BTreeMap<TypeId, bool>,
    stores: Stores,
}

impl Flow<'_> {
    fn function(&mut self, id: FnId) {
        let function = self.program.function(id);
        if self.facts.sequence_operation(id).is_some() {
            return;
        }
        let Some(body) = function.body() else { return };
        let params = self.program.params(id);
        if id == self.program.entry() {
            let at = At {
                function: id,
                expression: None,
            };
            for &ty in params {
                self.unknown(ty, at, &mut BTreeSet::new());
            }
        }
        let known = self.facts.parameter_bounds(id);
        let mut locals = (0..params.len())
            .map(|at| known.get(at).copied().unwrap_or(Bounds::ANY))
            .collect();
        self.body(id, body, &mut locals);
    }

    fn body(&mut self, id: FnId, body: Body, locals: &mut Vec<Bounds>) {
        let base = locals.len();
        for &expr in self.program.bindings(body.bindings) {
            let bounds = self.expression(id, expr, locals);
            locals.push(bounds);
        }
        self.expression(id, body.tail, locals);
        locals.truncate(base);
    }

    fn expression(&mut self, function: FnId, id: ExprId, locals: &mut Vec<Bounds>) -> Bounds {
        let at = At {
            function,
            expression: Some(id),
        };
        let bounds = self.facts.expression_bounds(id);
        match self.program.expr(id) {
            Expr::Atom(atom) => return locals[atom.0.index()].and(bounds),
            Expr::Static(constant) => return self.constant(self.program.constant(constant), at),
            Expr::Con(ctor, args) => {
                let fields = self.arguments(id, args, locals);
                for (field, bounds) in fields.into_iter().enumerate() {
                    self.store(ctor, field, bounds, at);
                }
            }
            Expr::Call(callee, args) => {
                let args = self.arguments(id, args, locals);
                self.call(callee, &args, at);
            }
            Expr::Match(atom, arms) => {
                let base = locals.len();
                for arm in reachable(self.program, arms, locals[atom.0.index()]) {
                    for field in 0..self.program.fields(arm.ctor).len() {
                        locals.push(self.facts.field_bounds(self.program, arm.ctor, field));
                    }
                    self.body(function, arm.body, locals);
                    locals.truncate(base);
                }
            }
        }
        bounds
    }

    fn arguments(&self, id: ExprId, args: crate::Range, locals: &[Bounds]) -> Vec<Bounds> {
        let known = self.facts.argument_bounds(id);
        self.program
            .atoms(args)
            .iter()
            .enumerate()
            .map(|(at, &Atom(local))| {
                let bounds = locals[local.index()];
                known.get(at).map_or(bounds, |&known| bounds.and(known))
            })
            .collect()
    }

    fn call(&mut self, id: FnId, args: &[Bounds], at: At) {
        let function = self.program.function(id);
        let item = match self.facts.sequence_operation(id) {
            Some(SequenceOperation::Append) => args[1],
            Some(SequenceOperation::Replace) => args[2],
            Some(_) => return,
            None => {
                if function.body().is_none() {
                    self.unknown(function.result, at, &mut BTreeSet::new());
                }
                return;
            }
        };
        if let TypeShape::Sequence {
            push, recursive, ..
        } = crate::type_shape(self.program, function.result)
        {
            self.store(push, 1 - recursive, item, at);
        }
    }

    fn store(&mut self, ctor: CtorId, field: usize, bounds: Bounds, at: At) {
        if bounds.is_nothing()
            || !is_stored(self.program, ctor, field)
            || !is_list(self.program, self.program.fields(ctor)[field])
        {
            return;
        }
        self.stores
            .positions
            .entry((ctor, field))
            .and_modify(|stored| {
                let high = stored.bounds.high;
                stored.bounds = stored.bounds.or(bounds);
                if stored.bounds.high != high {
                    stored.site = Site::new(self.program, at);
                }
            })
            .or_insert_with(|| StoredBounds {
                bounds,
                site: Site::new(self.program, at),
            });
    }

    fn constant(&mut self, constant: Constant<'_>, at: At) -> Bounds {
        let ty = constant.owner();
        if !is_list(self.program, ty) {
            self.constant_fields(constant, at);
            return Bounds::ANY;
        }
        let bare = crate::single_field_constant(self.program, constant);
        self.constant_fields(bare, at);
        let ConstantView::Spine(spine) = bare.view() else {
            return Bounds::ANY;
        };
        spine.length().to_u64().map_or(Bounds::ANY, |size| Bounds {
            low: size,
            high: Some(size),
        })
    }

    fn constant_fields(&mut self, value: Constant<'_>, at: At) {
        let holds_list = *self.list_fields.entry(value.owner()).or_insert_with(|| {
            contains_list_field(self.program, value.owner(), &mut BTreeSet::new())
        });
        if !holds_list {
            return;
        }
        match value.view() {
            ConstantView::Constructor(con) => {
                let fields = con.fields();
                self.constant_row(con.constructor(), fields.into_iter().enumerate(), at);
            }
            ConstantView::Spine(spine) => {
                let (TypeShape::Sequence {
                    push, recursive, ..
                }
                | TypeShape::Spine {
                    push, recursive, ..
                }) = crate::type_shape(self.program, value.owner())
                else {
                    return;
                };
                for fields in spine.elements() {
                    let fields = fields
                        .into_iter()
                        .enumerate()
                        .map(|(at, field)| (at + usize::from(at >= recursive), field));
                    self.constant_row(push, fields, at);
                }
            }
            ConstantView::Natural(_) => {}
        }
    }

    fn constant_row<'b>(
        &mut self,
        ctor: CtorId,
        fields: impl Iterator<Item = (usize, Constant<'b>)>,
        at: At,
    ) {
        for (field, value) in fields {
            if is_stored(self.program, ctor, field) {
                self.stores
                    .constants
                    .entry((ctor, field))
                    .or_insert_with(|| Site::new(self.program, at));
            }
            let bounds = self.constant(value, at);
            self.store(ctor, field, bounds, at);
        }
    }

    /// Records that every list inside a value from outside the program can have
    /// any length.
    fn unknown(&mut self, ty: TypeId, at: At, seen: &mut BTreeSet<TypeId>) {
        if !seen.insert(ty) {
            return;
        }
        for tag in 0..u32::try_from(self.program.ctors(ty).len()).expect("tag count") {
            let ctor = self.program.ctor_at(ty, tag);
            for (field, &inner) in self.program.fields(ctor).iter().enumerate() {
                if is_stored(self.program, ctor, field) {
                    self.unknown(inner, at, seen);
                    self.store(ctor, field, Bounds::ANY, at);
                }
            }
        }
    }
}

impl Site {
    fn new(program: &Program, at: At) -> Self {
        let function = program.function(at.function);
        let places = program.places();
        let location = at
            .expression
            .and_then(|expr| places.line(program.place(expr)?))
            .or_else(|| places.line(program.written(at.function)?))
            .map(|at| places.shown(at));
        Self {
            function: program.name(function.name).to_owned(),
            location,
        }
    }
}

fn contains_list_field(program: &Program, ty: TypeId, seen: &mut BTreeSet<TypeId>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    (0..u32::try_from(program.ctors(ty).len()).expect("tag count")).any(|tag| {
        let ctor = program.ctor_at(ty, tag);
        program.fields(ctor).iter().enumerate().any(|(at, &field)| {
            is_stored(program, ctor, at)
                && (is_list(program, field) || contains_list_field(program, field, seen))
        })
    })
}

fn is_list(program: &Program, ty: TypeId) -> bool {
    peeled(program, ty)
        .is_some_and(|base| matches!(crate::type_shape(program, base), TypeShape::Sequence { .. }))
}

fn is_stored(program: &Program, ctor: CtorId, at: usize) -> bool {
    let ty = program.ctor(ctor).owner;
    match crate::type_shape(program, ty) {
        TypeShape::Sequence { recursive, .. } => at != recursive,
        TypeShape::Wrapper { .. } => !is_list(program, ty),
        _ => true,
    }
}
