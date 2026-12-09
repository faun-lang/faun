//! Trace possible list values through Barb's typed fields and calls.
//! Each edge joins two places once. Evidence is read after the last join.

mod assess;
mod graph;
mod summary;

use std::collections::{BTreeMap, BTreeSet};

use barb::{
    Atom, Body, Bounds, Constant, ConstantView, CtorId, Expr, ExprId, Facts, FnId, Program,
    SequenceOperation, TypeId, TypeShape,
};
use num_traits::ToPrimitive as _;

use super::peeled;
use crate::ir::lower::reachable;
pub(super) use assess::{BufferFacts, ShownFamily, assess};
use graph::{Evidence, Graph, Node, Place, Site};
pub(super) use summary::{Family, SiteLabel};

pub(super) fn analyze(program: &Program, facts: &Facts, length_limit: Option<u64>) -> Vec<Family> {
    let mut flow = Flow::new(program, facts);
    for id in program.function_ids() {
        if facts.is_called(id) || program.entry() == id {
            flow.function(id);
        }
    }
    summary::summarize(program, flow.graph, length_limit)
}

#[derive(Clone, Copy)]
struct Value {
    ty: TypeId,
    list: Option<Node>,
    bounds: Bounds,
    tail_of: Option<Node>,
}

impl Value {
    const fn new(ty: TypeId, list: Option<Node>, bounds: Bounds) -> Self {
        Self {
            ty,
            list,
            bounds,
            tail_of: None,
        }
    }
}

struct Interface {
    parameters: Vec<Value>,
    result: Value,
}

struct Flow<'a> {
    program: &'a Program,
    facts: &'a Facts,
    graph: Graph,
    interfaces: Vec<Interface>,
    fields: BTreeMap<(CtorId, usize), Node>,
    literals: BTreeMap<(TypeId, Box<[u8]>), usize>,
    opaque: BTreeSet<TypeId>,
    list_fields: BTreeMap<TypeId, bool>,
}

impl<'a> Flow<'a> {
    fn new(program: &'a Program, facts: &'a Facts) -> Self {
        let mut flow = Self {
            program,
            facts,
            graph: Graph::default(),
            interfaces: Vec::new(),
            fields: BTreeMap::new(),
            literals: BTreeMap::new(),
            opaque: BTreeSet::new(),
            list_fields: BTreeMap::new(),
        };
        flow.interfaces = program
            .function_ids()
            .map(|id| flow.interface(id))
            .collect();
        flow.join_variants();
        flow
    }

    fn interface(&mut self, id: FnId) -> Interface {
        let parameters = self
            .program
            .params(id)
            .iter()
            .enumerate()
            .map(|(at, &ty)| {
                let bounds = self
                    .facts
                    .parameter_bounds(id)
                    .get(at)
                    .copied()
                    .unwrap_or(Bounds::ANY);
                self.value(ty, bounds)
            })
            .collect();
        let result = self.value(
            self.program.function(id).result,
            self.facts.result_bounds(id),
        );
        Interface { parameters, result }
    }

    fn join_variants(&mut self) {
        let mut originals = BTreeMap::new();
        for id in self.program.function_ids() {
            let function = self.program.function(id);
            let name = function
                .variant
                .as_ref()
                .map_or(function.name, |variant| variant.original);
            let site = Site::definition(id);
            let interface = &self.interfaces[id.index()];
            let values = interface.parameters.iter().chain([&interface.result]);
            for (at, value) in values.enumerate() {
                let Some(node) = value.list else { continue };
                let key = (name, interface.parameters.len(), at);
                if let Some(&other) = originals.get(&key) {
                    self.graph.join(node, other, site);
                } else {
                    originals.insert(key, node);
                }
            }
        }
    }

    fn function(&mut self, id: FnId) {
        let function = self.program.function(id);
        if self.facts.sequence_operation(id).is_some() {
            return;
        }
        let Some(body) = function.body() else { return };
        let mut locals = self.interfaces[id.index()].parameters.clone();
        if id == self.program.entry() {
            for value in &locals {
                let site = Site::definition(id);
                if let Some(node) = value.list {
                    self.graph.note(node, Evidence::Opaque, site);
                }
                self.opaque_fields(value.ty, site);
            }
        }
        let value = self.body(id, body, &mut locals);
        self.connect(
            value,
            self.interfaces[id.index()].result,
            Site::definition(id),
        );
    }

    fn value(&mut self, ty: TypeId, bounds: Bounds) -> Value {
        let list = sequence(self.program, ty).map(|_| self.graph.node(ty));
        Value::new(ty, list, bounds)
    }

    fn body(&mut self, id: FnId, body: Body, locals: &mut Vec<Value>) -> Value {
        let base = locals.len();
        for &expr in self.program.bindings(body.bindings) {
            let value = self.expression(Site::expression(id, expr), expr, locals);
            locals.push(value);
        }
        let result = self.expression(Site::expression(id, body.tail), body.tail, locals);
        locals.truncate(base);
        result
    }

    fn expression(&mut self, site: Site, id: ExprId, locals: &mut Vec<Value>) -> Value {
        let bounds = self.facts.expression_bounds(id);
        match self.program.expr(id) {
            Expr::Atom(atom) => {
                let mut value = self.atom(locals, atom, site);
                value.bounds = value.bounds.and(bounds);
                value
            }
            Expr::Static(constant) => self.constant(self.program.constant(constant), site),
            Expr::Con(ctor, args) => {
                let args: Vec<_> = self
                    .program
                    .atoms(args)
                    .iter()
                    .map(|&atom| self.atom(locals, atom, site))
                    .collect();
                self.construct(ctor, &args, bounds, site)
            }
            Expr::Call(function, args) => {
                let args: Vec<_> = self
                    .program
                    .atoms(args)
                    .iter()
                    .map(|&atom| self.atom(locals, atom, site))
                    .collect();
                self.call(function, &args, bounds, site)
            }
            Expr::Match(atom, arms) => {
                let value = self.atom(locals, atom, site);
                self.matched(value, arms, locals, bounds, site)
            }
        }
    }

    fn atom(&mut self, locals: &[Value], atom: Atom, site: Site) -> Value {
        let value = locals[atom.0.index()];
        if let Some(source) = value.tail_of {
            self.graph.note(source, Evidence::Peeled, site);
        }
        value
    }

    fn connect(&mut self, a: Value, b: Value, site: Site) {
        if let (Some(a), Some(b)) = (a.list, b.list) {
            self.graph.join(a, b, site);
        }
    }

    fn construct(&mut self, ctor: CtorId, fields: &[Value], bounds: Bounds, site: Site) -> Value {
        let ty = self.program.ctor(ctor).owner;
        let output = self.value(ty, bounds);
        if let Some(node) = output.list {
            match barb::type_shape(self.program, ty) {
                TypeShape::Wrapper { .. } => {
                    if let Some(&inner) = fields.first() {
                        self.connect(inner, output, site);
                    }
                    return output;
                }
                TypeShape::Sequence {
                    empty, recursive, ..
                } if empty != ctor => {
                    if let Some(tail) = fields[recursive].list {
                        self.graph.note(tail, Evidence::Grown, site);
                    }
                    self.graph.note(node, Evidence::Computed, site);
                }
                TypeShape::Sequence { .. } => self.literal(node, ty, &[], site),
                _ => self.graph.note(node, Evidence::Computed, site),
            }
        }
        self.write_fields(ctor, fields.iter().copied().enumerate(), site);
        output
    }

    fn matched(
        &mut self,
        scrutinee: Value,
        arms: barb::Range,
        locals: &mut Vec<Value>,
        bounds: Bounds,
        site: Site,
    ) -> Value {
        let base = locals.len();
        let mut merged: Option<Value> = None;
        for arm in reachable(self.program, arms, scrutinee.bounds) {
            for (at, &ty) in self.program.fields(arm.ctor).iter().enumerate() {
                let value = self.read_field(scrutinee, arm.ctor, at, ty, site);
                locals.push(value);
            }
            let value = self.body(site.function, arm.body, locals);
            locals.truncate(base);
            if barb::type_shape(self.program, value.ty) != TypeShape::Uninhabited {
                let join = *merged.get_or_insert(value);
                self.connect(value, join, site);
            }
        }
        let mut value = merged.unwrap_or_else(|| Value::new(scrutinee.ty, None, Bounds::ANY));
        value.bounds = bounds;
        value
    }

    fn read_field(
        &mut self,
        parent: Value,
        ctor: CtorId,
        at: usize,
        ty: TypeId,
        site: Site,
    ) -> Value {
        let bounds = self.facts.field_bounds(self.program, ctor, at);
        let mut value = self.value(ty, bounds);
        let Some(node) = value.list else { return value };
        if let Some(source) = parent.list {
            match barb::type_shape(self.program, parent.ty) {
                TypeShape::Wrapper { .. } => {
                    self.graph.join(source, node, site);
                    return value;
                }
                TypeShape::Sequence { recursive, .. } if at == recursive => {
                    self.graph.note(node, Evidence::Slice(source), site);
                    value.tail_of = Some(source);
                    return value;
                }
                _ => {}
            }
        }
        let field = self.place(ctor, at);
        self.graph.join(field, node, site);
        value
    }

    fn call(&mut self, id: FnId, args: &[Value], bounds: Bounds, site: Site) -> Value {
        let interface = &self.interfaces[id.index()];
        let operation = self.facts.sequence_operation(id);
        // Lowering reads the length in the caller, so this has no shared list parameter.
        if operation == Some(SequenceOperation::Length) {
            return Value {
                bounds,
                ..interface.result
            };
        }
        for (&actual, &formal) in args.iter().zip(&interface.parameters) {
            if let (Some(actual), Some(formal)) = (actual.list, formal.list) {
                self.graph.join(actual, formal, site);
            }
        }
        let result = Value {
            bounds,
            ..interface.result
        };
        if let Some(operation) = operation {
            self.sequence_call(args, result, operation, site);
        } else if self.program.function(id).body().is_none() {
            if let Some(result) = result.list {
                self.graph.note(result, Evidence::Opaque, site);
            }
            self.opaque_fields(result.ty, site);
        }
        result
    }

    fn sequence_call(&mut self, args: &[Value], result: Value, op: SequenceOperation, site: Site) {
        use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
        let Some(output) = result.list else { return };
        self.sequence_elements(args, result, op, site);
        match op {
            Drop | Take => {
                if let Some(source) = args[0].list {
                    self.graph.note(output, Evidence::Slice(source), site);
                    if op == Drop {
                        self.graph.note(source, Evidence::Peeled, site);
                    }
                }
            }
            Append | Prepend | ReverseOnto | Replace => {
                let at = usize::from(matches!(op, Prepend | ReverseOnto));
                if let Some(input) = args[at].list {
                    let evidence = if op == Replace {
                        Evidence::Indexed
                    } else {
                        Evidence::Grown
                    };
                    self.graph.note(input, evidence, site);
                }
                self.graph.note(output, Evidence::Computed, site);
            }
            Length => {}
        }
    }

    fn sequence_elements(
        &mut self,
        args: &[Value],
        result: Value,
        op: SequenceOperation,
        site: Site,
    ) {
        use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
        let Some((ctor, at, output)) = self.element_place(result.ty) else {
            return;
        };
        let copied = match op {
            Length => return,
            Prepend | ReverseOnto => &args[..2],
            Append | Drop | Replace | Take => &args[..1],
        };
        for input in copied {
            if let Some((_, _, source)) = self.element_place(input.ty) {
                self.graph.join(source, output, site);
            }
        }
        let item = match op {
            Append => args.get(1),
            Replace => args.get(2),
            _ => None,
        };
        if let Some(&item) = item {
            self.write_fields(ctor, std::iter::once((at, item)), site);
        }
    }

    fn element_place(&mut self, ty: TypeId) -> Option<(CtorId, usize, Node)> {
        let TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.program, sequence(self.program, ty)?)
        else {
            return None;
        };
        let (at, &element) = self
            .program
            .fields(push)
            .iter()
            .enumerate()
            .find(|&(at, _)| at != recursive)?;
        sequence(self.program, element)?;
        Some((push, at, self.place(push, at)))
    }

    fn write_fields(
        &mut self,
        ctor: CtorId,
        fields: impl Iterator<Item = (usize, Value)>,
        site: Site,
    ) {
        for (at, value) in fields {
            if let Some(node) = value.list
                && is_stored(self.program, ctor, at)
            {
                let field = self.place(ctor, at);
                self.graph.join(field, node, site);
                self.graph.note(field, Evidence::Stored(value.bounds), site);
            }
        }
    }

    fn place(&mut self, ctor: CtorId, at: usize) -> Node {
        let ty = self.program.fields(ctor)[at];
        *self
            .fields
            .entry((ctor, at))
            .or_insert_with(|| self.graph.place(Place { ctor, at, ty }))
    }

    fn constant(&mut self, constant: Constant<'_>, site: Site) -> Value {
        let ty = constant.owner();
        let bare = barb::single_field_constant(self.program, constant);
        let bounds = match bare.view() {
            ConstantView::Spine(spine) if sequence(self.program, ty).is_some() => {
                spine.length().to_u64().map_or(Bounds::ANY, |size| Bounds {
                    low: size,
                    high: Some(size),
                })
            }
            _ => Bounds::ANY,
        };
        let result = self.value(ty, bounds);
        if let Some(node) = result.list {
            let encoded = if bounds.high == Some(0) {
                &[][..]
            } else {
                bare.encoded()
            };
            self.literal(node, bare.owner(), encoded, site);
            self.constant_fields(bare, site);
        } else {
            self.constant_fields(constant, site);
        }
        result
    }

    fn constant_fields(&mut self, value: Constant<'_>, site: Site) {
        if !*self.list_fields.entry(value.owner()).or_insert_with(|| {
            contains_list_field(self.program, value.owner(), &mut BTreeSet::new())
        }) {
            return;
        }
        match value.view() {
            ConstantView::Constructor(con) => {
                let fields = con.fields();
                self.constant_row(con.constructor(), fields.into_iter().enumerate(), site);
            }
            ConstantView::Spine(spine) => {
                let (TypeShape::Sequence {
                    push, recursive, ..
                }
                | TypeShape::Spine {
                    push, recursive, ..
                }) = barb::type_shape(self.program, value.owner())
                else {
                    return;
                };
                for fields in spine.elements() {
                    let fields = fields
                        .into_iter()
                        .enumerate()
                        .map(|(at, field)| (at + usize::from(at >= recursive), field));
                    self.constant_row(push, fields, site);
                }
            }
            ConstantView::Natural(_) => {}
        }
    }

    fn constant_row<'b>(
        &mut self,
        ctor: CtorId,
        fields: impl Iterator<Item = (usize, Constant<'b>)>,
        site: Site,
    ) {
        for (at, field) in fields {
            let value = self.constant(field, site);
            self.write_fields(ctor, std::iter::once((at, value)), site);
        }
    }

    fn literal(&mut self, node: Node, ty: TypeId, bytes: &[u8], site: Site) {
        let next = self.literals.len();
        let id = *self.literals.entry((ty, bytes.into())).or_insert(next);
        self.graph.note(node, Evidence::Constant(id), site);
    }

    fn opaque_fields(&mut self, ty: TypeId, site: Site) {
        if !self.opaque.insert(ty) {
            return;
        }
        for tag in 0..u32::try_from(self.program.ctors(ty).len()).expect("tag count") {
            let ctor = self.program.ctor_at(ty, tag);
            for (at, &field) in self.program.fields(ctor).iter().enumerate() {
                if sequence(self.program, field).is_some() && is_stored(self.program, ctor, at) {
                    let node = self.place(ctor, at);
                    self.graph.note(node, Evidence::Opaque, site);
                    self.graph.note(node, Evidence::Stored(Bounds::ANY), site);
                }
                self.opaque_fields(field, site);
            }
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
                && (sequence(program, field).is_some() || contains_list_field(program, field, seen))
        })
    })
}

fn sequence(program: &Program, ty: TypeId) -> Option<TypeId> {
    let base = peeled(program, ty)?;
    matches!(barb::type_shape(program, base), TypeShape::Sequence { .. }).then_some(base)
}

fn is_stored(program: &Program, ctor: CtorId, at: usize) -> bool {
    let ty = program.ctor(ctor).owner;
    match barb::type_shape(program, ty) {
        TypeShape::Sequence { recursive, .. } => at != recursive,
        TypeShape::Wrapper { .. } => sequence(program, ty).is_none(),
        _ => true,
    }
}
