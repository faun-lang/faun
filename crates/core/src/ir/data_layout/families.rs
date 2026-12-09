//! Trace possible list values through Barb's typed fields and calls.
//! Representation joins group places. Directed edges carry evidence to stores.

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
    evidence(program, facts, length_limit).families
}

pub(super) struct Stores {
    pub(super) families: Vec<Family>,
    pub(super) constants: BTreeMap<(CtorId, usize), SiteLabel>,
    pub(super) positions: BTreeMap<(CtorId, usize), StoredBounds>,
}

pub(super) struct StoredBounds {
    pub(super) bounds: Bounds,
    pub(super) site: SiteLabel,
}

pub(super) fn evidence(program: &Program, facts: &Facts, length_limit: Option<u64>) -> Stores {
    let mut flow = Flow::new(program, facts);
    for id in program.function_ids() {
        if facts.is_called(id) || program.entry() == id {
            flow.function(id);
        }
    }
    Stores {
        families: summary::summarize(program, flow.graph, length_limit),
        constants: flow.constants,
        positions: flow.positions,
    }
}

#[derive(Clone, Copy)]
struct Value {
    ty: TypeId,
    node: Option<Node>,
    bounds: Bounds,
    tail_of: Option<Node>,
}

impl Value {
    const fn new(ty: TypeId, node: Option<Node>, bounds: Bounds) -> Self {
        Self {
            ty,
            node,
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
    /// One interface per existing Barb instance.
    interfaces: Vec<Interface>,
    literals: BTreeMap<(TypeId, Box<[u8]>), usize>,
    list_fields: BTreeMap<TypeId, bool>,
    constants: BTreeMap<(CtorId, usize), SiteLabel>,
    positions: BTreeMap<(CtorId, usize), StoredBounds>,
}

impl<'a> Flow<'a> {
    fn new(program: &'a Program, facts: &'a Facts) -> Self {
        let mut flow = Self {
            program,
            facts,
            graph: Graph::default(),
            interfaces: Vec::new(),
            literals: BTreeMap::new(),
            list_fields: BTreeMap::new(),
            constants: BTreeMap::new(),
            positions: BTreeMap::new(),
        };
        flow.interfaces = program
            .function_ids()
            .map(|id| flow.interface(id))
            .collect();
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
                if let Some(node) = value.node {
                    self.graph.note(node, Evidence::Opaque, site);
                }
                self.opaque_fields(*value, site, &mut BTreeMap::new());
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
        let stored = *self
            .list_fields
            .entry(ty)
            .or_insert_with(|| contains_list_field(self.program, ty, &mut BTreeSet::new()));
        let node = (stored || sequence(self.program, ty).is_some()).then(|| self.graph.node(ty));
        Value::new(ty, node, bounds)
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
                let args = self.arguments(site, id, args, locals);
                self.construct(ctor, &args, bounds, site)
            }
            Expr::Call(function, args) => {
                let args = self.arguments(site, id, args, locals);
                self.call(function, &args, bounds, site)
            }
            Expr::Match(atom, arms) => {
                let value = self.atom(locals, atom, site);
                self.matched(value, arms, locals, bounds, site)
            }
        }
    }

    fn arguments(
        &mut self,
        site: Site,
        id: ExprId,
        args: barb::Range,
        locals: &[Value],
    ) -> Vec<Value> {
        self.program
            .atoms(args)
            .iter()
            .enumerate()
            .map(|(at, &atom)| {
                let mut value = self.atom(locals, atom, site);
                if let Some(&bound) = self.facts.argument_bounds(id).get(at) {
                    value.bounds = value.bounds.and(bound);
                }
                value
            })
            .collect()
    }

    fn atom(&mut self, locals: &[Value], atom: Atom, site: Site) -> Value {
        let value = locals[atom.0.index()];
        if let Some(source) = value.tail_of {
            self.graph.note(source, Evidence::Peeled, site);
        }
        value
    }

    fn connect(&mut self, a: Value, b: Value, site: Site) {
        if let (Some(a), Some(b)) = (a.node, b.node) {
            self.graph.flow(a, b, site);
        }
    }

    fn share_elements(&mut self, a: Value, b: Value, site: Site) {
        if let (Some(a), Some(b)) = (a.node, b.node) {
            self.graph.share_fields(a, b, site);
        }
    }

    fn construct(&mut self, ctor: CtorId, fields: &[Value], bounds: Bounds, site: Site) -> Value {
        let ty = self.program.ctor(ctor).owner;
        let output = self.value(ty, bounds);
        if sequence(self.program, ty).is_some()
            && let Some(node) = output.node
        {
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
                    let tail = fields[recursive];
                    self.share_elements(tail, output, site);
                    if let Some(tail) = tail.node {
                        self.graph.note(tail, Evidence::Grown, site);
                    }
                    self.graph.note(node, Evidence::Computed, site);
                }
                TypeShape::Sequence { .. } => self.literal(node, ty, &[], site),
                _ => self.graph.note(node, Evidence::Computed, site),
            }
        }
        self.write_fields(output, ctor, fields.iter().copied().enumerate(), site);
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
                let join = *merged.get_or_insert_with(|| self.value(value.ty, bounds));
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
        let Some(node) = value.node else { return value };
        if let Some(source) = parent.node {
            match barb::type_shape(self.program, parent.ty) {
                TypeShape::Wrapper { .. } if sequence(self.program, parent.ty).is_some() => {
                    self.graph.flow(source, node, site);
                    return value;
                }
                TypeShape::Sequence { recursive, .. } if at == recursive => {
                    self.graph.note(node, Evidence::Slice(source), site);
                    self.graph.share_fields(source, node, site);
                    value.tail_of = Some(source);
                    return value;
                }
                _ => {}
            }
        }
        if let Some(owner) = parent.node {
            let field = self.field(owner, ctor, at);
            self.graph.flow(field, node, site);
        } else {
            self.graph.note(node, Evidence::Opaque, site);
        }
        value
    }

    fn call(&mut self, id: FnId, args: &[Value], bounds: Bounds, site: Site) -> Value {
        let function = self.program.function(id);
        // Sequence operations are lowered at each use, with no shared call interface.
        if let Some(operation) = self.facts.sequence_operation(id) {
            let result = self.value(function.result, bounds);
            self.sequence_call(args, result, operation, site);
            return result;
        }
        if function.body().is_none() {
            let result = self.value(function.result, bounds);
            self.opaque_fields(result, site, &mut BTreeMap::new());
            return result;
        }
        let interface = &self.interfaces[id.index()];
        for (&actual, &formal) in args.iter().zip(&interface.parameters) {
            if let (Some(actual), Some(formal)) = (actual.node, formal.node) {
                self.graph.flow(actual, formal, site);
            }
        }
        let result = self.value(function.result, bounds);
        self.connect(self.interfaces[id.index()].result, result, site);
        result
    }

    fn sequence_call(&mut self, args: &[Value], result: Value, op: SequenceOperation, site: Site) {
        use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
        let Some(output) = result.node else { return };
        self.share_elements(args[0], result, site);
        match op {
            Drop | Take => {
                if let Some(source) = args[0].node {
                    self.graph.note(output, Evidence::Slice(source), site);
                    if op == Drop {
                        self.graph.note(source, Evidence::Peeled, site);
                    }
                }
            }
            Append | Prepend | ReverseOnto | Replace => {
                let at = usize::from(matches!(op, Prepend | ReverseOnto));
                self.share_elements(args[at], result, site);
                if let Some(input) = args[at].node {
                    let evidence = if op == Replace {
                        Evidence::Indexed
                    } else {
                        Evidence::Grown
                    };
                    self.graph.note(input, evidence, site);
                }
                self.graph.note(output, Evidence::Computed, site);
                self.sequence_store(args, result, op, site);
            }
            Length => {}
        }
    }

    fn sequence_store(&mut self, args: &[Value], result: Value, op: SequenceOperation, site: Site) {
        let item = match op {
            SequenceOperation::Append => args[1],
            SequenceOperation::Replace => args[2],
            _ => return,
        };
        let TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.program, result.ty)
        else {
            return;
        };
        self.write_fields(result, push, std::iter::once((1 - recursive, item)), site);
    }

    fn write_fields(
        &mut self,
        output: Value,
        ctor: CtorId,
        fields: impl Iterator<Item = (usize, Value)>,
        site: Site,
    ) {
        let Some(owner) = output.node else { return };
        for (at, value) in fields {
            if let Some(node) = value.node
                && is_stored(self.program, ctor, at)
            {
                let field = self.field(owner, ctor, at);
                self.graph.flow(node, field, site);
                if sequence(self.program, value.ty).is_some() {
                    self.note_store(ctor, at, value.bounds, site);
                    self.graph.note(
                        field,
                        Evidence::Stored {
                            value: node,
                            bounds: value.bounds,
                        },
                        site,
                    );
                }
            }
        }
    }

    fn note_store(&mut self, ctor: CtorId, at: usize, bounds: Bounds, site: Site) {
        if bounds.is_nothing() {
            return;
        }
        self.positions
            .entry((ctor, at))
            .and_modify(|stored| {
                let high = stored.bounds.high;
                stored.bounds = stored.bounds.or(bounds);
                if stored.bounds.high != high {
                    stored.site = SiteLabel::from_barb(self.program, site);
                }
            })
            .or_insert_with(|| StoredBounds {
                bounds,
                site: SiteLabel::from_barb(self.program, site),
            });
    }

    fn field(&mut self, owner: Node, ctor: CtorId, at: usize) -> Node {
        let ty = self.program.fields(ctor)[at];
        self.graph.field(
            owner,
            Place { ctor, at, ty },
            sequence(self.program, ty).is_some(),
        )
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
        if sequence(self.program, ty).is_some()
            && let Some(node) = result.node
        {
            let encoded = if bounds.high == Some(0) {
                &[][..]
            } else {
                bare.encoded()
            };
            self.literal(node, bare.owner(), encoded, site);
            self.constant_fields(result, bare, site);
        } else {
            self.constant_fields(result, constant, site);
        }
        result
    }

    fn constant_fields(&mut self, output: Value, value: Constant<'_>, site: Site) {
        if !*self.list_fields.entry(value.owner()).or_insert_with(|| {
            contains_list_field(self.program, value.owner(), &mut BTreeSet::new())
        }) {
            return;
        }
        match value.view() {
            ConstantView::Constructor(con) => {
                let fields = con.fields();
                self.constant_row(
                    output,
                    con.constructor(),
                    fields.into_iter().enumerate(),
                    site,
                );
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
                    self.constant_row(output, push, fields, site);
                }
            }
            ConstantView::Natural(_) => {}
        }
    }

    fn constant_row<'b>(
        &mut self,
        output: Value,
        ctor: CtorId,
        fields: impl Iterator<Item = (usize, Constant<'b>)>,
        site: Site,
    ) {
        for (at, field) in fields {
            if is_stored(self.program, ctor, at) && sequence(self.program, field.owner()).is_some()
            {
                self.constants
                    .entry((ctor, at))
                    .or_insert_with(|| SiteLabel::from_barb(self.program, site));
            }
            let value = self.constant(field, site);
            self.write_fields(output, ctor, std::iter::once((at, value)), site);
        }
    }

    fn literal(&mut self, node: Node, ty: TypeId, bytes: &[u8], site: Site) {
        let next = self.literals.len();
        let id = *self.literals.entry((ty, bytes.into())).or_insert(next);
        self.graph.note(node, Evidence::Constant(id), site);
    }

    fn opaque_fields(&mut self, value: Value, site: Site, visited: &mut BTreeMap<TypeId, Node>) {
        let Some(owner) = value.node else { return };
        if let Some(&previous) = visited.get(&value.ty) {
            self.graph.flow(previous, owner, site);
            return;
        }
        visited.insert(value.ty, owner);
        if sequence(self.program, value.ty).is_some() {
            self.graph.note(owner, Evidence::Opaque, site);
        }
        for tag in 0..u32::try_from(self.program.ctors(value.ty).len()).expect("tag count") {
            let ctor = self.program.ctor_at(value.ty, tag);
            for (at, &ty) in self.program.fields(ctor).iter().enumerate() {
                if !is_stored(self.program, ctor, at) {
                    continue;
                }
                let field = self.value(ty, Bounds::ANY);
                self.opaque_fields(field, site, visited);
                self.write_fields(value, ctor, std::iter::once((at, field)), site);
            }
        }
        visited.remove(&value.ty);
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
