//! Let go of a buffer where only an empty rest of its list is kept.
//!
//! The rest of a list is the same buffer from a later start, so a rest with no
//! elements still claims all of it. That costs nothing while a function walks
//! the list, and the claim ends with the walk. A value that is stored can
//! outlive it by far:
//!
//! ```text
//! Peer(received = rest)      Peer(received = if rest is empty then [] else rest)
//! ```
//!
//! Only what is stored is tested: a field of a cell, an element of a list, or a
//! field of a flat value whose type is held in one of those. And only a list
//! that can be a rest is, which [`Emptied::of`] follows through the program. A
//! list read from storage was tested when it was stored.

use rustc_hash::FxHashSet as HashSet;

use super::{BufferSlice, CallSite, Callee, Locals, LoweredValue, Lowering, Storage, peeled};
use crate::ir::{Builder, Class, Relation};
use barb::SequenceOperation::{Append, Drop, Prepend, Replace, ReverseOnto, Take};
use barb::{Atom, Body, CtorId, Expr, ExprId, FnId, TypeId, TypeShape};

/// The arguments that are stored, each a list that can be an empty rest.
#[derive(Default)]
pub(super) struct Emptied {
    arguments: HashSet<(ExprId, usize)>,
}

impl Emptied {
    pub(super) fn of(lowering: &Lowering<'_>) -> Self {
        let kept = Kept::of(lowering);
        if !kept.holds_lists(lowering) {
            return Self::default();
        }
        let functions = lowering.barb.functions().len();
        let mut flow = Flow {
            lowering,
            kept,
            parameters: lowering
                .barb
                .function_ids()
                .map(|id| vec![false; lowering.barb.params(id).len()])
                .collect(),
            results: vec![false; functions],
            fields: HashSet::default(),
            stored: HashSet::default(),
            changed: true,
        };
        while std::mem::take(&mut flow.changed) {
            for id in lowering.barb.function_ids() {
                flow.function(id);
            }
        }
        Self {
            arguments: flow.stored,
        }
    }
}

/// The types held as a cell or a list, and those held as a part of one.
struct Kept(Vec<bool>);

impl Kept {
    fn of(lowering: &Lowering<'_>) -> Self {
        let program = lowering.barb;
        let is_object = |ty: &TypeId| {
            matches!(
                lowering.carries[ty.index()],
                Storage::Cell(_) | Storage::Seq(_)
            )
        };
        let mut pending: Vec<TypeId> = program.type_ids().filter(is_object).collect();
        let mut kept = vec![false; program.types().len()];
        for ty in &pending {
            kept[ty.index()] = true;
        }
        while let Some(owner) = pending.pop() {
            for ctor in program.ctors(owner) {
                for &field in program.types_of(ctor.fields) {
                    let Some(field) = peeled(program, field) else {
                        continue;
                    };
                    let is_part = matches!(
                        lowering.carries[field.index()],
                        Storage::Flat(_) | Storage::Tagged(_)
                    );
                    if is_part && !std::mem::replace(&mut kept[field.index()], true) {
                        pending.push(field);
                    }
                }
            }
        }
        Self(kept)
    }

    fn contains(&self, ty: TypeId) -> bool {
        self.0[ty.index()]
    }

    /// Whether a list is a field of any of them.
    fn holds_lists(&self, lowering: &Lowering<'_>) -> bool {
        let program = lowering.barb;
        program.type_ids().any(|owner| {
            self.contains(owner)
                && program.ctors(owner).iter().any(|ctor| {
                    program
                        .types_of(ctor.fields)
                        .iter()
                        .any(|&field| field != owner && lowering.is_list(field))
                })
        })
    }
}

/// Which lists can be a rest: a pattern's, what is left by a drop or a take, or
/// what the host read into room for more.
struct Flow<'a, 'b> {
    lowering: &'a Lowering<'b>,
    kept: Kept,
    parameters: Vec<Vec<bool>>,
    results: Vec<bool>,
    /// The fields of types that are not kept, which are never tested.
    fields: HashSet<(CtorId, usize)>,
    stored: HashSet<(ExprId, usize)>,
    changed: bool,
}

impl Flow<'_, '_> {
    fn function(&mut self, id: FnId) {
        let program = self.lowering.barb;
        let Some(body) = program.function(id).body() else {
            self.external(id);
            return;
        };
        let mut locals = self.parameters[id.index()].clone();
        let result = self.body(body, &mut locals);
        self.changed |= result && !std::mem::replace(&mut self.results[id.index()], true);
    }

    /// A read returns the room it was made in, however little came.
    fn external(&mut self, id: FnId) {
        let program = self.lowering.barb;
        let result = program.function(id).result;
        if self.lowering.is_list(result) {
            self.changed |= !std::mem::replace(&mut self.results[id.index()], true);
        }
        let Some(result) = peeled(program, result) else {
            return;
        };
        if let TypeShape::Product { constructor } = barb::type_shape(program, result) {
            for (at, &field) in program.fields(constructor).iter().enumerate() {
                if self.lowering.is_list(field) {
                    self.changed |= self.fields.insert((constructor, at));
                }
            }
        }
    }

    fn body(&mut self, body: Body, locals: &mut Vec<bool>) -> bool {
        let depth = locals.len();
        for &binding in self.lowering.barb.bindings(body.bindings) {
            let is_rest = self.expression(binding, locals);
            locals.push(is_rest);
        }
        let result = self.expression(body.tail, locals);
        locals.truncate(depth);
        result
    }

    fn expression(&mut self, id: ExprId, locals: &mut Vec<bool>) -> bool {
        let program = self.lowering.barb;
        match program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()],
            Expr::Static(_) => false,
            Expr::Con(ctor, args) => self.construction(id, ctor, program.atoms(args), locals),
            Expr::Call(function, args) => self.call(id, function, program.atoms(args), locals),
            Expr::Match(scrutinee, arms) => {
                let at = scrutinee.0.index();
                let matched = locals[at];
                let mut result = false;
                for arm in program.arms(arms) {
                    let depth = locals.len();
                    let owner = program.ctor(arm.ctor).owner;
                    let shape = barb::type_shape(program, owner);
                    for field in 0..program.fields(arm.ctor).len() {
                        locals.push(match shape {
                            TypeShape::Wrapper { .. } => matched,
                            TypeShape::Sequence { recursive, .. }
                                if self.lowering.is_sequence(owner) =>
                            {
                                field == recursive
                            }
                            _ => self.fields.contains(&(arm.ctor, field)),
                        });
                    }
                    // A list with a first element is not empty.
                    if matches!(shape, TypeShape::Sequence { push, .. } if push == arm.ctor) {
                        locals[at] = false;
                    }
                    result |= self.body(arm.body, locals);
                    locals.truncate(depth);
                    locals[at] = matched;
                }
                result
            }
        }
    }

    fn construction(&mut self, id: ExprId, ctor: CtorId, args: &[Atom], locals: &[bool]) -> bool {
        let program = self.lowering.barb;
        let owner = program.ctor(ctor).owner;
        match barb::type_shape(program, owner) {
            TypeShape::Wrapper { .. } => return locals[args[0].0.index()],
            TypeShape::Sequence { recursive, .. } if self.lowering.is_sequence(owner) => {
                if let Some(&element) = args.get(1 - recursive) {
                    self.store(id, 1 - recursive, element, locals);
                }
                return false;
            }
            _ => {}
        }
        let is_kept = self.kept.contains(owner);
        for (at, &arg) in args.iter().enumerate() {
            if is_kept {
                self.store(id, at, arg, locals);
            } else if locals[arg.0.index()] {
                self.changed |= self.fields.insert((ctor, at));
            }
        }
        false
    }

    fn call(&mut self, id: ExprId, function: FnId, args: &[Atom], locals: &[bool]) -> bool {
        let is_rest = |at: usize| locals[args[at].0.index()];
        if let Callee::Sequence(operation) = &self.lowering.callees[function.index()] {
            return match operation {
                Drop | Take => true,
                Append => {
                    self.store(id, 1, args[1], locals);
                    false
                }
                Replace => {
                    self.store(id, 2, args[2], locals);
                    is_rest(0)
                }
                Prepend | ReverseOnto => is_rest(0) || is_rest(1),
                barb::SequenceOperation::Length => false,
            };
        }
        for (at, arg) in args.iter().enumerate() {
            if locals[arg.0.index()] {
                let known = &mut self.parameters[function.index()][at];
                self.changed |= !std::mem::replace(known, true);
            }
        }
        self.results[function.index()]
    }

    fn store(&mut self, id: ExprId, at: usize, value: Atom, locals: &[bool]) {
        if locals[value.0.index()] {
            self.stored.insert((id, at));
        }
    }
}

impl Lowering<'_> {
    /// Whether a value of `ty` is a list held as a part of a buffer.
    fn is_list(&self, ty: TypeId) -> bool {
        peeled(self.barb, ty).is_some_and(|ty| self.is_sequence(ty))
    }

    /// The locals as `expr` stores them, where one of its arguments can be an
    /// empty rest.
    pub(super) fn without_emptied(
        &self,
        b: &mut Builder,
        expr: ExprId,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
    ) -> Option<Vec<Option<LoweredValue>>> {
        let types = self.barb.params(function);
        self.let_go(b, expr, arguments, types, locals)
    }

    /// [`Self::without_emptied`], for the fields of a constructor.
    pub(super) fn fields_without_emptied(
        &self,
        b: &mut Builder,
        expr: ExprId,
        ctor: CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> Option<Vec<Option<LoweredValue>>> {
        self.let_go(b, expr, args, self.barb.fields(ctor), locals)
    }

    fn let_go(
        &self,
        b: &mut Builder,
        expr: ExprId,
        arguments: barb::Range,
        types: &[TypeId],
        locals: &Locals,
    ) -> Option<Vec<Option<LoweredValue>>> {
        let mut replaced = None;
        for (at, (atom, &ty)) in self.barb.atoms(arguments).iter().zip(types).enumerate() {
            if !self.emptied.arguments.contains(&(expr, at)) {
                continue;
            }
            let local = atom.0.index();
            // A view of bytes in a cell is copied where it is stored.
            let Some(value) = locals[local]
                .as_ref()
                .filter(|value| !value.is_byte_view(b))
            else {
                continue;
            };
            let kept = self.empty_if_no_elements(b, ty, value);
            replaced.get_or_insert_with(|| locals.to_vec())[local] = Some(kept);
        }
        replaced
    }

    fn empty_if_no_elements(
        &self,
        b: &mut Builder,
        ty: TypeId,
        value: &LoweredValue,
    ) -> LoweredValue {
        let slice = b.list_slice(value.values());
        if b.class(slice.len).facts().is_some_and(|len| len.low > 0) {
            return value.clone();
        }
        let shape = self.sequence_shape(b, ty);
        let class = b.class(slice.buffer);
        let buffer = class.object_type().expect("a list's buffer");
        let zero = b.constant(Class::Word, 0);
        let is_empty = b.compare(Relation::Equal, slice.len, zero);
        let kept = b.if_(
            is_empty,
            &[class, Class::Word],
            |b| {
                let empty = b.buffer_empty(buffer, shape);
                b.yield_(&[empty, zero]);
            },
            |b| b.yield_(&[slice.buffer, slice.start]),
        );
        LoweredValue::list(
            value.leaves(),
            b.list_form(kept[0]),
            BufferSlice::new(kept[0], kept[1], slice.len),
        )
    }
}
