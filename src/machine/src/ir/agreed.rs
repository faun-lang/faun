//! Replaces parameters and results that are always the same constant.
//!
//! A list that is never shortened at its front starts at zero in its buffer.
//! That start is passed through every loop, branch and call the list goes
//! through. Looking at one loop at a time doesn't prove that it stays zero,
//! because a call inside the loop hides it. So this looks at the whole program.
//! It assumes that each parameter and result is the first constant found to
//! reach it, until another value is found to reach it too.
//!
//! [`agreed`] runs after legalization, when the start of a list is a word like
//! any other.
//!
//! If a list is an element of another list, its start is in memory, and after
//! legalization nothing shows what was written there. Legalization therefore
//! calls [`agreed_fields`] on its input. Only a few operations write a list's
//! elements, each to a buffer of one type. If all of them write the same
//! constant to a field in buffers of that type, reads of the field become that
//! constant.

use rustc_hash::FxHashMap as HashMap;

use super::program::Convertible;
use super::unread_params::reshapable;
use super::{
    Exit, FunctionId, KnownLeaf, Op, Program, Range, RegionId, ShapeId, Terminator, TypeId, ValueId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// No value has been found to reach it yet.
    Open,
    /// Every value found so far is this constant.
    Always(u64),
    Varies,
}

impl Known {
    const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Open, known) | (known, Self::Open) => known,
            (Self::Always(a), Self::Always(b)) if a == b => self,
            _ => Self::Varies,
        }
    }
}

/// Insert constants after the parameters and results they replace. Only
/// instruction ranges move. A constant keeps the ID of the value it replaces,
/// so no instruction that reads it needs rewriting.
#[must_use]
pub(crate) fn agreed(program: &mut Program) -> bool {
    let constants = Facts::of(program).constants();
    let added = constants.iter().flatten().count();
    if added == 0 {
        return false;
    }
    let ops = std::mem::take(&mut program.ops);
    let results = std::mem::take(&mut program.results);
    program.ops.reserve_exact(ops.len() + added);
    program.results.reserve_exact(results.len() + added);
    program.chunks.clear();
    for id in program.regions.ids() {
        let region = program.region(id);
        let start = program.ops.len();
        insert(program, region.params, &constants);
        for at in region.ops.range() {
            let op = ops[at];
            program.ops.push(op);
            program.results.push(results[at]);
            if matches!(op, Op::If { .. } | Op::Loop { .. } | Op::Call { .. }) {
                insert(program, results[at], &constants);
            }
        }
        program.regions[id].ops = Range::of(start, program.ops.len() - start);
    }
    true
}

/// Give the old definition a fresh, unread ID. Pruning can remove it if
/// the function signature or loop allows that.
fn insert(program: &mut Program, run: Range, constants: &[Option<u64>]) {
    for at in run.range() {
        let old = program.operands[at];
        let Some(number) = constants[old.index()] else {
            continue;
        };
        let class = program.class(old);
        if class.is_object() {
            continue;
        }
        let value = super::model::wrap(class, number);
        let outer = program.write_at(program.place_of(old));
        let fresh = program.mint_one(class);
        program.resume(outer);
        program.operands.swap(at, fresh.range.range().start);
        program.convertible[old] = Some(Convertible::Constant(value));
        program.ops.push(Op::Constant { value });
        program.results.push(fresh.range);
    }
}

/// Returns the constant that each read of a list element's field gives, indexed
/// by the value read, where every write to the field has the same constant.
#[must_use]
pub(super) fn agreed_fields(source: &Program) -> Vec<Option<u64>> {
    if takes_objects(source)
        || !source
            .ops
            .iter()
            .any(|op| matches!(op, Op::BufferField { .. }))
    {
        return vec![None; source.values_count()];
    }
    Facts::of(source).constants()
}

/// Returns whether anything outside the program passes it a cell or a buffer.
/// The program can't see what was written to the elements of those.
fn takes_objects(source: &Program) -> bool {
    let objects = |classes| {
        source
            .signature(classes)
            .iter()
            .any(|class| class.is_object())
    };
    source.functions.iter_enumerated().any(|(id, function)| {
        id == source.entry() && objects(function.params)
            || function.body().is_none() && objects(function.returns.classes())
    })
}

struct Facts<'a> {
    source: &'a Program,
    values: Vec<Known>,
    /// Whether each value is a parameter, result or field read that other
    /// values reach. This leaves out values that are already constants.
    reached: Vec<bool>,
    /// Slots after the ordinary values hold function results and element fields.
    results: Vec<std::ops::Range<usize>>,
    /// A copy from one slot to another. These are the only constraints
    /// that can change their answer after the first walk.
    copies: Vec<(usize, usize)>,
    /// The values written to each element field, by the type of the buffer.
    fields: HashMap<(TypeId, usize), usize>,
    /// The same for the program's static lists, which have a shape but no type.
    statics: HashMap<(ShapeId, usize), Known>,
}

fn static_fields(source: &Program) -> HashMap<(ShapeId, usize), Known> {
    let mut fields = HashMap::default();
    for object in source
        .known
        .pool
        .iter()
        .filter(|object| object.tag.is_none())
    {
        let width = source.shaped(object.shape).len();
        for (at, leaf) in object.leaves.iter().enumerate() {
            let known = match leaf {
                KnownLeaf::Number(number) => Known::Always(number),
                KnownLeaf::Natural(_) | KnownLeaf::Object(_) => Known::Varies,
            };
            let field = fields
                .entry((object.shape, at % width))
                .or_insert(Known::Open);
            *field = field.meet(known);
        }
    }
    fields
}

/// Where the values go when a region exits.
#[derive(Clone, Copy)]
struct Leaving<'a> {
    /// The function that `return` leaves.
    function: FunctionId,
    /// The results of the enclosing branch, for `yield`.
    yielded: &'a [ValueId],
    /// The parameters of the enclosing loop, for `continue`.
    continued: &'a [ValueId],
    /// The results of that loop, for `break`.
    broken: &'a [ValueId],
}

impl<'a> Facts<'a> {
    fn of(source: &'a Program) -> Self {
        let mut count = source.values_count();
        let results = source
            .functions
            .iter()
            .map(|function| {
                let start = count;
                count += function.returns.classes().len();
                start..count
            })
            .collect::<Vec<_>>();
        let mut values = vec![Known::Open; count];
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                values[results[id.index()].clone()].fill(Known::Varies);
                continue;
            };
            if !reshapable(source, id) {
                for &param in source.params(body) {
                    values[param.index()] = Known::Varies;
                }
            }
        }
        Self {
            source,
            values,
            reached: vec![false; source.values_count()],
            results,
            fields: HashMap::default(),
            statics: static_fields(source),
            copies: Vec::new(),
        }
    }

    /// Returns the constant for each parameter, result and field read that
    /// always has the same one.
    fn constants(mut self) -> Vec<Option<u64>> {
        for (function, declared) in self.source.functions.iter_enumerated() {
            if let Some(body) = declared.body() {
                let leaving = Leaving {
                    function,
                    yielded: &[],
                    continued: &[],
                    broken: &[],
                };
                self.region(body, leaving);
            }
        }
        // Each slot can change at most twice, from Open to Always and
        // then to Varies. A slot that varies can never be constant again.
        let values = &mut self.values;
        loop {
            let mut changed = false;
            self.copies.retain(|&(from, to)| {
                let was = values[to];
                let now = was.meet(values[from]);
                changed |= now != was;
                values[to] = now;
                now != Known::Varies
            });
            if !changed {
                break;
            }
        }
        values
            .iter()
            .zip(&self.reached)
            .map(|(&known, &reached)| match known {
                Known::Always(number) if reached => Some(number),
                _ => None,
            })
            .collect()
    }

    fn copy(&mut self, from: usize, to: usize) {
        let known = self.values[to].meet(self.values[from]);
        self.values[to] = known;
        if known != Known::Varies && from != to {
            self.copies.push((from, to));
        }
    }

    fn reach(&mut self, value: ValueId, from: usize) {
        self.reached[value.index()] = true;
        self.copy(from, value.index());
    }

    /// Records that each of `by` reaches the value at the same position in
    /// `values`.
    fn reach_all(&mut self, values: &[ValueId], by: &[ValueId]) {
        for (&value, &by) in values.iter().zip(by) {
            self.reach(value, by.index());
        }
    }

    /// Records a call of `function` with `args`.
    fn enter(&mut self, function: FunctionId, args: &[ValueId]) {
        if let Some(body) = self.source.function(function).body() {
            self.reach_all(self.source.params(body), args);
        }
    }

    fn region(&mut self, region: RegionId, leaving: Leaving<'a>) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            self.op(op, results, leaving);
        }
        if let Some(terminator) = source.region(region).terminator {
            self.leave(terminator, leaving);
        }
    }

    fn op(&mut self, op: &Op, results: &'a [ValueId], leaving: Leaving<'a>) {
        match *op {
            Op::Constant { value } => self.values[results[0].index()] = Known::Always(value),
            branch @ Op::If { .. } => {
                for arm in branch.regions() {
                    let yielded = results;
                    self.region(arm, Leaving { yielded, ..leaving });
                }
            }
            Op::Loop { initial, body } => {
                let continued = self.source.params(body);
                self.reach_all(continued, self.source.values(initial));
                let leaving = Leaving {
                    continued,
                    broken: results,
                    ..leaving
                };
                self.region(body, leaving);
            }
            Op::Call { function, args, .. } => {
                self.enter(function, self.source.values(args));
                for (&result, from) in results.iter().zip(self.results[function.index()].clone()) {
                    self.reach(result, from);
                }
            }
            _ if self.list(op, results) => {}
            _ => {
                for result in results {
                    self.values[result.index()] = Known::Varies;
                }
            }
        }
    }

    /// Follows an operation's reads or writes of a list's elements. Returns
    /// whether that covers all of its results.
    fn list(&mut self, op: &Op, results: &[ValueId]) -> bool {
        let (operands, before_fields, keeps_start) = match *op {
            Op::BufferField {
                buffer,
                index,
                shape,
                ..
            } => {
                self.read_field(results[0], buffer, shape, index);
                return true;
            }
            // A write through the address could store anything.
            Op::BufferAt { buffer, shape, .. } => {
                for at in 0..self.source.shaped(shape).len() {
                    for &ty in self.source.types.members(&self.held_as(buffer)) {
                        let target = self.field(ty, at);
                        self.values[target] = Known::Varies;
                    }
                }
                return false;
            }
            Op::BufferRepeat { operands, .. } => (operands, 1, false),
            Op::BufferPush { operands, .. } => (operands, 3, false),
            Op::BufferAppend { operands, .. } => (operands, 3, true),
            Op::BufferReplace { operands, .. } | Op::BufferReserve { operands, .. } => {
                (operands, 4, true)
            }
            _ => return false,
        };
        let operands = self.source.values(operands);
        for &ty in self.source.types.members(&self.held_as(results[0])) {
            for (at, field) in operands[before_fields..].iter().enumerate() {
                let target = self.field(ty, at);
                self.copy(field.index(), target);
            }
        }
        if keeps_start {
            self.keep_start(results[1], operands[1]);
        }
        keeps_start
    }

    /// Records the start of a list after an update. An update in place keeps
    /// the start, and a copy starts at zero.
    fn keep_start(&mut self, result: ValueId, start: ValueId) {
        self.values[result.index()] = Known::Always(0);
        self.reach(result, start.index());
    }

    fn read_field(&mut self, to: ValueId, buffer: ValueId, shape: ShapeId, index: u32) {
        let index = usize::try_from(index).expect("a field of a shape");
        self.values[to.index()] = self
            .statics
            .get(&(shape, index))
            .copied()
            .unwrap_or(Known::Open);
        self.reached[to.index()] = true;
        for &ty in self.source.types.members(&self.held_as(buffer)) {
            let from = self.field(ty, index);
            self.copy(from, to.index());
        }
    }

    fn field(&mut self, ty: TypeId, at: usize) -> usize {
        *self.fields.entry((ty, at)).or_insert_with(|| {
            let slot = self.values.len();
            self.values.push(Known::Open);
            slot
        })
    }

    fn held_as(&self, buffer: ValueId) -> TypeId {
        self.source
            .class(buffer)
            .object_type()
            .expect("a buffer has a type")
    }

    fn leave(&mut self, Terminator { exit, values, .. }: Terminator, leaving: Leaving<'a>) {
        let values = self.source.values(values);
        match exit {
            Exit::Yield => self.reach_all(leaving.yielded, values),
            Exit::Continue => self.reach_all(leaving.continued, values),
            Exit::Break => self.reach_all(leaving.broken, values),
            Exit::Return => {
                for (value, to) in values
                    .iter()
                    .zip(self.results[leaving.function.index()].clone())
                {
                    self.copy(value.index(), to);
                }
            }
            Exit::TailCall(called) => {
                self.enter(called, values);
                let answers = self.results[leaving.function.index()].clone();
                for (from, to) in self.results[called.index()].clone().zip(answers) {
                    self.copy(from, to);
                }
            }
        }
    }
}
