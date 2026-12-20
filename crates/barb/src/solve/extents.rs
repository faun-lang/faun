//! Products and row bounds across calls, record fields and uniform sequence elements.

mod rectangle;
mod rows;
use rectangle::Rectangle;

use std::collections::VecDeque;

use rustc_hash::FxHashMap;

use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    Arm, Block, Built, Call, CallExit, Evaluation, Field, Kind, Numeric, Term, Test, Var,
};
use crate::octagon::Bound;

use super::counted_result::Length;
use rows::{Position, Rows};

const FIELD_DEPTH: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Argument(Var),
    Local(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Path {
    root: Root,
    slots: Vec<usize>,
}

impl Path {
    const fn argument(at: Var) -> Self {
        Self {
            root: Root::Argument(at),
            slots: Vec::new(),
        }
    }

    const fn local(site: usize) -> Self {
        Self {
            root: Root::Local(site),
            slots: Vec::new(),
        }
    }

    fn extend(&self, slots: &[usize]) -> Option<Self> {
        if self.slots.len() + slots.len() > FIELD_DEPTH {
            return None;
        }
        let mut path = self.clone();
        path.slots.extend_from_slice(slots);
        Some(path)
    }

    fn below(&self, prefix: &Self) -> Option<&[usize]> {
        (self.root == prefix.root)
            .then(|| self.slots.strip_prefix(prefix.slots.as_slice()))
            .flatten()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Product {
    factors: [Path; 2],
}

impl Product {
    fn new(mut factors: [Path; 2]) -> Self {
        factors.sort_unstable();
        Self { factors }
    }

    fn mapped(&self, mut map: impl FnMut(&Path) -> Option<Path>) -> Option<Self> {
        Some(Self::new([map(&self.factors[0])?, map(&self.factors[1])?]))
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Value {
    origin: Option<Path>,
    zero: bool,
    product: Option<Product>,
    // All elements of this sequence have the same product as their length.
    elements: Option<Box<Product>>,
    // Relative to this function's parameters. Remap only at call entry.
    rows: Option<Box<Rows>>,
    // A selected grid and an optional path that must be nonempty.
    selected: Option<Box<(Rows, Option<Path>)>>,
    fields: Vec<(usize, Self)>,
}

impl Value {
    fn field(&self, slot: usize) -> Self {
        self.fields
            .iter()
            .find(|(stored, _)| *stored == slot)
            .map_or_else(
                || Self {
                    origin: self.origin.as_ref().and_then(|path| path.extend(&[slot])),
                    ..Self::default()
                },
                |(_, value)| value.clone(),
            )
    }

    fn join(&mut self, other: &Self) {
        if self.origin != other.origin {
            self.origin = None;
        }
        if self.product != other.product {
            self.product = None;
        }
        if self.zero {
            self.rows.clone_from(&other.rows);
        } else if !other.zero && self.rows != other.rows {
            self.rows = None;
        }
        if self.selected != other.selected {
            self.selected = None;
        }
        self.elements = self.combined(other);
        self.zero &= other.zero;
        self.fields.retain_mut(|(slot, value)| {
            let Some((_, other)) = other.fields.iter().find(|(other, _)| other == slot) else {
                return false;
            };
            value.join(other);
            true
        });
    }

    // An empty sequence puts no constraint on the length of an element.
    fn combined(&self, other: &Self) -> Option<Box<Product>> {
        if self.zero {
            other.elements.clone()
        } else if other.zero || self.elements == other.elements {
            self.elements.clone()
        } else {
            None
        }
    }

    fn pushed(&self, item: &Self) -> Self {
        let elements = item
            .product
            .as_ref()
            .filter(|product| self.zero || self.elements.as_deref() == Some(*product));
        Self {
            elements: elements.cloned().map(Box::new),
            ..Self::default()
        }
    }

    fn subsequence(&self) -> Self {
        Self {
            zero: self.zero,
            rows: self.rows.clone(),
            elements: self.elements.clone(),
            ..Self::default()
        }
    }

    fn binding(&self, field: Field, test: Test) -> Self {
        match (field, test) {
            (Field::Whole, _) => self.clone(),
            (Field::Rest, _) => self.subsequence(),
            (Field::Slot { .. }, Test::Step(_)) => Self {
                product: self.elements.as_deref().cloned(),
                selected: self.rows.as_deref().map(|r| Box::new((*r, None))),
                ..Self::default()
            },
            (Field::Slot { slot, .. }, Test::Tag(_)) => self.field(slot),
            (Field::Slot { .. }, _) => Self::default(),
        }
    }

    fn points_to(&self, origin: &Path, here: &Path) -> Option<Path> {
        if let Some(rest) = self.origin.as_ref().and_then(|prefix| origin.below(prefix)) {
            return here.extend(rest);
        }
        self.fields
            .iter()
            .find_map(|(slot, value)| value.points_to(origin, &here.extend(&[*slot])?))
    }

    fn map_products(&self, depth: usize, map: &impl Fn(&Path) -> Option<Path>) -> Self {
        let fields = if depth == FIELD_DEPTH {
            Vec::new()
        } else {
            self.fields
                .iter()
                .filter_map(|(slot, value)| {
                    let field = value.map_products(depth + 1, map);
                    (field.product.is_some()
                        || field.elements.is_some()
                        || !field.fields.is_empty())
                    .then_some((*slot, field))
                })
                .collect()
        };
        Self {
            product: self
                .product
                .as_ref()
                .and_then(|product| product.mapped(map)),
            fields,
            elements: self
                .elements
                .as_ref()
                .and_then(|p| p.mapped(map))
                .map(Box::new),
            zero: self.zero,
            ..Self::default()
        }
    }

    fn locate(&mut self, path: Option<Path>) {
        if let Some(path) = path {
            for (slot, field) in &mut self.fields {
                field.locate(path.extend(&[*slot]));
            }
            self.origin = Some(path);
        }
    }
}

#[derive(Default)]
pub(super) struct Extents {
    observed: FxHashMap<(usize, usize), Observation>,
    factored: FxHashMap<(usize, usize), Vec<Factored>>,
    rectangles: Vec<Option<Rectangle>>,
    coordinates: Vec<bool>,
}

/// A call passes a product and one of its factors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Factored {
    pub(super) product: usize,
    pub(super) factor: usize,
    /// The other factor, in the caller's scope.
    pub(super) other: Var,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Observation {
    factors: Option<[Var; 2]>,
    row: Option<Row>,
}

impl Observation {
    fn join(&mut self, other: Self) {
        if self.row != other.row {
            self.row = None;
        }
        if self.factors != other.factors {
            self.factors = None;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Row {
    pub(super) width: Var,
    pub(super) anchor: Var,
    pub(super) column: Option<Var>,
    pub(super) pad: u64,
    pub(super) guard: Option<Var>,
}

impl Extents {
    pub(super) fn coordinates(&self, id: usize) -> bool {
        self.coordinates.get(id) == Some(&true)
    }

    pub(super) fn rectangle(&self, call: &Call) -> Option<[Var; 3]> {
        Some(self.rectangles.get(call.callee)?.as_ref()?.inputs(call))
    }

    pub(super) fn at(&self, function: usize, expr: usize) -> Option<[Var; 2]> {
        self.observed.get(&(function, expr))?.factors
    }

    pub(super) fn row(&self, function: usize, expr: usize) -> Option<Row> {
        self.observed.get(&(function, expr))?.row
    }

    pub(super) fn factored(&self, function: usize, expr: usize) -> &[Factored] {
        self.factored
            .get(&(function, expr))
            .map_or(&[], Vec::as_slice)
    }
}

fn reads_grid(evaluation: &Evaluation) -> bool {
    matches!(evaluation,Evaluation::Body(body) if super::walk::reads_coordinates(body))
}

pub(super) fn solve(
    numeric: &Numeric,
    lengths: &[Option<Length>],
    callers: &[Vec<usize>],
    loops: &[Option<super::steps::Loop>],
) -> Extents {
    let count = numeric.functions.len();
    let rectangles = Rectangle::infer(numeric, lengths);
    let divides_in_step = divides_in_step(numeric, loops);
    let mut flow = Flow {
        rectangles: &rectangles,
        numeric,
        loops,
        lengths,
        divides_in_step: &divides_in_step,
        entries: vec![None; count],
        returns: vec![None; count],
        queue: VecDeque::new(),
        queued: vec![false; count],
    };
    for (at, function) in numeric.functions.iter().enumerate() {
        if function.entry_inputs.is_some() {
            flow.enter(at, vec![Value::default(); function.counts.len()]);
        }
    }
    flow.propagate(callers);
    let coordinates: Vec<_> = numeric
        .functions
        .iter()
        .map(|f| reads_grid(&f.evaluation))
        .collect();
    let mut observed = FxHashMap::default();
    let mut factored = FxHashMap::default();
    for (at, &reads) in coordinates.iter().enumerate() {
        if reads || flow.enters_dividing_step(at) {
            let scan = flow.scan(at, true);
            observed.extend(scan.observed);
            factored.extend(scan.factored);
        }
    }
    Extents {
        observed,
        factored,
        rectangles,
        coordinates,
    }
}

/// The definitions that step a pair of parameters and divide: only there
/// does a product passed beside its factor bound anything.
fn divides_in_step(numeric: &Numeric, loops: &[Option<super::steps::Loop>]) -> Vec<bool> {
    numeric
        .functions
        .iter()
        .zip(loops)
        .map(|(function, stepping)| {
            let Evaluation::Body(body) = &function.evaluation else {
                return false;
            };
            let mut divides = false;
            if stepping.as_ref().is_some_and(|s| !s.pairs.is_empty()) {
                super::visit(body, &mut |term| {
                    divides |= matches!(&term.kind, Kind::Call(call)
                    if matches!(
                        call.recognition.arithmetic.map(|a| a.operation),
                        Some(Operation::Div | Operation::Mod)
                    ));
                });
            }
            divides
        })
        .collect()
}

struct Flow<'a> {
    rectangles: &'a [Option<Rectangle>],
    numeric: &'a Numeric,
    loops: &'a [Option<super::steps::Loop>],
    lengths: &'a [Option<Length>],
    divides_in_step: &'a [bool],
    entries: Vec<Option<Vec<Value>>>,
    returns: Vec<Option<Value>>,
    queue: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Flow<'_> {
    fn enters_dividing_step(&self, at: usize) -> bool {
        let Evaluation::Body(body) = &self.numeric.functions[at].evaluation else {
            return false;
        };
        let mut enters = false;
        super::visit(body, &mut |term| {
            enters |= matches!(&term.kind, Kind::Call(call)
                if call.callee != at && self.divides_in_step[call.callee]);
        });
        enters
    }

    fn propagate(&mut self, callers: &[Vec<usize>]) {
        while let Some(at) = self.queue.pop_front() {
            self.queued[at] = false;
            let scan = self.scan(at, false);
            for (callee, args) in scan.calls {
                self.enter(callee, args);
            }
            if let Some(result) = scan.result
                && join(&mut self.returns[at], result)
            {
                for &caller in &callers[at] {
                    self.schedule(caller);
                }
            }
        }
    }

    fn schedule(&mut self, at: usize) {
        if !std::mem::replace(&mut self.queued[at], true) {
            self.queue.push_back(at);
        }
    }

    fn enter(&mut self, at: usize, found: Vec<Value>) {
        let Some(stored) = &mut self.entries[at] else {
            self.entries[at] = Some(found);
            self.schedule(at);
            return;
        };
        let mut changed = false;
        for (stored, found) in stored.iter_mut().zip(found) {
            changed |= meet(stored, &found);
        }
        if changed {
            self.schedule(at);
        }
    }

    fn scan(&self, at: usize, recording: bool) -> Scan {
        let (Some(args), Evaluation::Body(body)) =
            (&self.entries[at], &self.numeric.functions[at].evaluation)
        else {
            return Scan::default();
        };
        let mut scope = args.clone();
        for (arg, value) in scope.iter_mut().enumerate() {
            value.locate(Some(
                value.origin.clone().unwrap_or_else(|| Path::argument(arg)),
            ));
        }
        let mut read = Read {
            at,
            flow: self,
            scan: Scan::default(),
            recording,
            locals: rows::Locals::default(),
            scope,
        };
        let result = read.block(body, None);
        read.scan.result = result.map(|value| {
            value.map_products(0, &|path| {
                matches!(path.root, Root::Argument(_)).then(|| path.clone())
            })
        });
        read.scan
    }
}

fn meet(stored: &mut Value, found: &Value) -> bool {
    if stored == found {
        return false;
    }
    let before = stored.clone();
    stored.join(found);
    *stored != before
}

fn join(stored: &mut Option<Value>, found: Value) -> bool {
    if let Some(stored) = stored {
        meet(stored, &found)
    } else {
        *stored = Some(found);
        true
    }
}

#[derive(Default)]
struct Scan {
    calls: Vec<(usize, Vec<Value>)>,
    observed: FxHashMap<(usize, usize), Observation>,
    factored: FxHashMap<(usize, usize), Vec<Factored>>,
    result: Option<Value>,
}

struct Read<'a, 'flow> {
    at: usize,
    flow: &'a Flow<'flow>,
    scan: Scan,
    recording: bool,
    locals: rows::Locals,
    scope: Vec<Value>,
}

impl Read<'_, '_> {
    fn block(&mut self, block: &Block, result: Option<&Path>) -> Option<Value> {
        let level = self.scope.len();
        let computed = self.statements(block, result);
        self.locals.truncate(level);
        self.scope.truncate(level);
        computed
    }

    fn statements(&mut self, block: &Block, result: Option<&Path>) -> Option<Value> {
        for statement in &block.statements {
            let path = Path::local(statement.site);
            let value = self.term(&statement.term, Some(&path))?;
            self.locals.define(self.scope.len(), &statement.term.kind);
            self.scope.push(value);
        }
        self.term(&block.tail, result)
    }

    fn term(&mut self, term: &Term, path: Option<&Path>) -> Option<Value> {
        let mut value = match &term.kind {
            Kind::Copy(from) => self.scope[*from].clone(),
            Kind::Const { value, .. } => Value {
                zero: value.high == Some(0),
                ..Value::default()
            },
            Kind::Build {
                args, slots, built, ..
            } => self.build(args, *slots, built),
            Kind::Match { on, arms, .. } => self.branch(*on, arms, path)?,
            Kind::Call(call) => self.call(term.expr, call)?,
        };
        if value.origin.is_none() {
            value.origin = path.cloned();
        }
        Some(value)
    }

    fn build(&self, args: &[Var], slots: usize, built: &Built) -> Value {
        match built {
            Built::Empty => Value {
                zero: true,
                ..Value::default()
            },
            Built::Wrap if !args.is_empty() => self.scope[args[0]].clone(),
            Built::Push(rest) => self.scope[args[*rest]].pushed(&self.scope[args[1 - *rest]]),
            Built::Tag(_) => Value {
                fields: args
                    .iter()
                    .enumerate()
                    .map(|(at, &arg)| (slots + at, self.scope[arg].clone()))
                    .collect(),
                ..Value::default()
            },
            _ => Value::default(),
        }
    }

    fn branch(&mut self, on: Var, arms: &[Arm], path: Option<&Path>) -> Option<Value> {
        let mut found = None;
        let mut empty = None;
        let level = self.scope.len();
        for arm in arms {
            for binding in &arm.fields {
                let field = self.scope[on].binding(binding.field, arm.test);
                self.scope.push(Value {
                    origin: field.origin.or_else(|| Some(Path::local(binding.site))),
                    ..field
                });
            }
            let step = matches!(arm.test, Test::Step(_));
            if step {
                self.locals.active.push(on);
            }
            let result = self.block(&arm.body, path);
            if step {
                self.locals.active.pop();
            }
            if let Some(value) = result {
                if value.zero && matches!(arm.test, Test::Empty) && empty.is_none() {
                    empty = Some(value);
                } else {
                    join(&mut found, value);
                }
            }
            self.scope.truncate(level);
        }
        let Some(value) = empty else { return found };
        self.join_empty(&self.scope[on], found, value)
    }

    fn join_empty(
        &self,
        source: &Value,
        mut found: Option<Value>,
        mut value: Value,
    ) -> Option<Value> {
        // With a zero dimension, any product containing it is zero.
        // Prefer the other arm's extent. While its callee has no result
        // yet, use a matching extent in scope on the recursive edge.
        if let Some(factor) = &source.origin
            && let Some(product) = found
                .iter()
                .chain(self.scope.iter().rev())
                .filter_map(|v| v.product.as_ref())
                .find(|p| p.factors.contains(factor))
        {
            value.product = Some(product.clone());
        }
        // The fallback may be an empty grid. Keep the row bound only
        // under a nonempty guard that the numeric walk must discharge.
        let guarded = found
            .as_ref()
            .and_then(|v| v.selected.as_deref())
            .filter(|(_, guard)| guard.is_none())
            .and_then(|(rows, _)| Some(Box::new((*rows, Some(source.origin.clone()?)))));
        join(&mut found, value);
        if guarded.is_some() {
            found.as_mut()?.selected = guarded;
        }
        found
    }

    fn call(&mut self, expr: usize, call: &Call) -> Option<Value> {
        if call.exit == CallExit::Diverges {
            return None;
        }
        if let Some(arithmetic) = call.recognition.arithmetic {
            if matches!(arithmetic.operation, Operation::LessThan { .. }) {
                self.observe(expr, call.args[1]);
            }
            return Some(self.arithmetic(arithmetic.operation, &call.args));
        }
        if let Some(operation) = call.recognition.sequence {
            return Some(self.sequence(expr, operation, &call.args));
        }
        self.call_body(expr, call)
    }

    fn sequence(&mut self, expr: usize, op: SequenceOperation, args: &[Var]) -> Value {
        use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
        if matches!(op, Drop | Replace) {
            self.observe(expr, args[0]);
        }
        let list = &self.scope[args[0]];
        match op {
            Replace | Length => Value {
                origin: list.origin.clone(),
                zero: list.zero,
                product: list.product.clone(),
                selected: list.selected.clone(),
                elements: if op == Replace && !list.zero {
                    list.pushed(&self.scope[args[2]]).elements
                } else {
                    None
                },
                ..Value::default()
            },
            Drop | Take => list.subsequence(),
            Append => list.pushed(&self.scope[args[1]]),
            ReverseOnto | Prepend => Value {
                zero: list.zero && self.scope[args[1]].zero,
                elements: list.combined(&self.scope[args[1]]),
                ..Value::default()
            },
        }
    }

    fn arithmetic(&self, op: Operation, args: &[Var]) -> Value {
        if op != Operation::Mul {
            return Value::default();
        }
        let (a, b) = (&self.scope[args[0]], &self.scope[args[1]]);
        let product = a
            .origin
            .clone()
            .zip(b.origin.clone())
            .map(|factors| Product::new(factors.into()));
        Value {
            product,
            zero: a.zero || b.zero,
            ..Value::default()
        }
    }

    fn call_body(&mut self, expr: usize, call: &Call) -> Option<Value> {
        let args: Vec<_> = call.args.iter().map(|&arg| &self.scope[arg]).collect();
        match &self.flow.numeric.functions[call.callee].evaluation {
            Evaluation::Capped(_) => return Some(args[0].clone()),
            Evaluation::Known(bounds) => return (!bounds.is_nothing()).then(Value::default),
            Evaluation::Operation(..) => return Some(Value::default()),
            Evaluation::Body(_) => {}
        }
        if self.recording && call.callee != self.at && self.flow.divides_in_step[call.callee] {
            let factored = self.factored(&args);
            self.scan
                .factored
                .entry((self.at, expr))
                .and_modify(|stored: &mut Vec<Factored>| stored.retain(|f| factored.contains(f)))
                .or_insert(factored);
        }
        if !self.recording {
            let mut entry = call_entry(&args, self.flow.loops[call.callee].as_ref());
            self.enter_rows(call, &args, &mut entry);
            self.scan.calls.push((call.callee, entry));
        }
        if let Some(rect) = self.flow.rectangles[call.callee] {
            let [a, b, seed] = rect.inputs(call);
            if self.scope[seed].zero {
                return Some(self.arithmetic(Operation::Mul, &[a, b]));
            }
        }
        self.call_result(call, &args)
    }

    fn call_result(&self, call: &Call, args: &[&Value]) -> Option<Value> {
        // Use an exact product immediately, even before recursive calls
        // return. An ordinary count says nothing about element lengths.
        if let Some(length) = &self.flow.lengths[call.callee]
            && let Some(same) =
                length.equal_argument(|param| args[param].zero.then_some(Bound::from(0)))
            && (args[same].product.is_some() || args[same].selected.is_some())
        {
            return Some(Value {
                product: args[same].product.clone(),
                selected: args[same].selected.clone(),
                ..Value::default()
            });
        }
        let mut result = self.flow.returns[call.callee]
            .as_ref()?
            .map_products(0, &|path| {
                let Root::Argument(at) = path.root else {
                    return None;
                };
                let value = path
                    .slots
                    .iter()
                    .fold(args[at].clone(), |value, &slot| value.field(slot));
                value.origin
            });
        self.count_built(call.callee, args, &mut result);
        Some(result)
    }

    /// A list built from empty, one element for each of a count, is as
    /// long as the count.
    fn count_built(&self, callee: usize, args: &[&Value], result: &mut Value) {
        if let Some(built) = self
            .flow
            .numeric
            .returned_lengths
            .get(callee)
            .and_then(crate::returned_lengths::Lengths::counted_field)
            && args[built.onto].zero
            && let Some(product) = &args[built.count].product
        {
            result.fields.retain(|(slot, _)| *slot != built.slot);
            result.fields.push((
                built.slot,
                Value {
                    product: Some(product.clone()),
                    ..Value::default()
                },
            ));
        }
    }

    /// Each product among `args` that is passed beside one of its factors.
    fn factored(&self, args: &[&Value]) -> Vec<Factored> {
        let mut found = Vec::new();
        for (product, value) in args.iter().enumerate() {
            let Some(Product { factors: [x, y] }) = &value.product else {
                continue;
            };
            for (passed, other) in [(x, y), (y, x)] {
                let Some(other) = self
                    .scope
                    .iter()
                    .position(|value| value.origin.as_ref() == Some(other))
                else {
                    continue;
                };
                for (factor, value) in args.iter().enumerate() {
                    let factored = Factored {
                        product,
                        factor,
                        other,
                    };
                    if value.origin.as_ref() == Some(passed) && !found.contains(&factored) {
                        found.push(factored);
                    }
                }
            }
        }
        found
    }

    // Use distinct names when a square grid passes one dimension
    // both as the stride and as the height in a row guard.
    fn factors(&self, product: &Product) -> Option<[Var; 2]> {
        let [x, y] = &product.factors;
        let first = self
            .scope
            .iter()
            .position(|v| v.origin.as_ref() == Some(x))?;
        let mut others = self
            .scope
            .iter()
            .enumerate()
            .filter_map(|(i, v)| (v.origin.as_ref() == Some(y)).then_some(i));
        let second = others.next()?;
        Some([
            first,
            if first == second {
                others.next().unwrap_or(first)
            } else {
                second
            },
        ])
    }

    fn observe(&mut self, expr: usize, value: Var) {
        if !self.recording {
            return;
        }
        let find = |path: &Path| {
            self.scope
                .iter()
                .position(|v| v.origin.as_ref() == Some(path))
        };
        let value = &self.scope[value];
        let factors = value.product.as_ref().and_then(|p| self.factors(p));
        let row = value.selected.as_deref().and_then(|(r, guard)| {
            let (anchor, column) = match r.position {
                Position::At { row, column } => (row, column),
                Position::Columns {
                    row,
                    index,
                    remaining,
                } if self.locals.active.contains(&remaining) => (row, Some(index)),
                _ => return None,
            };
            let guard = match guard {
                None => None,
                Some(path) => Some(find(path)?),
            };
            Some(Row {
                width: r.width,
                anchor,
                column,
                pad: r.pad,
                guard,
            })
        });
        let observation = Observation { factors, row };
        self.scan
            .observed
            .entry((self.at, expr))
            .and_modify(|stored| stored.join(observation))
            .or_insert(observation);
    }
}

fn call_entry(args: &[&Value], stepping: Option<&super::steps::Loop>) -> Vec<Value> {
    // A dimension may also be passed as a countdown. Prefer the
    // unchanged argument so the product survives the recursive edge.
    // Among ties prefer the later capture over the inner loop count.
    let rename = |factor: &Path| {
        args.iter()
            .enumerate()
            .rev()
            .filter_map(|(at, value)| Some((at, value.points_to(factor, &Path::argument(at))?)))
            .min_by_key(|(at, _)| !stepping.is_some_and(|s| s.stable(*at)))
            .map(|(_, path)| path)
    };
    let mut entry: Vec<_> = args
        .iter()
        .map(|arg| arg.map_products(0, &rename))
        .collect();
    // Calls may pass one dimension as both counts and the stride.
    // Keep that identity only if every incoming edge agrees.
    for (at, value) in entry.iter_mut().enumerate() {
        if let Some(other) = args
            .iter()
            .rposition(|arg| arg.origin.is_some() && arg.origin == args[at].origin)
            && other != at
        {
            value.origin = Some(Path::argument(other));
        }
    }
    entry
}
