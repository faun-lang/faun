//! Exact products across calls, record fields and uniform sequence elements.

use std::collections::VecDeque;

use rustc_hash::FxHashMap;

use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    Arm, Block, Built, Call, CallExit, Evaluation, Field, Kind, Numeric, Term, Test, Var,
};
use crate::octagon::Bound;

use super::counted_result::Length;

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
pub(super) struct Extents(FxHashMap<(usize, usize), Option<[Var; 2]>>);

impl Extents {
    pub(super) fn at(&self, function: usize, expr: usize) -> Option<[Var; 2]> {
        self.0.get(&(function, expr)).copied().flatten()
    }
}

pub(super) fn solve(
    numeric: &Numeric,
    lengths: &[Option<Length>],
    callers: &[Vec<usize>],
    loops: &[Option<super::steps::Loop>],
) -> Extents {
    let count = numeric.functions.len();
    let mut flow = Flow {
        numeric,
        loops,
        lengths,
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
    while let Some(at) = flow.queue.pop_front() {
        flow.queued[at] = false;
        let scan = flow.scan(at, false);
        for (callee, args) in scan.calls {
            flow.enter(callee, args);
        }
        if let Some(result) = scan.result
            && join(&mut flow.returns[at], result)
        {
            for &caller in &callers[at] {
                flow.schedule(caller);
            }
        }
    }
    Extents(
        (0..count)
            .filter(|&at| {
                matches!(&numeric.functions[at].evaluation,
            Evaluation::Body(body) if super::walk::reads_coordinates(body))
            })
            .flat_map(|at| flow.scan(at, true).observed.0)
            .collect(),
    )
}

struct Flow<'a> {
    numeric: &'a Numeric,
    loops: &'a [Option<super::steps::Loop>],
    lengths: &'a [Option<Length>],
    entries: Vec<Option<Vec<Value>>>,
    returns: Vec<Option<Value>>,
    queue: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Flow<'_> {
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
            value.locate(Some(Path::argument(arg)));
        }
        let mut read = Read {
            at,
            flow: self,
            scan: Scan::default(),
            recording,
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
    observed: Extents,
    result: Option<Value>,
}

struct Read<'a, 'flow> {
    at: usize,
    flow: &'a Flow<'flow>,
    scan: Scan,
    recording: bool,
    scope: Vec<Value>,
}

impl Read<'_, '_> {
    fn block(&mut self, block: &Block, result: Option<&Path>) -> Option<Value> {
        let level = self.scope.len();
        let computed = self.statements(block, result);
        self.scope.truncate(level);
        computed
    }

    fn statements(&mut self, block: &Block, result: Option<&Path>) -> Option<Value> {
        for statement in &block.statements {
            let path = Path::local(statement.site);
            let value = self.term(&statement.term, Some(&path))?;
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
            if let Some(value) = self.block(&arm.body, path) {
                if value.zero && matches!(arm.test, Test::Empty) && empty.is_none() {
                    empty = Some(value);
                } else {
                    join(&mut found, value);
                }
            }
            self.scope.truncate(level);
        }
        // With a zero dimension, any product containing it is zero.
        // Prefer the other arm's extent. While its callee has no result
        // yet, use a matching extent in scope on the recursive edge.
        if let Some(mut value) = empty {
            if let Some(factor) = &self.scope[on].origin
                && let Some(product) = found
                    .iter()
                    .chain(self.scope.iter().rev())
                    .filter_map(|v| v.product.as_ref())
                    .find(|p| p.factors.contains(factor))
            {
                value.product = Some(product.clone());
            }
            join(&mut found, value);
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
        self.call_body(call)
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

    fn call_body(&mut self, call: &Call) -> Option<Value> {
        let args: Vec<_> = call.args.iter().map(|&arg| &self.scope[arg]).collect();
        match &self.flow.numeric.functions[call.callee].evaluation {
            Evaluation::Capped(_) => return Some(args[0].clone()),
            Evaluation::Known(bounds) => return (!bounds.is_nothing()).then(Value::default),
            Evaluation::Operation(..) => return Some(Value::default()),
            Evaluation::Body(_) => {}
        }
        if !self.recording {
            self.scan.calls.push((
                call.callee,
                call_entry(&args, self.flow.loops[call.callee].as_ref()),
            ));
        }
        // Use an exact product immediately, even before recursive calls
        // return. An ordinary count says nothing about element lengths.
        if let Some(length) = &self.flow.lengths[call.callee]
            && let Some(same) =
                length.equal_argument(|param| args[param].zero.then_some(Bound::from(0)))
            && let Some(product) = &args[same].product
        {
            return Some(Value {
                product: Some(product.clone()),
                ..Value::default()
            });
        }
        self.flow.returns[call.callee].as_ref().map(|result| {
            result.map_products(0, &|path| {
                let Root::Argument(at) = path.root else {
                    return None;
                };
                let value = path
                    .slots
                    .iter()
                    .fold(args[at].clone(), |value, &slot| value.field(slot));
                value.origin
            })
        })
    }

    fn observe(&mut self, expr: usize, value: Var) {
        if !self.recording {
            return;
        }
        let factors = self.scope[value].product.as_ref().and_then(|product| {
            let find = |factor: &Path| {
                self.scope
                    .iter()
                    .position(|v| v.origin.as_ref() == Some(factor))
            };
            Some([find(&product.factors[0])?, find(&product.factors[1])?])
        });
        self.scan
            .observed
            .0
            .entry((self.at, expr))
            .and_modify(|stored| {
                if *stored != factors {
                    *stored = None;
                }
            })
            .or_insert(factors);
    }
}

fn call_entry(args: &[&Value], stepping: Option<&super::steps::Loop>) -> Vec<Value> {
    // A dimension may also be passed as a countdown. Prefer the
    // unchanged argument so the product survives the recursive edge.
    let rename = |factor: &Path| {
        args.iter()
            .enumerate()
            .filter_map(|(at, value)| Some((at, value.points_to(factor, &Path::argument(at))?)))
            .min_by_key(|(at, _)| !stepping.is_some_and(|s| s.stable(*at)))
            .map(|(_, path)| path)
    };
    args.iter()
        .map(|arg| arg.map_products(0, &rename))
        .collect()
}
