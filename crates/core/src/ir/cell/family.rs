//! The cells each cell or buffer value can be, found before any routine is
//! written, so that a cell is given up by code that knows its fields.
//! Enter through [`Families::of`].
//!
//! Values that flow into one another (arguments and parameters, results,
//! branches, loops, fields and elements) are joined, as type inference
//! joins types, into a family. A family is closed: the validator lets no
//! cell in from outside, so every cell of one is built by an [`Op::Cell`]
//! in it or laid out before the program runs and never freed.
//!
//! A cell built in a region is not counted, and never given up alone, so
//! its family does not list its shape.
//!
//! A family usually holds one type's cells, but a by-value union can carry
//! two types' cells in one value, so one tag can be built of two shapes.
//! Such cells say which in their header: their variant. The cells held in
//! buffers are one family, since a buffer's descriptor serves every buffer
//! of its element's shape.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{Class, Exit, FunctionId, Op, Program, RegionId, ShapeId, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::ir) struct Family(usize);

impl Family {
    pub(in crate::ir) const fn index(self) -> usize {
        self.0
    }
}

/// A cell a family's cells may be built as: a constructor's tag and the
/// shape of its fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::ir) struct Built {
    pub tag: u32,
    pub shape: ShapeId,
}

/// The family of every cell and buffer value of a program.
pub(in crate::ir) struct Families {
    of_value: Vec<Option<Family>>,
    /// Ordered by tag, then shape, which numbers the variants.
    built: Vec<BTreeSet<Built>>,
    children: Vec<BTreeMap<(ShapeId, u32), Family>>,
    held: Option<Family>,
}

impl Families {
    /// `regional` says which functions build their cells in a region.
    pub(in crate::ir) fn of(p: &Program, regional: &dyn Fn(FunctionId) -> bool) -> Self {
        let mut walk = Walk {
            p,
            join: Join::with_values(p),
            results: BTreeMap::new(),
            counted: true,
        };
        for (id, function) in p.functions.iter_enumerated() {
            if let Some(body) = function.body() {
                walk.counted = !regional(id);
                let exits = Exits {
                    function: id,
                    yields: &[],
                    repeats: None,
                };
                walk.region(body, exits);
            }
        }
        let held = walk.join.hold_elements(p);
        walk.join.finish(p, held)
    }

    /// The family of `value`, a cell or a buffer.
    pub(in crate::ir) fn of_value(&self, value: ValueId) -> Family {
        self.of_value[value.index()].expect("a cell or buffer value has a family")
    }

    /// The family of `value`, where it is a cell or a buffer the program
    /// walks to.
    pub(in crate::ir) fn find(&self, value: ValueId) -> Option<Family> {
        self.of_value[value.index()]
    }

    /// The family of what leaf `index` of an object of `shape` in `family`
    /// holds, where the program reads or builds one: a cell or buffer leaf
    /// nothing reads or builds holds only objects laid out before the
    /// program runs.
    pub(in crate::ir) fn child(
        &self,
        family: Family,
        shape: ShapeId,
        index: u32,
    ) -> Option<Family> {
        self.children[family.0].get(&(shape, index)).copied()
    }

    /// The family of every cell a buffer holds, where any does.
    pub(in crate::ir) const fn held(&self) -> Option<Family> {
        self.held
    }

    /// The cells a family's own cells are built as, holding fields.
    pub(in crate::ir) fn built(&self, family: Family) -> impl Iterator<Item = Built> + '_ {
        self.built[family.0].iter().copied()
    }

    /// Which of the shapes its family builds its tag as a cell is: zero
    /// where it is the only one.
    pub(in crate::ir) fn variant(&self, family: Family, built: Built) -> u64 {
        let before = self.built[family.0]
            .range(..built)
            .filter(|other| other.tag == built.tag)
            .count();
        u64::try_from(before).expect("a variant fits a word")
    }

    /// Whether `built` shares its tag with another shape of its family.
    pub(in crate::ir) fn has_variants(&self, family: Family, built: Built) -> bool {
        self.built[family.0]
            .iter()
            .filter(|other| other.tag == built.tag)
            .nth(1)
            .is_some()
    }

    pub(in crate::ir) fn greatest_variant(&self) -> u64 {
        self.all()
            .flat_map(|family| self.built(family).map(move |built| (family, built)))
            .map(|(family, built)| self.variant(family, built))
            .max()
            .unwrap_or(0)
    }

    pub(in crate::ir) fn all(&self) -> impl Iterator<Item = Family> + use<> {
        (0..self.built.len()).map(Family)
    }
}

/// Where a region's values go when it ends.
#[derive(Clone, Copy)]
struct Exits<'a> {
    function: FunctionId,
    /// The results of the branch whose arm this is.
    yields: &'a [ValueId],
    /// The innermost loop's parameters and results.
    repeats: Option<(&'a [ValueId], &'a [ValueId])>,
}

struct Walk<'a> {
    p: &'a Program,
    join: Join,
    results: BTreeMap<FunctionId, Vec<usize>>,
    /// Whether the function walked builds counted cells.
    counted: bool,
}

impl<'a> Walk<'a> {
    fn region(&mut self, region: RegionId, exits: Exits<'a>) {
        let p = self.p;
        for (op, results) in p.walk(region) {
            self.op(*op, results, exits);
        }
        let Some(terminator) = p.region(region).terminator else {
            return;
        };
        let values = p.values(terminator.values);
        match terminator.exit {
            Exit::Yield => self.join_all(values, exits.yields),
            Exit::Continue => {
                let (params, _) = exits.repeats.expect("a continue is within a loop");
                self.join_all(values, params);
            }
            Exit::Break => {
                let (_, results) = exits.repeats.expect("a break is within a loop");
                self.join_all(values, results);
            }
            Exit::Return => {
                let returned = self.returned(exits.function);
                for (&value, node) in values.iter().zip(returned) {
                    self.join_value(value, node);
                }
            }
            Exit::TailCall(callee) => {
                self.call(callee, values, &[]);
                let returned = self.returned(exits.function);
                let classes = p.signature(p.function(callee).returns.classes());
                for ((mine, theirs), &class) in
                    returned.into_iter().zip(self.returned(callee)).zip(classes)
                {
                    if is_object(class) {
                        self.join.union(mine, theirs);
                    }
                }
            }
        }
    }

    fn op(&mut self, op: Op, results: &'a [ValueId], exits: Exits<'a>) {
        let p = self.p;
        match op {
            Op::Cell { tag, fields, shape } => {
                let cell = results[0].index();
                if self.counted && !fields.is_empty() {
                    self.join.build(cell, Built { tag, shape });
                }
                self.leaves(cell, shape, p.values(fields));
            }
            Op::CellField { cell, index, shape }
            | Op::BufferField {
                buffer: cell,
                index,
                shape,
                ..
            } if is_object(p.class(results[0])) => {
                let leaf = self.join.child(cell.index(), shape, index);
                self.join_value(results[0], leaf);
            }
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                self.write(operands, 3, shape, results);
            }
            Op::BufferReplace { operands, shape } => self.write(operands, 4, shape, results),
            Op::BufferMove { operands, .. }
            | Op::BufferPrepend { operands, .. }
            | Op::BufferExtend { operands, .. } => {
                let operands = p.values(operands);
                for &value in operands.iter().chain(results) {
                    self.join_value(value, operands[0].index());
                }
            }
            Op::Convert { value } => self.join_value(results[0], value.index()),
            Op::Call { function, args } => self.call(function, p.values(args), results),
            Op::If { .. } | Op::Loop { .. } => self.nest(op, results, exits),
            _ => {}
        }
    }

    /// The regions of a branch or a loop, which pass their values to
    /// `results`.
    fn nest(&mut self, op: Op, results: &'a [ValueId], exits: Exits<'a>) {
        let p = self.p;
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let arms = Exits {
                    yields: results,
                    ..exits
                };
                self.region(then_region, arms);
                self.region(else_region, arms);
            }
            Op::Loop { initial, body } => {
                let params = p.values(p.region(body).params);
                self.join_all(p.values(initial), params);
                let repeats = Exits {
                    yields: &[],
                    repeats: Some((params, results)),
                    ..exits
                };
                self.region(body, repeats);
            }
            _ => unreachable!("only a branch or a loop holds regions"),
        }
    }

    /// A buffer written with an element of `shape`, whose leaves follow
    /// the first `skip` operands.
    fn write(
        &mut self,
        operands: super::super::Range,
        skip: usize,
        shape: ShapeId,
        results: &[ValueId],
    ) {
        let operands = self.p.values(operands);
        let buffer = operands[0].index();
        self.join_value(results[0], buffer);
        self.leaves(buffer, shape, &operands[skip..]);
    }

    /// Join each object among `values`, the leaves of an object of `shape`
    /// at `node`, with what its leaf holds.
    fn leaves(&mut self, node: usize, shape: ShapeId, values: &[ValueId]) {
        for (index, &value) in values.iter().enumerate() {
            if is_object(self.p.class(value)) {
                let index = u32::try_from(index).expect("a leaf index fits 32 bits");
                let leaf = self.join.child(node, shape, index);
                self.join_value(value, leaf);
            }
        }
    }

    fn call(&mut self, function: FunctionId, args: &[ValueId], results: &[ValueId]) {
        let p = self.p;
        let Some(body) = p.function(function).body() else {
            assert!(
                !args.iter().chain(results).any(|&v| is_object(p.class(v))),
                "a cell or buffer never crosses to an external function"
            );
            return;
        };
        self.join_all(args, p.values(p.region(body).params));
        let returned = self.returned(function);
        for (&value, node) in results.iter().zip(returned) {
            self.join_value(value, node);
        }
    }

    /// A node for each result of `function`.
    fn returned(&mut self, function: FunctionId) -> Vec<usize> {
        let p = self.p;
        let classes = p.signature(p.function(function).returns.classes());
        let join = &mut self.join;
        self.results
            .entry(function)
            .or_insert_with(|| classes.iter().map(|&class| join.node(class)).collect())
            .clone()
    }

    fn join_all(&mut self, from: &[ValueId], to: &[ValueId]) {
        for (&from, &to) in from.iter().zip(to) {
            self.join_value(from, to.index());
        }
    }

    fn join_value(&mut self, value: ValueId, node: usize) {
        if is_object(self.p.class(value)) {
            self.join.union(value.index(), node);
        }
    }
}

fn is_cell_leaf(p: &Program, shape: ShapeId, index: u32) -> bool {
    let index = usize::try_from(index).expect("a leaf index fits the host");
    p.shaped(shape)[index].is_cell()
}

const fn is_object(class: Class) -> bool {
    matches!(class, Class::Cell(_) | Class::Buffer(_))
}

/// A union-find whose classes each record the cells built in them and a
/// class per leaf of what they hold. Joining two joins their leaves.
struct Join {
    parent: Vec<usize>,
    buffer: Vec<bool>,
    built: Vec<BTreeSet<Built>>,
    children: Vec<BTreeMap<(ShapeId, u32), usize>>,
}

impl Join {
    /// A node for each value, its own index.
    fn with_values(p: &Program) -> Self {
        let mut join = Self {
            parent: Vec::new(),
            buffer: Vec::new(),
            built: Vec::new(),
            children: Vec::new(),
        };
        for at in 0..p.values_count() {
            join.node(p.class(ValueId::at(at)));
        }
        join
    }

    fn node(&mut self, class: Class) -> usize {
        let node = self.parent.len();
        self.parent.push(node);
        self.buffer.push(class.is_buffer());
        self.built.push(BTreeSet::new());
        self.children.push(BTreeMap::new());
        node
    }

    fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }

    fn build(&mut self, node: usize, built: Built) {
        let root = self.find(node);
        self.built[root].insert(built);
    }

    fn child(&mut self, node: usize, shape: ShapeId, index: u32) -> usize {
        let root = self.find(node);
        if let Some(&child) = self.children[root].get(&(shape, index)) {
            return child;
        }
        // Its class is joined in from the values that reach it.
        let child = self.node(Class::Cell(super::super::TypeId::ERASED));
        self.children[root].insert((shape, index), child);
        child
    }

    fn union(&mut self, a: usize, b: usize) {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            let (a, b) = (self.find(a), self.find(b));
            if a == b {
                continue;
            }
            self.parent[b] = a;
            self.buffer[a] |= self.buffer[b];
            let built = std::mem::take(&mut self.built[b]);
            self.built[a].extend(built);
            for (key, child) in std::mem::take(&mut self.children[b]) {
                match self.children[a].get(&key) {
                    Some(&existing) => pending.push((existing, child)),
                    None => {
                        self.children[a].insert(key, child);
                    }
                }
            }
        }
    }

    /// Join every cell a buffer holds into one family, returning its node.
    fn hold_elements(&mut self, p: &Program) -> Option<usize> {
        let mut held = None;
        loop {
            let mut joined = false;
            for node in 0..self.parent.len() {
                if self.find(node) != node || !self.buffer[node] {
                    continue;
                }
                let cells: Vec<usize> = self.children[node]
                    .iter()
                    .filter(|&(&(shape, index), _)| is_cell_leaf(p, shape, index))
                    .map(|(_, &child)| child)
                    .collect();
                for cell in cells {
                    let into = *held.get_or_insert(cell);
                    if self.find(into) != self.find(cell) {
                        self.union(into, cell);
                        joined = true;
                    }
                }
            }
            if !joined {
                return held;
            }
        }
    }

    /// Number the classes that hold any object, in the order first met.
    fn finish(mut self, p: &Program, held: Option<usize>) -> Families {
        let mut number = BTreeMap::new();
        let mut order = Vec::new();
        let of_value = (0..p.values_count())
            .map(|at| {
                is_object(p.class(ValueId::at(at)))
                    .then(|| self.number(&mut number, &mut order, at))
            })
            .collect();
        let held = held.map(|node| self.number(&mut number, &mut order, node));
        let mut next = 0;
        while let Some(&root) = order.get(next) {
            next += 1;
            let children: Vec<usize> = self.children[root].values().copied().collect();
            for child in children {
                self.number(&mut number, &mut order, child);
            }
        }
        let mut built = Vec::with_capacity(order.len());
        let mut children = Vec::with_capacity(order.len());
        for &root in &order {
            built.push(std::mem::take(&mut self.built[root]));
            let leaves = std::mem::take(&mut self.children[root]);
            let leaves = leaves
                .into_iter()
                .map(|(key, child)| (key, Family(number[&self.find(child)])))
                .collect();
            children.push(leaves);
        }
        Families {
            of_value,
            built,
            children,
            held,
        }
    }

    fn number(
        &mut self,
        number: &mut BTreeMap<usize, usize>,
        order: &mut Vec<usize>,
        node: usize,
    ) -> Family {
        let root = self.find(node);
        Family(*number.entry(root).or_insert_with(|| {
            order.push(root);
            order.len() - 1
        }))
    }
}
