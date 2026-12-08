//! The objects each cell or buffer value can be, found before any routine
//! is written, so that an object is given up by code that knows what it
//! holds. Enter through [`Families::of`].
//!
//! A family is a type of cells or of buffers, read from the classes of the
//! values that build and read them, joined with another where the two must
//! be given up by one routine: where objects of one family and shape hold
//! objects of two types at one leaf. A family is closed: every cell of one
//! is built by an [`Op::Cell`] of its type or laid out before the program
//! runs and never freed.
//!
//! A cell built in a region is not counted, and never given up alone, so
//! its family does not list its shape.
//!
//! One type can be two source types' cells, where a slot of a sum held by
//! value carries both, so one tag can be built of two shapes. Such cells
//! say which in their header: their variant.
//!
//! A buffer's family lists the shapes of the elements written to its
//! buffers.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{Class, FunctionId, Op, Program, ShapeId, ValueId};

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

/// The family of every type of cells and of buffers in a program.
pub(in crate::ir) struct Families {
    of_value: Vec<Option<Family>>,
    /// Ordered by tag, then shape, which numbers the variants.
    built: Vec<BTreeSet<Built>>,
    children: Vec<BTreeMap<(ShapeId, u32), Family>>,
    elements: Vec<BTreeSet<ShapeId>>,
}

impl Families {
    /// `regional` says which functions build their cells in a region.
    pub(in crate::ir) fn of(p: &Program, regional: &dyn Fn(FunctionId) -> bool) -> Self {
        let mut join = Join::new(p.type_ids().count());
        for (id, function) in p.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            let counted = !regional(id);
            for (op, results) in p.walk_within(body) {
                join.op(p, *op, results, counted);
            }
        }
        join.finish(p)
    }

    /// The family of `value`, a cell or a buffer.
    pub(in crate::ir) fn of_value(&self, value: ValueId) -> Family {
        self.of_value[value.index()].expect("a cell or buffer value has a family")
    }

    /// The family of `value`, where it is a cell or a buffer.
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

    /// The shapes of the elements written to a family's buffers, in order.
    pub(in crate::ir) fn elements(&self, family: Family) -> impl Iterator<Item = ShapeId> + '_ {
        self.elements[family.0].iter().copied()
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

/// A union-find over types whose classes each record the cells built in
/// them, the shapes of the elements written to them, and a class per leaf
/// of what they hold. Joining two joins their leaves.
struct Join {
    parent: Vec<usize>,
    built: Vec<BTreeSet<Built>>,
    elements: Vec<BTreeSet<ShapeId>>,
    children: Vec<BTreeMap<(ShapeId, u32), usize>>,
}

impl Join {
    fn new(types: usize) -> Self {
        Self {
            parent: (0..types).collect(),
            built: vec![BTreeSet::new(); types],
            elements: vec![BTreeSet::new(); types],
            children: vec![BTreeMap::new(); types],
        }
    }

    fn op(&mut self, p: &Program, op: Op, results: &[ValueId], counted: bool) {
        match op {
            Op::Cell { tag, fields, shape } => {
                let ty = object_type(p.class(results[0]));
                if counted && !fields.is_empty() {
                    let root = self.find(ty);
                    self.built[root].insert(Built { tag, shape });
                }
                self.leaves(p, ty, shape, p.values(fields));
            }
            Op::CellField { cell, index, shape }
            | Op::BufferField {
                buffer: cell,
                index,
                shape,
                ..
            } => {
                let ty = object_type(p.class(cell));
                self.child(ty, (shape, index), p.class(results[0]));
            }
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                self.write(p, p.values(operands), 3, shape);
            }
            Op::BufferReplace { operands, shape } => self.write(p, p.values(operands), 4, shape),
            Op::BufferRoom { shape, .. } => self.store(object_type(p.class(results[0])), shape),
            Op::BufferMove { operands, shape } => {
                self.store(object_type(p.class(p.values(operands)[0])), shape);
            }
            Op::BufferPrepend { operands, shape } | Op::BufferExtend { operands, shape } => {
                let operands = p.values(operands);
                let ty = object_type(p.class(operands[0]));
                self.union(ty, object_type(p.class(operands[3])));
                self.store(ty, shape);
            }
            _ => {}
        }
    }

    /// A buffer written with an element of `shape`, whose leaves follow
    /// the first `skip` operands.
    fn write(&mut self, p: &Program, operands: &[ValueId], skip: usize, shape: ShapeId) {
        let ty = object_type(p.class(operands[0]));
        self.store(ty, shape);
        self.leaves(p, ty, shape, &operands[skip..]);
    }

    /// That objects of type `parent` and `shape` hold `values` at their
    /// leaves.
    fn leaves(&mut self, p: &Program, parent: usize, shape: ShapeId, values: &[ValueId]) {
        for (index, &value) in (0..).zip(values) {
            self.child(parent, (shape, index), p.class(value));
        }
    }

    /// That elements of `shape` are written to the buffers of type `ty`.
    fn store(&mut self, ty: usize, shape: ShapeId) {
        let root = self.find(ty);
        self.elements[root].insert(shape);
    }

    /// That objects of type `parent` hold a `class` at `leaf`.
    fn child(&mut self, parent: usize, leaf: (ShapeId, u32), class: Class) {
        if !class.is_object() {
            return;
        }
        let child = object_type(class);
        let root = self.find(parent);
        match self.children[root].get(&leaf) {
            Some(&existing) => self.union(existing, child),
            None => {
                self.children[root].insert(leaf, child);
            }
        }
    }

    fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }

    fn union(&mut self, a: usize, b: usize) {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            let (a, b) = (self.find(a), self.find(b));
            if a == b {
                continue;
            }
            self.parent[b] = a;
            let built = std::mem::take(&mut self.built[b]);
            self.built[a].extend(built);
            let elements = std::mem::take(&mut self.elements[b]);
            self.elements[a].extend(elements);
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

    /// Number the families of the objects the program has, in the order
    /// first met, then the families their leaves hold.
    fn finish(mut self, p: &Program) -> Families {
        let mut number = BTreeMap::new();
        let mut order = Vec::new();
        let of_value = (0..p.values_count())
            .map(|at| {
                let class = p.class(ValueId::at(at));
                class
                    .is_object()
                    .then(|| self.number(&mut number, &mut order, object_type(class)))
            })
            .collect();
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
        let mut elements = Vec::with_capacity(order.len());
        for &root in &order {
            built.push(std::mem::take(&mut self.built[root]));
            elements.push(std::mem::take(&mut self.elements[root]));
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
            elements,
        }
    }

    fn number(
        &mut self,
        number: &mut BTreeMap<usize, usize>,
        order: &mut Vec<usize>,
        ty: usize,
    ) -> Family {
        let root = self.find(ty);
        Family(*number.entry(root).or_insert_with(|| {
            order.push(root);
            order.len() - 1
        }))
    }
}

/// The type of a cell's or a buffer's class, as a node of the join.
fn object_type(class: Class) -> usize {
    class
        .object_type()
        .expect("a cell's or a buffer's class")
        .index()
}
