//! Finds which objects each cell or buffer value can be, so that a release
//! routine only handles the fields its objects can have. Enter through
//! [`Families::of`].
//!
//! A family is a set of types that the program builds: a single type, the
//! members of a slot type, or the types that a leaf can hold. A leaf can hold
//! several types if objects of the same shape are built with different ones.
//! Families are read from the classes of the values that build and read
//! objects, in one walk over the program.
//!
//! A family is closed. Each of its cells was either built by an [`Op::Cell`] of
//! one of its types, or is a constant, which is never freed. Cells built in a
//! region are left out, because they have no count and are only released with
//! their region.
//!
//! If a family has several types, a value may be an object of any of them. Two
//! shapes can then have the same tag, and the elements of a buffer can have one
//! of several shapes. The object's header holds a variant that tells them
//! apart. Variants are numbered across all types that share a family, directly
//! or through other types.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{
    BufferInsertion, BufferReplacement, Class, FunctionId, Op, Program, ShapeId, TypeId, ValueId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::ir) struct Family(usize);

impl Family {
    pub(in crate::ir) const fn index(self) -> usize {
        self.0
    }
}

/// A kind of cell in a family: its constructor's tag and the shape of its
/// fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::ir) struct Built {
    pub tag: u32,
    pub shape: ShapeId,
}

type Leaf = (ShapeId, u32);

/// The family of every cell and buffer value in a program.
pub(in crate::ir) struct Families {
    of_value: Vec<Option<Family>>,
    built: Vec<BTreeSet<Built>>,
    children: Vec<BTreeMap<Leaf, Family>>,
    elements: Vec<BTreeSet<ShapeId>>,
    /// The cells and elements of all types in the same group as the family's.
    /// Their order gives the variants their numbers.
    alike: Vec<std::rc::Rc<Held>>,
    /// The types that the objects of each family may have, in order.
    members: Vec<Members>,
    list_forms: Vec<Option<super::super::ListForm>>,
}

/// The cells built as some types, and the elements written to their buffers.
#[derive(Default)]
struct Held {
    built: BTreeSet<Built>,
    elements: BTreeSet<ShapeId>,
}

impl Families {
    /// `regional` returns whether a function builds its cells in a region.
    pub(in crate::ir) fn of(p: &Program, regional: &dyn Fn(FunctionId) -> bool) -> Self {
        let mut types = Types::new(p);
        for (id, function) in p.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            let counted = !regional(id);
            for (op, results) in p.walk_within(body) {
                types.op(*op, results, counted);
            }
        }
        types.finish()
    }

    /// Returns the family of `value`, which must be a cell or a buffer.
    pub(in crate::ir) fn of_value(&self, value: ValueId) -> Family {
        self.of_value[value.index()].expect("a cell or buffer value has a family")
    }

    /// Returns the family of `value`, or `None` if it isn't a cell or a buffer.
    pub(in crate::ir) fn find(&self, value: ValueId) -> Option<Family> {
        self.of_value[value.index()]
    }

    /// Returns the family of the objects in leaf `index` of an object. It is
    /// `None` if the program never reads or builds such a leaf. Only constants
    /// are then in a cell or buffer leaf.
    pub(in crate::ir) fn child(
        &self,
        family: Family,
        shape: ShapeId,
        index: u32,
    ) -> Option<Family> {
        self.children[family.0].get(&(shape, index)).copied()
    }

    pub(in crate::ir) fn list_form(&self, family: Family) -> Option<super::super::ListForm> {
        self.list_forms[family.index()]
    }

    /// Returns the shapes of the elements written to the family's buffers, in
    /// order.
    pub(in crate::ir) fn elements(&self, family: Family) -> impl Iterator<Item = ShapeId> + '_ {
        self.elements[family.0].iter().copied()
    }

    /// Returns the shapes of the elements written to the buffers of every type
    /// in the family's group, in the order that numbers their variants.
    pub(in crate::ir) fn elements_alike(
        &self,
        family: Family,
    ) -> impl Iterator<Item = ShapeId> + '_ {
        self.alike[family.0].elements.iter().copied()
    }

    /// Returns the family's cells that have fields.
    pub(in crate::ir) fn built(&self, family: Family) -> impl Iterator<Item = Built> + '_ {
        self.built[family.0].iter().copied()
    }

    /// Returns the variant of `built`: its position among the cells with the
    /// same tag in the family's group. It is zero if there is only one.
    pub(in crate::ir) fn variant(&self, family: Family, built: Built) -> u64 {
        let before = self.alike[family.0]
            .built
            .range(..built)
            .filter(|other| other.tag == built.tag)
            .count();
        u64::try_from(before).expect("a variant fits a word")
    }

    /// Returns whether the family has another shape with the same tag.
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

    /// Returns the families that an object of `family` may also belong to:
    /// those that have a type in common with it, including itself.
    pub(in crate::ir) fn overlapping(&self, family: Family) -> impl Iterator<Item = Family> + '_ {
        let own = &self.members[family.0];
        self.all()
            .filter(move |other| self.members[other.0].iter().any(|ty| own.contains(ty)))
    }

    pub(in crate::ir) fn all(&self) -> impl Iterator<Item = Family> + use<> {
        (0..self.built.len()).map(Family)
    }
}

/// The types that an object may have, in order.
type Members = Vec<TypeId>;

/// The facts gathered for each type: its cells, its elements and the types in
/// each leaf.
struct Types<'a> {
    p: &'a Program,
    held: Vec<Held>,
    children: Vec<BTreeMap<Leaf, BTreeSet<TypeId>>>,
}

impl<'a> Types<'a> {
    fn new(p: &'a Program) -> Self {
        let count = p.type_ids().count();
        Self {
            p,
            held: (0..count).map(|_| Held::default()).collect(),
            children: vec![BTreeMap::new(); count],
        }
    }

    /// Returns the types that an object of `class` may have.
    fn members(&self, class: Class) -> Members {
        let Some(ty) = class.object_type() else {
            return Vec::new();
        };
        match &*self.p.type_(ty).members {
            [] => vec![ty],
            members => members.to_vec(),
        }
    }

    fn op(&mut self, op: Op, results: &[ValueId], counted: bool) {
        let p = self.p;
        match op {
            Op::Cell { tag, fields, shape } => {
                self.cell(p.class(results[0]), tag, shape, p.values(fields), counted);
            }
            Op::CellField { cell, index, shape }
            | Op::BufferField {
                buffer: cell,
                index,
                shape,
                ..
            } => self.child(p.class(cell), (shape, index), p.class(results[0])),
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                let write = BufferInsertion::read(p.values(operands));
                self.write(write.slice.buffer, write.fields, shape);
            }
            Op::BufferReplace { operands, shape } => {
                let write = BufferReplacement::read(p.values(operands));
                self.write(write.slice.buffer, write.fields, shape);
            }
            Op::BufferRoom { shape, .. } | Op::BufferRepeat { shape, .. } => {
                self.store(p.class(results[0]), shape);
            }
            Op::BufferConcat {
                operands, shape, ..
            } => {
                self.concat(p.values(operands), results[0], shape);
            }
            Op::BufferMove { operands, shape } | Op::BufferReserve { operands, shape } => {
                self.store(p.class(p.values(operands)[0]), shape);
            }
            Op::BufferPrepend { operands, shape } | Op::BufferExtend { operands, shape } => {
                let operands = p.values(operands);
                self.store(p.class(operands[0]), shape);
                self.store(p.class(operands[3]), shape);
            }
            _ => {}
        }
    }

    fn cell(&mut self, class: Class, tag: u32, shape: ShapeId, fields: &[ValueId], counted: bool) {
        if counted && !fields.is_empty() {
            for ty in self.members(class) {
                self.held[ty.index()].built.insert(Built { tag, shape });
            }
        }
        self.leaves(class, shape, fields);
    }

    fn concat(&mut self, parts: &[ValueId], result: ValueId, shape: ShapeId) {
        self.store(self.p.class(result), shape);
        for part in parts.as_chunks::<3>().0 {
            let class = self.p.class(part[0]);
            if class.is_buffer() {
                self.store(class, shape);
            }
        }
    }

    fn write(&mut self, buffer: ValueId, fields: &[ValueId], shape: ShapeId) {
        let class = self.p.class(buffer);
        self.store(class, shape);
        self.leaves(class, shape, fields);
    }

    /// Records that objects of `parent` with this shape hold `values`.
    fn leaves(&mut self, parent: Class, shape: ShapeId, values: &[ValueId]) {
        for (index, &value) in (0..).zip(values) {
            let class = self.p.class(value);
            self.child(parent, (shape, index), class);
        }
    }

    /// Records that elements of `shape` are written to buffers of `class`.
    fn store(&mut self, class: Class, shape: ShapeId) {
        for ty in self.members(class) {
            self.held[ty.index()].elements.insert(shape);
        }
    }

    /// Records that objects of `parent` hold a value of `class` at `leaf`.
    fn child(&mut self, parent: Class, leaf: Leaf, class: Class) {
        let held = self.members(class);
        if held.is_empty() {
            return;
        }
        for ty in self.members(parent) {
            self.children[ty.index()]
                .entry(leaf)
                .or_default()
                .extend(&held);
        }
    }

    /// Numbers the families in the order they are found: first those of the
    /// program's values, then those that their leaves hold.
    fn finish(self) -> Families {
        let p = self.p;
        let mut numbered = Numbered::default();
        let of_value = (0..p.values_count())
            .map(|at| {
                let class = p.class(ValueId::at(at));
                class
                    .is_object()
                    .then(|| numbered.family(self.members(class)))
            })
            .collect();
        let mut children = Vec::new();
        while let Some(members) = numbered.order.get(children.len()).cloned() {
            let leaves = self
                .leaves_of(&members)
                .into_iter()
                .map(|(leaf, held)| (leaf, numbered.family(held.into_iter().collect())))
                .collect();
            children.push(leaves);
        }
        let order = numbered.order;
        let alike = Alike::of(p.type_ids().count(), &order);
        let shared: Vec<std::rc::Rc<Held>> = alike
            .groups()
            .iter()
            .map(|group| std::rc::Rc::new(self.held_by(group)))
            .collect();
        Families {
            list_forms: self.list_forms(&order),
            of_value,
            built: order.iter().map(|all| self.held_by(all).built).collect(),
            elements: order.iter().map(|all| self.held_by(all).elements).collect(),
            alike: order
                .iter()
                .map(|members| std::rc::Rc::clone(&shared[alike.group(members[0])]))
                .collect(),
            children,
            members: order,
        }
    }

    fn list_forms(&self, order: &[Members]) -> Vec<Option<super::super::ListForm>> {
        order
            .iter()
            .map(|members| match self.p.type_(members[0]).holds {
                super::super::Holds::Elements(form) => Some(form),
                super::super::Holds::Cells => None,
            })
            .collect()
    }

    /// Returns the types that each leaf of an object of any of `members` may
    /// hold.
    fn leaves_of(&self, members: &[TypeId]) -> BTreeMap<Leaf, BTreeSet<TypeId>> {
        let mut leaves: BTreeMap<_, BTreeSet<TypeId>> = BTreeMap::new();
        for ty in members {
            for (leaf, held) in &self.children[ty.index()] {
                leaves.entry(*leaf).or_default().extend(held);
            }
        }
        leaves
    }

    fn held_by(&self, members: &[TypeId]) -> Held {
        let mut held = Held::default();
        for ty in members {
            held.built.extend(&self.held[ty.index()].built);
            held.elements.extend(&self.held[ty.index()].elements);
        }
        held
    }
}

/// The families found so far, each a set of types, in the order they were
/// found.
#[derive(Default)]
struct Numbered {
    number: BTreeMap<Members, Family>,
    order: Vec<Members>,
}

impl Numbered {
    fn family(&mut self, members: Members) -> Family {
        if let Some(&family) = self.number.get(&members) {
            return family;
        }
        let family = Family(self.order.len());
        self.number.insert(members.clone(), family);
        self.order.push(members);
        family
    }
}

/// Groups of types, such that all types of a family are in the same group.
struct Alike {
    parent: Vec<usize>,
}

impl Alike {
    fn of(types: usize, families: &[Members]) -> Self {
        let mut alike = Self {
            parent: (0..types).collect(),
        };
        for members in families {
            for ty in &members[1..] {
                let (a, b) = (alike.root(members[0].index()), alike.root(ty.index()));
                alike.parent[a.max(b)] = a.min(b);
            }
        }
        for at in 0..types {
            alike.parent[at] = alike.root(at);
        }
        alike
    }

    fn root(&self, mut at: usize) -> usize {
        while self.parent[at] != at {
            at = self.parent[at];
        }
        at
    }

    /// Returns the group of `ty` as an index into [`Alike::groups`].
    fn group(&self, ty: TypeId) -> usize {
        self.parent[ty.index()]
    }

    /// Returns the types of each group, at the index of its first type. The
    /// other entries are empty.
    fn groups(&self) -> Vec<Members> {
        let mut groups = vec![Vec::new(); self.parent.len()];
        for (at, &root) in self.parent.iter().enumerate() {
            groups[root].push(TypeId::at(at));
        }
        groups
    }
}
