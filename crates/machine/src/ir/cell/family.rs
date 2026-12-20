//! The objects each cell or buffer value can be, found before any routine
//! is written, so that an object is given up by code that knows what it
//! holds. Enter through [`Families::of`].
//!
//! A family is a set of the types that are built: one type, the members of
//! a slot type, or what a leaf holds where objects built alike hold objects
//! of several types there. It is read from the classes of the values that
//! build and read objects, in one walk over those instructions. A family is
//! closed: every cell of one is built by an [`Op::Cell`] of one of its
//! types or laid out before the program runs and never freed.
//!
//! A cell built in a region is not counted, and never given up alone, so
//! its family does not list its shape.
//!
//! A value of a family of several types may be any of their objects, so
//! one tag can be built of two shapes, and a buffer hold one of several
//! elements. Such objects say which in their header: their variant,
//! numbered among every type that shares a family with theirs.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{Class, FunctionId, Op, Program, ShapeId, TypeId, ValueId};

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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Leaf {
    Any(ShapeId, u32),
    Field(Built, u32),
}

/// The family of every cell and buffer value of a program.
pub(in crate::ir) struct Families {
    of_value: Vec<Option<Family>>,
    /// Ordered by tag, then shape.
    built: Vec<BTreeSet<Built>>,
    children: Vec<BTreeMap<Leaf, Family>>,
    elements: Vec<BTreeSet<ShapeId>>,
    /// The cells and elements of every type sharing a family with one of
    /// each family's, whose order numbers the variants.
    alike: Vec<std::rc::Rc<Held>>,
    /// The types each family's objects may be, in order.
    members: Vec<Members>,
    list_forms: Vec<Option<super::super::ListForm>>,
}

/// What the objects of some types are built as and written with.
#[derive(Default)]
struct Held {
    built: BTreeSet<Built>,
    elements: BTreeSet<ShapeId>,
}

impl Families {
    /// `regional` says which functions build their cells in a region.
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
        self.children[family.0]
            .get(&Leaf::Any(shape, index))
            .copied()
    }

    /// A destination can hold a counted buffer and a regional buffer at
    /// the same offset in different constructors of the same shape.
    pub(super) fn field(&self, family: Family, built: Built, index: u32) -> Option<Family> {
        self.children[family.0]
            .get(&Leaf::Field(built, index))
            .copied()
    }

    pub(in crate::ir) fn list_form(&self, family: Family) -> Option<super::super::ListForm> {
        self.list_forms[family.index()]
    }

    /// The shapes of the elements written to a family's buffers, in order.
    pub(in crate::ir) fn elements(&self, family: Family) -> impl Iterator<Item = ShapeId> + '_ {
        self.elements[family.0].iter().copied()
    }

    /// The shapes of the elements written to the buffers of every type
    /// sharing a family with one of `family`'s, in the order that numbers
    /// their variants.
    pub(in crate::ir) fn elements_alike(
        &self,
        family: Family,
    ) -> impl Iterator<Item = ShapeId> + '_ {
        self.alike[family.0].elements.iter().copied()
    }

    /// The cells a family's own cells are built as, holding fields.
    pub(in crate::ir) fn built(&self, family: Family) -> impl Iterator<Item = Built> + '_ {
        self.built[family.0].iter().copied()
    }

    /// Which of the shapes its tag is built as a cell is, among every type
    /// sharing a family with one of `family`'s: zero where it is the only
    /// one.
    pub(in crate::ir) fn variant(&self, family: Family, built: Built) -> u64 {
        let before = self.alike[family.0]
            .built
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

    pub(in crate::ir) fn contains(&self, family: Family, ty: TypeId) -> bool {
        self.members[family.index()].contains(&ty)
    }

    /// The families an object of `family` may also be a value of: those
    /// with a type of its own, itself among them.
    pub(in crate::ir) fn overlapping(&self, family: Family) -> impl Iterator<Item = Family> + '_ {
        let own = &self.members[family.0];
        self.all()
            .filter(move |other| self.members[other.0].iter().any(|ty| own.contains(ty)))
    }

    pub(in crate::ir) fn all(&self) -> impl Iterator<Item = Family> + use<> {
        (0..self.built.len()).map(Family)
    }
}

/// The types an object may be, each one that is built, in order.
type Members = Vec<TypeId>;

/// What each type that is built is built as, written with, and holds at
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

    /// The types a value of `class` may be an object of.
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
                let class = p.class(results[0]);
                if counted && !fields.is_empty() {
                    for ty in self.members(class) {
                        self.held[ty.index()].built.insert(Built { tag, shape });
                    }
                }
                self.leaves(class, shape, Some(tag), p.values(fields));
            }
            Op::CellField { cell, index, shape }
            | Op::BufferField {
                buffer: cell,
                index,
                shape,
                ..
            } => self.child(p.class(cell), Leaf::Any(shape, index), p.class(results[0])),
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                self.write(p.values(operands), 3, shape);
            }
            Op::BufferReplace { operands, shape } => self.write(p.values(operands), 4, shape),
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

    fn concat(&mut self, parts: &[ValueId], result: ValueId, shape: ShapeId) {
        self.store(self.p.class(result), shape);
        for part in parts.as_chunks::<3>().0 {
            let class = self.p.class(part[0]);
            if class.is_buffer() {
                self.store(class, shape);
            }
        }
    }

    /// A buffer written with an element of `shape`, whose leaves follow
    /// the first `skip` operands.
    fn write(&mut self, operands: &[ValueId], skip: usize, shape: ShapeId) {
        let class = self.p.class(operands[0]);
        self.store(class, shape);
        self.leaves(class, shape, None, &operands[skip..]);
    }

    /// That objects of `parent` and `shape` hold `values` at their leaves.
    fn leaves(&mut self, parent: Class, shape: ShapeId, tag: Option<u32>, values: &[ValueId]) {
        for (index, &value) in (0..).zip(values) {
            let class = self.p.class(value);
            self.child(parent, Leaf::Any(shape, index), class);
            if let Some(tag) = tag {
                self.child(parent, Leaf::Field(Built { tag, shape }, index), class);
            }
        }
    }

    /// That elements of `shape` are written to the buffers of `class`.
    fn store(&mut self, class: Class, shape: ShapeId) {
        for ty in self.members(class) {
            self.held[ty.index()].elements.insert(shape);
        }
    }

    /// That objects of `parent` hold a `class` at `leaf`.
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

    /// Number the families of the values the program has, in the order
    /// first met, then the families their leaves hold.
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

    /// What an object of any of `members` may hold at each leaf.
    fn leaves_of(&self, members: &[TypeId]) -> BTreeMap<Leaf, BTreeSet<TypeId>> {
        let mut leaves: BTreeMap<_, BTreeSet<TypeId>> = BTreeMap::new();
        for ty in members {
            for (leaf, held) in &self.children[ty.index()] {
                leaves.entry(*leaf).or_default().extend(held);
            }
        }
        leaves
    }

    /// What the objects of `members` together are built as and written
    /// with.
    fn held_by(&self, members: &[TypeId]) -> Held {
        let mut held = Held::default();
        for ty in members {
            held.built.extend(&self.held[ty.index()].built);
            held.elements.extend(&self.held[ty.index()].elements);
        }
        held
    }
}

/// The families met so far, each a set of types, in the order first met.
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

/// The types grouped so that every family's types are in one group.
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

    /// The group of `ty`, as an index into [`Alike::groups`].
    fn group(&self, ty: TypeId) -> usize {
        self.parent[ty.index()]
    }

    /// The types of each group, by the number of its first type: none for
    /// a number that is no group's.
    fn groups(&self) -> Vec<Members> {
        let mut groups = vec![Vec::new(); self.parent.len()];
        for (at, &root) in self.parent.iter().enumerate() {
            groups[root].push(TypeId::at(at));
        }
        groups
    }
}
