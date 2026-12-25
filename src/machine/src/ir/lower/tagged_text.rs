use std::collections::BTreeMap;

use barb::{CtorId, Facts, Program, TypeId};

use super::{COUNTED, Class, Storage, classes, counted, field_carried, peeled};
use crate::ir::data_layout::{StoredList, StoredLists};

pub(super) type DenseTags = BTreeMap<TypeId, DenseTag>;

pub(super) struct DenseTag {
    pub(super) places: BTreeMap<CtorId, Vec<usize>>,
    text: Vec<TextSlot>,
}

/// The positions of a slice's owner, start and length among the fields of a
/// value. In a type with several constructors, they need not be adjacent.
#[derive(Clone, Copy)]
pub(super) struct TextSlot {
    pub(super) owner: usize,
    pub(super) start: usize,
    pub(super) length: usize,
    pub(super) form: StoredList,
}

impl TextSlot {
    const fn at(self, base: usize) -> Self {
        Self {
            owner: base + self.owner,
            start: base + self.start,
            length: base + self.length,
            form: self.form,
        }
    }

    pub(super) fn contains(self, leaf: usize) -> bool {
        [self.owner, self.start, self.length].contains(&leaf)
    }
}

pub(super) struct Fields<'a> {
    pub(super) program: &'a Program,
    pub(super) facts: &'a Facts,
    pub(super) carries: &'a [Storage],
    pub(super) leaves: &'a [Class],
    pub(super) stored: &'a StoredLists,
    pub(super) tags: &'a DenseTags,
}

impl Fields<'_> {
    pub(super) fn nested(&self, ctor: CtorId, at: usize) -> Vec<TextSlot> {
        let mut slots = Vec::new();
        if self.stored.has_bounded() {
            self.flatten(self.program.fields(ctor)[at], 0, &mut slots);
        }
        slots
    }

    pub(super) fn arm(&self, ctor: CtorId) -> Vec<TextSlot> {
        let mut slots = Vec::new();
        self.fields(ctor, 0, &mut slots);
        slots
    }

    fn flatten(&self, ty: TypeId, base: usize, slots: &mut Vec<TextSlot>) {
        let Some(ty) = peeled(self.program, ty) else {
            return;
        };
        match self.carries[ty.index()] {
            Storage::Flat(_) => self.fields(self.program.ctor_at(ty, 0), base, slots),
            Storage::Tagged(_) => {
                if let Some(tag) = self.tags.get(&ty) {
                    slots.extend(tag.text.iter().map(|slot| slot.at(base)));
                }
            }
            _ => (),
        }
    }

    fn fields(&self, ctor: CtorId, mut base: usize, slots: &mut Vec<TextSlot>) {
        for (at, &ty) in self.program.fields(ctor).iter().enumerate() {
            let Some(carried) = field_carried(self.program, self.facts, self.carries, ctor, at)
            else {
                continue;
            };
            if let Some(form) = self.stored.field(ctor, at) {
                slots.push(TextSlot {
                    owner: base,
                    start: base + 1,
                    length: base + 2,
                    form,
                });
            } else {
                self.flatten(ty, base, slots);
            }
            base += classes(self.leaves, &carried).len();
        }
    }
}

impl DenseTag {
    pub(super) fn place(
        fields: &Fields<'_>,
        arms: &[CtorId],
        layouts: &[Vec<TextSlot>],
        classes: &mut Vec<Class>,
    ) -> Self {
        let shared = classes.len();
        let mut output = Self {
            places: BTreeMap::new(),
            text: Vec::new(),
        };
        for (&ctor, text) in arms.iter().zip(layouts) {
            let leaf_classes = fields.leaf_classes(ctor);
            let mut places = shared_places(&classes[..shared], &leaf_classes, text);
            for &slot in text {
                let base = classes.len();
                places[slot.owner] = base;
                places[slot.start] = base + 1;
                places[slot.length] = base + 2;
                classes.extend([leaf_classes[slot.owner], Class::Word, Class::Word]);
                output.text.push(TextSlot {
                    owner: base,
                    start: base + 1,
                    length: base + 2,
                    form: slot.form,
                });
            }
            output.places.insert(ctor, places);
        }
        output
    }
}

impl Fields<'_> {
    pub(super) fn leaf_classes(&self, ctor: CtorId) -> Vec<Class> {
        (0..self.program.fields(ctor).len())
            .filter_map(|at| field_carried(self.program, self.facts, self.carries, ctor, at))
            .flat_map(|carried| classes(self.leaves, &carried).to_vec())
            .collect()
    }
}

fn shared_places(shared: &[Class], classes: &[Class], text: &[TextSlot]) -> Vec<usize> {
    let mut scalars = 1;
    let mut managed: [usize; COUNTED] = std::array::from_fn(|kind| {
        shared
            .iter()
            .position(|&class| counted(class) == Some(kind))
            .unwrap_or(shared.len())
    });
    let mut places = vec![usize::MAX; classes.len()];
    for (leaf, class) in ordered_leaves(classes, text) {
        let next = counted(class).map_or(&mut scalars, |kind| &mut managed[kind]);
        places[leaf] = *next;
        *next += 1;
    }
    places
}

pub(super) fn ordered_leaves(classes: &[Class], text: &[TextSlot]) -> Vec<(usize, Class)> {
    let mut leaves: Vec<_> = classes
        .iter()
        .copied()
        .enumerate()
        .filter(|(leaf, _)| !text.iter().any(|slot| slot.contains(*leaf)))
        .collect();
    leaves.sort_by_key(|&(_, class)| {
        std::cmp::Reverse(if counted(class).is_none() {
            class.width().unwrap_or(64)
        } else {
            0
        })
    });
    leaves
}
