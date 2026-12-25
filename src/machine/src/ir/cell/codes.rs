//! Chooses the code that stands for each tag in the address of a cell. Enter
//! through [`Codes::of`].
//!
//! In most families, only one tag has cells with fields. A tree, for example,
//! has nodes with fields and one empty leaf. The tag that the most such
//! families share gets the code zero. The address of one of those cells is then
//! exactly its block's address, and the count can be reached without clearing
//! any bits.
//!
//! A cell without fields is in the image and is followed by a word of ones. Its
//! count therefore reads as all ones, whatever its code is.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{KnownId, KnownLeaf, Op, Program};
use super::{Families, Family};

/// The tag that has the code zero, and the families in which every cell with
/// fields has that tag.
pub(in crate::ir) struct Codes {
    pub flip: u32,
    plain: Vec<bool>,
    /// The tags of each family's cells, whether the program builds them or they
    /// are constants.
    tags: Vec<BTreeSet<u32>>,
    /// Whether a cell's tag alone gives its code. It doesn't if some family
    /// builds one tag with two shapes, because the code then also holds a
    /// variant that tells them apart.
    by_tag: bool,
}

impl Codes {
    /// Chooses the codes. If they also hold a variant, no tag is changed to
    /// zero.
    pub(in crate::ir) fn of(source: &Program, families: &Families) -> Self {
        let count = families.all().count();
        if families.greatest_variant() != 0 {
            return Self {
                flip: 0,
                plain: vec![false; count],
                tags: vec![BTreeSet::new(); count],
                by_tag: false,
            };
        }
        let tags = Tags::of(source, families);
        let mut votes: BTreeMap<u32, usize> = BTreeMap::new();
        for built in &tags.with_fields {
            if let [only] = *built.iter().collect::<Vec<_>>() {
                *votes.entry(*only).or_default() += 1;
            }
        }
        let flip = votes
            .iter()
            .max_by_key(|&(&tag, &votes)| (votes, std::cmp::Reverse(tag)))
            .map_or(0, |(&tag, _)| tag);
        let plain = tags
            .with_fields
            .iter()
            .map(|built| built.iter().all(|&tag| tag == flip))
            .collect();
        Self {
            flip,
            plain,
            tags: tags.all,
            by_tag: true,
        }
    }

    /// If the cells of `family` have exactly two tags and `tag` is one of them,
    /// returns the other.
    pub(in crate::ir) fn other(&self, family: Family, tag: u32) -> Option<u32> {
        match *self.tags[family.index()].iter().collect::<Vec<_>>() {
            [&a, &b] if a == tag => Some(b),
            [&a, &b] if b == tag => Some(a),
            _ => None,
        }
    }

    pub(in crate::ir) const fn is_by_tag(&self) -> bool {
        self.by_tag
    }

    /// Returns whether every cell with fields in `family` has an address equal
    /// to its block's address.
    pub(in crate::ir) fn is_plain(&self, family: Family) -> bool {
        self.plain[family.index()]
    }
}

/// The tags of each family's cells, and the tags of the cells with fields. Both
/// include cells that are constants.
struct Tags {
    with_fields: Vec<BTreeSet<u32>>,
    all: Vec<BTreeSet<u32>>,
}

impl Tags {
    fn of(source: &Program, families: &Families) -> Self {
        let count = families.all().count();
        let mut tags = Self {
            with_fields: vec![BTreeSet::new(); count],
            all: vec![BTreeSet::new(); count],
        };
        for body in source
            .functions()
            .iter()
            .filter_map(super::super::Function::body)
        {
            for (op, results) in source.walk_within(body) {
                match *op {
                    Op::Cell { tag, fields, .. } => {
                        if let Some(family) = families.find(results[0]) {
                            tags.note(families, family, tag, !fields.is_empty());
                        }
                    }
                    Op::Known(id) => {
                        if let Some(family) = families.find(results[0]) {
                            tags.known(source, families, id, family);
                        }
                    }
                    _ => {}
                }
            }
        }
        tags
    }

    /// Records a cell with tag `tag` in `family`. The cell can also be a value
    /// of any other family that shares a type with this one, so those get the
    /// tag too.
    fn note(&mut self, families: &Families, family: Family, tag: u32, has_fields: bool) {
        for family in families.overlapping(family) {
            self.all[family.index()].insert(tag);
            if has_fields {
                self.with_fields[family.index()].insert(tag);
            }
        }
    }

    /// Records the constant cell `id` in `family`, and the cells inside it that
    /// the program reads.
    fn known(&mut self, source: &Program, families: &Families, id: KnownId, family: Family) {
        let mut pending = vec![(id, family)];
        let mut seen = BTreeSet::new();
        while let Some((id, family)) = pending.pop() {
            if !seen.insert((id, family)) {
                continue;
            }
            let known = source.known(id);
            let classes = source.shaped(known.shape);
            if let Some(tag) = known.tag {
                self.note(families, family, tag, !classes.is_empty());
            }
            for (at, leaf) in known.leaves.iter().enumerate() {
                let KnownLeaf::Object(object) = leaf else {
                    continue;
                };
                let index = at % classes.len();
                let leaf = u32::try_from(index).expect("a leaf index fits");
                if let Some(child) = families.child(family, known.shape, leaf) {
                    pending.push((object, child));
                }
            }
        }
    }
}
