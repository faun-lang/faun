//! Which code each family's cells with fields hold in their addresses,
//! where the address holds the tag. Enter through [`Codes::of`].
//!
//! Most families build cells with fields of one tag only, as a tree builds
//! nodes beside one empty leaf. That tag, the one most such families share,
//! is flipped to a code of zero, so the address of each of those cells is
//! its block's, and a count is reached with nothing to clear. A cell
//! without fields lies in the image, followed by a word of ones, so its
//! count is all ones read at any code.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{KnownId, KnownLeaf, Op, Program};
use super::{Families, Family};

/// The tag flipped to a code of zero, and the families all of whose cells
/// with fields hold that code.
pub(in crate::ir) struct Codes {
    pub flip: u32,
    plain: Vec<bool>,
    /// The tags each family's cells are built or laid out with.
    tags: Vec<BTreeSet<u32>>,
    /// Whether a cell's tag says its code: where no tag is built of two
    /// shapes in one family, which a variant beside the tag tells apart.
    by_tag: bool,
}

impl Codes {
    /// No tag flipped where the code holds a variant beside the tag.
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

    /// The one tag a cell of `family` has where it has not `tag`, where
    /// the family's cells have two.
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

    /// Whether every cell of `family` with fields lies at its address.
    pub(in crate::ir) fn is_plain(&self, family: Family) -> bool {
        self.plain[family.index()]
    }
}

/// The tags of each family's cells, and of those with fields: built
/// anywhere, or laid out before the program runs.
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

    /// Note a cell of `tag`, a value of `family`: it may be a value of any
    /// family with a type of that one's, so each has the tag.
    fn note(&mut self, families: &Families, family: Family, tag: u32, has_fields: bool) {
        for family in families.overlapping(family) {
            self.all[family.index()].insert(tag);
            if has_fields {
                self.with_fields[family.index()].insert(tag);
            }
        }
    }

    /// Note the known cell `id`, of `family`, and what it holds that the
    /// program reads.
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
