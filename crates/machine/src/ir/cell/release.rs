//! The routines that give up cells, one for each class of families given
//! up alike. Enter through [`Releases::append`].
//!
//! A routine reads a cell's count, and where its claim is the last it gives
//! up what the cell's fields hold, at places known for the cell's shape,
//! and the block. Where claims are counted in place, the last cell field
//! goes after the block, as the routine's last call, so a target that
//! jumps to a last call recurses down that field in no stack. It reads the tag, and the variant, only to choose among
//! the shapes of its family: the shapes holding no claim first, as the
//! cells most often given up, then each set of shapes holding claims in
//! the same leaves. A family whose cells hold no claim has no routine.

use std::collections::BTreeMap;

use super::super::packing::{CELL, NATURAL, SCALAR};
use super::super::{
    Binary, Builder, FunctionId, Offset, Program, Relation, ShapeId, ValueId, Width,
};
use super::{A, Built, Cells, Claims, Families, Family, Last, number};

/// What gives up an object of each family where its last claim may go: a
/// routine that gives up what its fields or elements hold and then its
/// block, or the natural runtime's release of the block where they hold
/// nothing.
pub(in crate::ir) struct Releases {
    by_family: Vec<FunctionId>,
    plain: Vec<bool>,
    internal: Vec<bool>,
    block: FunctionId,
    destination: Option<FunctionId>,
    buffers: Vec<(FunctionId, Family)>,
}

impl Releases {
    /// What gives up an object of `family`, or of none: a leaf nothing
    /// reads or builds, which holds only objects laid out before the
    /// program runs.
    pub(in crate::ir) fn of(&self, family: Option<Family>) -> Last {
        let Some(family) = family else {
            return Last {
                routine: self.block,
                code: None,
                internal: false,
            };
        };
        Last {
            routine: self.by_family[family.index()],
            internal: self.internal[family.index()],
            code: self.plain[family.index()].then_some(0),
        }
    }

    pub(in crate::ir) const fn destination_drop(&self) -> FunctionId {
        self.destination.expect("a destination cell family")
    }

    /// Each routine declared to give up buffers, and a family it gives up.
    pub(in crate::ir) fn buffers(&self) -> &[(FunctionId, Family)] {
        &self.buffers
    }

    pub(super) fn append(program: &mut Program, claims: Claims, cells: Cells<'_>) -> Self {
        let block = claims.naturals;
        let classes = Classes::of(cells);
        let routines = classes.declare(program, cells);
        let families = cells.families;
        let mut releases = Self {
            by_family: families
                .all()
                .map(|family| routines[classes.of[family.index()]].unwrap_or(block))
                .collect(),
            plain: families
                .all()
                .map(|family| cells.codes.is_plain(family))
                .collect(),
            internal: families
                .all()
                .map(|family| cells.internal(family))
                .collect(),
            block,
            destination: None,
            buffers: Vec::new(),
        };
        for (&family, routine) in classes.members.iter().zip(&routines) {
            let Some(routine) = *routine else { continue };
            if cells.regional(family) {
                releases.destination = Some(routine);
            }
            if families.elements(family).next().is_some() {
                releases.buffers.push((routine, family));
                continue;
            }
            let release = Release {
                cells,
                claims,
                releases: &releases,
            };
            let cases = Cases::of(cells, family);
            release.define_family(program, routine, family, &cases);
        }
        releases
    }
}

/// The families given up alike: their cells are built as the same tags and
/// variants, with claims in the same leaves, each given up alike.
struct Classes {
    of: Vec<usize>,
    /// A family of each class.
    members: Vec<Family>,
    holds_claims: Vec<bool>,
}

impl Classes {
    /// Families start apart by what their cells hold, and part further while
    /// a leaf of one holds a class another's does not.
    fn of(cells: Cells<'_>) -> Self {
        let families: Vec<Family> = cells.families.all().collect();
        let cases: Vec<Cases> = families.iter().map(|&f| Cases::of(cells, f)).collect();
        let plain: Vec<bool> = families.iter().map(|&f| cells.codes.is_plain(f)).collect();
        let mut of = number_by(&families, |&family| {
            (
                cases[family.index()].without_children(),
                plain[family.index()],
                cells.regional(family),
            )
        });
        loop {
            let refined = number_by(&families, |&family| {
                let children: Vec<Option<usize>> = cases[family.index()]
                    .children()
                    .map(|child| child.map(|child| of[child.index()]))
                    .collect();
                (of[family.index()], children)
            });
            if refined.iter().max() == of.iter().max() {
                break;
            }
            of = refined;
        }
        let count = of.iter().max().map_or(0, |&most| most + 1);
        let members: Vec<Family> = (0..count)
            .map(|class| families[of.iter().position(|&c| c == class).expect("a member")])
            .collect();
        let holds_claims = members
            .iter()
            .map(|family| {
                let cases = &cases[family.index()];
                cases.needs_release(cells.runs.is_some())
            })
            .collect();
        Self {
            of,
            members,
            holds_claims,
        }
    }

    /// A release routine for each class whose objects hold a claim.
    fn declare(&self, program: &mut Program, cells: Cells<'_>) -> Vec<Option<FunctionId>> {
        let mut named = [0, 0];
        self.holds_claims
            .iter()
            .zip(&self.members)
            .map(|(&holds, &family)| {
                holds.then(|| {
                    if cells.regional(family) {
                        return program.declare("destination.drop", &[A], &[]);
                    }
                    let buffers = cells.families.elements(family).next().is_some();
                    let (kind, named) = if buffers {
                        ("seq", &mut named[1])
                    } else {
                        ("cell", &mut named[0])
                    };
                    *named += 1;
                    let name = match *named {
                        1 => format!("{kind}.release"),
                        n => format!("{kind}.release.{n}"),
                    };
                    program.declare(&name, &[A], &[])
                })
            })
            .collect()
    }
}

/// Number each item by its key, equal keys alike, in order of first key.
fn number_by<T, K: Ord>(items: &[T], key: impl Fn(&T) -> K) -> Vec<usize> {
    let mut numbers = BTreeMap::new();
    items
        .iter()
        .map(|item| {
            let next = numbers.len();
            *numbers.entry(key(item)).or_insert(next)
        })
        .collect()
}

/// Which shape of its family a cell is, as its header says: its tag, and
/// its variant where its tag is built of more than one shape.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Which {
    tag: u32,
    variant: Option<u64>,
}

impl Which {
    fn of(families: &Families, family: Family, built: Built) -> Self {
        Self {
            tag: built.tag,
            variant: families
                .has_variants(family, built)
                .then(|| families.variant(family, built)),
        }
    }
}

/// The cells of the shapes `which` hold claims in `leaves`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Case {
    which: Vec<Which>,
    leaves: Vec<HeldLeaf>,
    /// The bytes of each cell, where cells are kept in runs of one size.
    size: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct HeldLeaf {
    offset: u64,
    kind: u64,
    /// The family a cell or buffer leaf holds.
    child: Option<Family>,
}

/// How a family's cells are given up: a case for the shapes holding no
/// claim, and one for each set of shapes holding claims in the same leaves,
/// each of one size where cells are kept in runs. Every shape the family is
/// built of is in one.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Cases {
    plain: Vec<Case>,
    list: Vec<Case>,
    elements: Elements,
}

/// What a family of buffers holds.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Elements {
    /// The elements holding claims.
    holding: Vec<Element>,
    /// Whether its buffers also hold elements holding none.
    scalars: bool,
}

/// An element of a buffer, `size` bytes, holding claims in `leaves`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Element {
    size: u64,
    leaves: Vec<HeldLeaf>,
}

impl Cases {
    const fn needs_release(&self, runs: bool) -> bool {
        !self.list.is_empty() || !self.elements.holding.is_empty() || runs && !self.plain.is_empty()
    }

    fn of(cells: Cells<'_>, family: Family) -> Self {
        let families = cells.families;
        let mut plain: BTreeMap<Option<u64>, Vec<Which>> = BTreeMap::new();
        let mut alike: BTreeMap<(Option<u64>, Vec<HeldLeaf>), Vec<Which>> = BTreeMap::new();
        for built in families.built(family) {
            let which = Which::of(families, family, built);
            let leaves = held_leaves(cells, family, built.shape, Some(built.tag));
            let size = cells
                .runs
                .map(|runs| runs.size_of(&cells.packed[built.shape.index()]));
            if leaves.is_empty() {
                plain.entry(size).or_default().push(which);
            } else {
                alike.entry((size, leaves)).or_default().push(which);
            }
        }
        let plain = plain
            .into_iter()
            .map(|(size, which)| Case {
                which,
                leaves: Vec::new(),
                size,
            })
            .collect();
        let list = alike
            .into_iter()
            .map(|((size, leaves), which)| Case {
                which,
                leaves,
                size,
            })
            .collect();
        let elements = held_elements(cells, family);
        Self {
            plain,
            list,
            elements,
        }
    }

    fn without_children(&self) -> Self {
        let mut bare = self.clone();
        let cases = bare.list.iter_mut().map(|case| &mut case.leaves);
        let elements = bare
            .elements
            .holding
            .iter_mut()
            .map(|element| &mut element.leaves);
        for leaf in cases.chain(elements).flatten() {
            leaf.child = None;
        }
        bare
    }

    /// The family each cell or buffer leaf holds, in order.
    fn children(&self) -> impl Iterator<Item = Option<Family>> + '_ {
        let cases = self.list.iter().map(|case| &case.leaves);
        let elements = self.elements.holding.iter().map(|element| &element.leaves);
        cases
            .chain(elements)
            .flatten()
            .filter(|leaf| leaf.kind != NATURAL)
            .map(|leaf| leaf.child)
    }
}

/// What the buffers of `family` hold.
fn held_elements(cells: Cells<'_>, family: Family) -> Elements {
    let Some(form) = cells.families.list_form(family) else {
        return Elements {
            holding: Vec::new(),
            scalars: false,
        };
    };
    let shapes = || cells.families.elements(family);
    let holding: Vec<Element> = shapes()
        .map(|shape| Element {
            size: form.step(&cells.packed[shape.index()]),
            leaves: held_leaves(cells, family, shape, None),
        })
        .filter(|element| !element.leaves.is_empty())
        .collect();
    let scalars = !holding.is_empty()
        && shapes().any(|shape| cells.packed[shape.index()].managed().next().is_none());
    Elements { holding, scalars }
}

/// The leaves of an object of `shape` in `family` that hold a claim.
fn held_leaves(
    cells: Cells<'_>,
    family: Family,
    shape: ShapeId,
    tag: Option<u32>,
) -> Vec<HeldLeaf> {
    cells.packed[shape.index()]
        .leaves
        .iter()
        .enumerate()
        .filter(|(_, leaf)| leaf.kind != SCALAR)
        .filter_map(|(index, leaf)| {
            let child = (leaf.kind != NATURAL)
                .then(|| {
                    let index = u32::try_from(index).expect("a leaf index fits 32 bits");
                    if let Some(tag) = tag
                        && cells.regional(family)
                    {
                        cells.families.field(family, Built { tag, shape }, index)
                    } else {
                        cells.families.child(family, shape, index)
                    }
                })
                .flatten();
            if child.is_some_and(|family| cells.internal(family)) {
                return None;
            }
            Some(HeldLeaf {
                offset: leaf.offset,
                kind: leaf.kind,
                child,
            })
        })
        .collect()
}

/// The routine giving up the cells of one class of families.
struct Release<'a> {
    cells: Cells<'a>,
    claims: Claims,
    releases: &'a Releases,
}

impl Release<'_> {
    fn define_family(
        &self,
        program: &mut Program,
        routine: FunctionId,
        family: Family,
        cases: &Cases,
    ) {
        program.define(routine, |b, args| {
            if self.cells.regional(family) {
                self.finalize(b, args[0], cases);
            } else {
                self.define(b, args[0], (cases, self.cells.codes.is_plain(family)));
            }
        });
    }

    /// The destination is giving up its claims to this cell's counted fields.
    fn finalize(&self, b: &mut Builder<'_>, cell: ValueId, cases: &Cases) {
        let arms: Vec<Arm> = cases.plain.iter().chain(&cases.list).collect();
        let header = self.cells.header;
        let object = header.block(b, cell, None).at;
        let varies = arms
            .iter()
            .flat_map(|arm| &arm.which)
            .any(|w| w.variant.is_some());
        let read = Read {
            object,
            tag: (arms.len() > 1).then(|| header.tag(b, cell)),
            variant: varies.then(|| header.variant(b, cell)),
        };
        self.choose(b, read, &arms);
        b.ret(&[]);
    }

    /// The routine for `cases`, passed a cell: its block's address, and
    /// where the header says so its tag and variant. A `plain` family's
    /// cells that reach it lie at their addresses, or are laid out in the
    /// image with a count of ones wherever it is read.
    fn define(&self, b: &mut Builder<'_>, cell: ValueId, (cases, plain): (&Cases, bool)) {
        let arms: Vec<Arm> = cases.plain.iter().chain(&cases.list).collect();
        let header = self.cells.header;
        let object = header.block(b, cell, plain.then_some(0)).at;
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        let choose = |b: &mut Builder<'_>| {
            let varies = arms
                .iter()
                .flat_map(|arm| &arm.which)
                .any(|w| w.variant.is_some());
            let read = Read {
                object,
                tag: (arms.len() > 1).then(|| header.tag(b, cell)),
                variant: varies.then(|| header.variant(b, cell)),
            };
            match self.ending() {
                Ending::Return => self.choose_and_return(b, read, &arms),
                Ending::Join => self.choose(b, read, &arms),
            }
        };
        match self.ending() {
            Ending::Return => b.exit_if(last, choose),
            Ending::Join => b.when(last, choose),
        }
        b.call(self.claims.naturals, &[object]);
        b.ret(&[]);
    }

    /// A target counting claims by calls is short of room for code, so
    /// each case joins the others to free the block once.
    const fn ending(&self) -> Ending {
        if self.claims.counting.is_some() {
            Ending::Return
        } else {
            Ending::Join
        }
    }

    /// Give up what the cell holds as the first of `arms` it is says, and
    /// return. It is one of them, so the last is not tested.
    fn choose_and_return(&self, b: &mut Builder<'_>, read: Read, arms: &[Arm]) {
        let (&last, tested) = arms.split_last().expect("a family has a shape");
        for &case in tested {
            let is = read.is_one_of(b, &case.which);
            b.exit_if(is, |b| self.give_up_and_return(b, read.object, case));
        }
        self.give_up_and_return(b, read.object, last);
    }

    /// The same, joining the cases where they end.
    fn choose(&self, b: &mut Builder<'_>, read: Read, arms: &[Arm]) {
        let Some((&case, rest)) = arms.split_first() else {
            return;
        };
        if rest.is_empty() {
            self.give_up(b, read.object, &case.leaves);
            return;
        }
        let is = read.is_one_of(b, &case.which);
        b.if_(
            is,
            &[],
            |b| {
                self.give_up(b, read.object, &case.leaves);
                b.yield_(&[]);
            },
            |b| {
                self.choose(b, read, rest);
                b.yield_(&[]);
            },
        );
    }

    fn give_up(&self, b: &mut Builder<'_>, object: ValueId, leaves: &[HeldLeaf]) {
        for leaf in leaves {
            let value = self.load(b, object, leaf);
            self.release(b, leaf, value);
        }
    }

    /// Give up the claim `leaf` holds, `value`.
    fn release(&self, b: &mut Builder<'_>, leaf: &HeldLeaf, value: ValueId) {
        self.claims
            .release(b, leaf.kind, value, self.releases.of(leaf.child));
    }

    /// Give up what the cell of `case` holds, then its block, and return.
    /// The last cell leaf is given up after the block, as the routine's
    /// last call.
    fn give_up_and_return(&self, b: &mut Builder<'_>, object: ValueId, case: &Case) {
        let leaves = &case.leaves;
        let values: Vec<ValueId> = leaves
            .iter()
            .map(|leaf| self.load(b, object, leaf))
            .collect();
        let tail = leaves.iter().rposition(|leaf| leaf.kind == CELL);
        for (at, (leaf, &value)) in leaves.iter().zip(&values).enumerate() {
            if Some(at) != tail {
                self.release(b, leaf, value);
            }
        }
        match (self.cells.runs, case.size) {
            (Some(runs), Some(size)) => runs.free(b, object, size),
            _ => {
                b.call(self.claims.naturals, &[object]);
            }
        }
        let Some(tail) = tail else {
            b.ret(&[]);
            return;
        };
        let cell = b.convert(A, values[tail]);
        let Last { routine, code, .. } = self.releases.of(leaves[tail].child);
        let to_block = routine == self.claims.naturals;
        let child = self.cells.header.counted(b, cell, code, to_block);
        if let Some(counting) = self.claims.counting {
            counting.give_and_return(b, child, routine);
        } else {
            b.call(routine, &[child.passed]);
            b.ret(&[]);
        }
    }

    fn load(&self, b: &mut Builder<'_>, object: ValueId, leaf: &HeldLeaf) -> ValueId {
        let at = self.cells.header.fields() + leaf.offset;
        let at = Offset::Bytes(i32::try_from(at).expect("checked object layout"));
        b.load(Width::Word, object, at)
    }
}

/// The shapes of a case and the leaves their cells hold claims in.
type Arm<'a> = &'a Case;

/// How a case of a release routine ends.
#[derive(Clone, Copy)]
enum Ending {
    /// It frees the block and returns, its last cell leaf given up last.
    Return,
    /// It joins the other cases, which then free the block.
    Join,
}

/// What the release routine read of a cell to choose its case.
#[derive(Clone, Copy)]
struct Read {
    object: ValueId,
    tag: Option<ValueId>,
    variant: Option<ValueId>,
}

impl Read {
    /// One where the cell is any of `which`: a run of tags is one
    /// comparison.
    fn is_one_of(self, b: &mut Builder<'_>, which: &[Which]) -> ValueId {
        let tag = self
            .tag
            .expect("a cell of more than one case reads its tag");
        let tags: Vec<u64> = which.iter().map(|w| u64::from(w.tag)).collect();
        let run = tags.windows(2).all(|pair| pair[1] == pair[0] + 1);
        if which.iter().all(|w| w.variant.is_none()) && run && tags.len() > 1 {
            let low = number(b, tags[0]);
            let above = b.binary(Binary::Sub, tag, low);
            let count = number(b, u64::try_from(tags.len()).expect("a count fits"));
            return b.compare(Relation::Less, above, count);
        }
        let mut each = which.iter().map(|&w| self.is(b, tag, w));
        let first = each.next().expect("a case holds a shape");
        let rest: Vec<ValueId> = each.collect();
        rest.into_iter()
            .fold(first, |either, is| b.binary(Binary::Or, either, is))
    }

    fn is(self, b: &mut Builder<'_>, tag: ValueId, which: Which) -> ValueId {
        let expected = number(b, u64::from(which.tag));
        let is = b.compare(Relation::Equal, tag, expected);
        let Some(variant) = which.variant else {
            return is;
        };
        let read = self.variant.expect("a shape with a variant reads it");
        b.both(is, |b| {
            let expected = number(b, variant);
            b.compare(Relation::Equal, read, expected)
        })
    }
}
