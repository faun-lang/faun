//! A list can pass through records and calls. Give every item of the
//! same type a slot for each field any of those functions reads.
use super::{Body, Functions, Inst, Repr, Ssa};
use crate::check::Ty;

#[derive(Default)]
pub(super) struct Columns {
    types: Vec<Column>,
    headers: Vec<usize>,
    sites: Vec<(usize, usize, usize)>,
}

/// The lists of one type.
struct Column {
    repr: Repr,
    /// The fields that something reads.
    read: u8,
    /// What the program stores in the first field, by the value and its block. If that
    /// isn't all that it can be, there's nothing.
    first: Option<Vec<(usize, usize)>>,
}

impl Columns {
    fn of(&mut self, ty: Ty) -> usize {
        let known = self.types.iter().position(|t| t.repr.ty() == ty);
        known.unwrap_or_else(|| {
            let repr = Repr::of(ty);
            // A field that is a pointer keeps the whole item.
            let read = if repr.pointers() == 0 { 0 } else { u8::MAX };
            self.types.push(Column {
                repr,
                read,
                first: Some(vec![]),
            });
            self.types.len() - 1
        })
    }

    pub(super) fn note(
        &mut self,
        f: Body<'_>,
        base: usize,
        code: usize,
        at: usize,
        uses: &mut Option<Vec<u32>>,
    ) {
        let (v, inst) = f.code[at];
        let list = match inst {
            Inst::Read(x, ..) | Inst::Store(x, ..) | Inst::Replace(x, ..) => x,
            Inst::Num(-1) => {
                return self.headers.push(base + v.index());
            }
            Inst::Words(t, _) => {
                let place = self.of(t);
                return self.sites.push((code + at, 0, place));
            }
            Inst::Host(host, _) if !super::sizes::copies(host) => v,
            Inst::Literal(a, b) if a != b => v,
            _ => return,
        };
        let repr = f.repr[list.index()];
        if !repr.packed() || repr.stride() <= 8 {
            return;
        }
        let place = self.of(repr.ty());
        let column = &mut self.types[place];
        if list == v {
            column.read = u8::MAX;
            column.first = None;
            return;
        }
        match inst {
            Inst::Read(_, _, field) => {
                if uses.get_or_insert_with(|| f.read_counts())[v.index()] != 0 {
                    column.read |= 1 << field;
                }
            }
            Inst::Store(_, index, ..) if self.headers.contains(&(base + index.index())) => return,
            Inst::Store(_, _, x, 0) | Inst::Replace(_, _, x, 0) => {
                let value = (base + x.index(), f.block(at));
                column.first.iter_mut().for_each(|first| first.push(value));
            }
            _ => {}
        }
        self.sites.push((code + at, base + v.index(), place));
    }

    /// If no list has an item with another tag than the first, its tag needs no slot.
    pub(super) fn leave_out_tags(&mut self, fs: &Functions) {
        for t in &mut self.types {
            if t.read & 1 != 0
                && let Some(first) = t.first.take()
                && fs.first_tag(t.repr, first)
            {
                t.read &= !1;
            }
        }
    }

    pub(super) fn apply(self, ssa: &mut Ssa) {
        let all = |t: &Column| (1 << (t.repr.stride() / 8)) - 1;
        let masks: Vec<u8> = self.types.iter().map(|t| t.read & all(t)).collect();
        for (at, v, t) in self.sites {
            let mask = masks[t];
            let op = &mut ssa.code[at].1;
            let i = match op {
                Inst::Words(_, factor) => {
                    *op = Inst::Num(*factor * i64::from(mask.count_ones().max(1)));
                    continue;
                }
                Inst::Read(_, _, i) | Inst::Store(_, _, _, i) | Inst::Replace(_, _, _, i) => i,
                _ => unreachable!(),
            };
            if mask >> *i & 1 == 0 {
                *op = Inst::Num(0);
                ssa.repr[v] = Repr::NUMERAL;
            } else {
                *i = (mask & ((1 << *i) - 1)).count_ones().try_into().unwrap();
            }
        }
        let changed = self.types.iter().zip(masks);
        let changed: Vec<_> = changed.filter(|(t, mask)| *mask != all(t)).collect();
        if !changed.is_empty() {
            for repr in &mut ssa.repr {
                if let Some((_, mask)) = changed.iter().find(|(t, _)| t.repr.ty() == repr.ty()) {
                    repr.keep_fields(*mask);
                }
            }
        }
    }
}
