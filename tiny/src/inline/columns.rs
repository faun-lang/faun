//! A list can pass through records and calls. Give every item of the
//! same width a slot for each field any of those functions reads.
use super::{Body, Inst, Repr, Ssa};
use crate::check::PACKED;

#[derive(Default)]
pub(super) struct Columns {
    read: [u8; 8],
    headers: Vec<usize>,
    sites: Vec<(usize, usize, u8)>,
}

impl Columns {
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
                self.headers.push(base + v.index());
                return;
            }
            Inst::Words(n, _) => {
                self.sites.push((code + at, 0, n));
                return;
            }
            Inst::Host(host, _) if !super::sizes::copies(host) => v,
            Inst::Literal(a, b) if a != b => v,
            _ => return,
        };
        let r = f.repr[list.index()];
        if !r.packed() || r.stride() <= 8 {
            return;
        }
        let n = r.stride() / 8;
        let mask = &mut self.read[usize::from(n)];
        if r.pointers() != 0 || list == v {
            *mask = u8::MAX;
            return;
        }
        if let Inst::Read(_, _, field) = inst {
            if uses.get_or_insert_with(|| f.read_counts())[v.index()] != 0 {
                *mask |= 1 << field;
            }
        } else if let Inst::Store(_, index, _, 0) = inst
            && self.headers.contains(&(base + index.index()))
        {
            return;
        }
        self.sites.push((code + at, base + v.index(), n));
    }

    pub(super) fn apply(self, ssa: &mut Ssa) {
        let mask = |n: u8| self.read[usize::from(n)] & ((1 << n) - 1);
        let size = |n| mask(n).count_ones().max(1);
        let mut changed = false;
        for (at, v, n) in self.sites {
            let op = &mut ssa.code[at].1;
            changed |= size(n) != u32::from(n);
            let i = match op {
                Inst::Words(_, factor) => {
                    *op = Inst::Num(*factor * i64::from(size(n)));
                    continue;
                }
                Inst::Read(_, _, i) | Inst::Store(_, _, _, i) | Inst::Replace(_, _, _, i) => i,
                _ => unreachable!(),
            };
            if mask(n) >> *i & 1 == 0 {
                *op = Inst::Num(0);
                ssa.repr[v] = Repr::NUMERAL;
            } else {
                *i = (mask(n) & ((1 << *i) - 1)).count_ones().try_into().unwrap();
            }
        }
        if changed {
            for repr in &mut ssa.repr {
                if repr.packed() && repr.pointers() == 0 {
                    let to = Repr::of(PACKED + size(repr.stride() / 8));
                    *repr = if repr.is_borrowed() {
                        to.borrowed()
                    } else {
                        to
                    };
                }
            }
        }
    }
}
