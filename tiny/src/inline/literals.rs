//! Compare short literals in one read and store choices of literals by number.
use super::{Body, Writer};
use crate::check::{BYTES, SHORTS, TEXT, U8};
use crate::ssa::{Args, Bin, End, Host, Inst, Repr, Ssa, Val, wide};

impl Writer {
    /// The same as `EqualWords` or `EqualPart` with these arguments, if one is a short
    /// literal. The read ends where the literal does. What comes before the text can be
    /// in it too, and is shifted out.
    pub(super) fn equals_literal(&mut self, args: Args) -> Option<Inst> {
        let (list, part, literal) = match *self.ssa.args(args) {
            [list, start, count, literal] => (list, Some((start, count)), literal),
            [a, b] if self.short(b).is_some() => (a, None, b),
            [a, b] => (b, None, a),
            _ => return None,
        };
        let (from, to) = self.short(literal)?;
        if self.ssa.repr[list.index()].stride() != 1 {
            return None;
        }
        let bytes = self.ssa.literals[wide(from)..wide(to)].iter().rev();
        let bytes = bytes.fold(0, |word, &byte| word << 8 | byte);
        let n = i64::from(to - from);
        let length = self.push(Inst::Length(list), Repr::WORD);
        let items = self.push(Inst::Num(n), Repr::WORD);
        let size = part.map_or(length, |part| part.1);
        if n == 0 {
            return Some(Inst::Binary(Bin::Eq, size, items));
        }
        let same = self.reads((list, length), part.map(|part| part.0), (items, n, bytes));
        let long = self.push(Inst::Binary(Bin::Eq, size, items), Repr::BOOL);
        Some(Inst::Binary(Bin::And, long, same))
    }

    /// Whether `n` bytes of a list, from `start` or the first one, are these. If the
    /// text is shorter, either answer will do.
    fn reads(
        &mut self,
        (list, length): (Val, Val),
        start: Option<Val>,
        (items, n, bytes): (Val, i64, i64),
    ) -> Val {
        let (width, field, ty) = match n {
            1 => (1, 0, Repr::of(U8)),
            2..=4 => (4, 4, Repr::HALF),
            _ => (8, 8, Repr::WORD),
        };
        let at = if let Some(start) = start {
            // A part that is as long ends by the end of the list.
            let end = self.word_of(Bin::Add, start, items);
            let end = self.word_of(Bin::Min, end, length);
            let width = self.push(Inst::Num(width), Repr::WORD);
            self.word_of(Bin::Sub, end, width)
        } else {
            self.push(Inst::Num(n - width), Repr::WORD)
        };
        let mut found = self.push(Inst::Read(list, at, field), ty);
        if n != width {
            let by = self.push(Inst::Num(8 * (width - n)), Repr::WORD);
            found = self.push(Inst::Binary(Bin::Shr, found, by), ty);
        }
        let bytes = self.push(Inst::Num(bytes), ty);
        self.push(Inst::Binary(Bin::Eq, found, bytes), Repr::BOOL)
    }

    fn word_of(&mut self, op: Bin, a: Val, b: Val) -> Val {
        self.push(Inst::Binary(op, a, b), Repr::WORD)
    }

    /// Where the bytes of a literal are, if they fit in a word.
    fn short(&self, v: Val) -> Option<(u32, u32)> {
        match self.ssa.earlier(v)? {
            Inst::Literal(from, to) if to - from <= 8 => Some((from, to)),
            _ => None,
        }
    }
}

/// A list of names chosen from literals can store just what the readers ask
/// for. Give the different names a byte each if the readers compare them,
/// and keep a byte for the length if they measure them.
pub(super) fn pack(ssa: &mut Ssa, list: Val) -> Option<()> {
    let mut plan = Names {
        uses: Body::of(ssa).read_counts(),
        texts: vec![false; ssa.repr.len()],
        ..Names::default()
    };
    plan.readers(ssa, list);
    if plan.uses[list.index()] != 0 || !(plan.measure || plan.compare) {
        return None;
    }
    let literals = plan.choices(ssa)?;
    if plan
        .texts
        .iter()
        .zip(&plan.uses)
        .any(|(t, n)| *t && *n != 0)
    {
        return None;
    }
    for (at, word) in literals {
        ssa.code[at].1 = Inst::Num(word);
    }
    plan.write(ssa, list);
    Some(())
}

#[derive(Default)]
struct Names {
    /// The reads still unaccounted for. Any of these can expose the change.
    uses: Vec<u32>,
    texts: Vec<bool>,
    pending: Vec<Val>,
    compare: bool,
    measure: bool,
}

impl Names {
    fn need(&mut self, x: Val) {
        self.pending.push(x);
        self.uses[x.index()] -= 1;
    }

    fn readers(&mut self, ssa: &Ssa, list: Val) {
        for &(v, inst) in &ssa.code {
            match inst {
                Inst::Read(x, _, 0) if x == list && ssa.repr[v.index()].ty() == TEXT => {
                    self.texts[v.index()] = true;
                }
                Inst::Store(x, _, y, 0) if x == list => self.need(y),
                Inst::Length(x) if x == list => (),
                Inst::Length(x) if self.texts[x.index()] => {
                    self.measure = true;
                    self.uses[x.index()] -= 1;
                    continue;
                }
                Inst::Host(Host::EqualWords, args)
                    if ssa.args(args).iter().any(|x| self.texts[x.index()]) =>
                {
                    self.compare = true;
                    for &x in ssa.args(args) {
                        self.need(x);
                    }
                    continue;
                }
                _ => continue,
            }
            self.uses[list.index()] -= 1;
        }
    }

    /// Every choice that reaches a store or comparison must end in a literal
    /// or an item of this list.
    fn choices(&mut self, ssa: &Ssa) -> Option<Vec<(usize, i64)>> {
        let mut words = rustc_hash::FxHashMap::default();
        let mut literals = vec![];
        while let Some(x) = self.pending.pop() {
            if std::mem::replace(&mut self.texts[x.index()], true) {
                continue;
            }
            if ssa.repr[x.index()].ty() != TEXT || x.index() < ssa.arity() {
                return None;
            }
            let Ok(at) = ssa.code.binary_search_by_key(&x, |c| c.0) else {
                self.incoming(ssa, x)?;
                continue;
            };
            let Inst::Literal(a, b) = ssa.code[at].1 else {
                return None;
            };
            let bytes = &ssa.literals[wide(a)..wide(b)];
            let next = words.len();
            let id = if self.compare {
                u8::try_from(*words.entry(bytes).or_insert(next)).ok()?
            } else {
                0
            };
            let word = if self.measure {
                u16::from_le_bytes([u8::try_from(bytes.len()).ok()?, id])
            } else {
                u16::from(id)
            };
            literals.push((at, i64::from(word)));
        }
        Some(literals)
    }

    fn incoming(&mut self, ssa: &Ssa, x: Val) -> Option<()> {
        let (join, place) = ssa
            .blocks
            .iter()
            .enumerate()
            .find_map(|(i, b)| b.params().position(|p| p == x).map(|at| (i, at)))?;
        for b in &ssa.blocks {
            if let End::Jump(to, args) = b.end
                && to.index() == join
            {
                self.need(*ssa.args(args).get(place)?);
            }
        }
        Some(())
    }

    fn write(&self, ssa: &mut Ssa, list: Val) {
        let (slot, item) = if self.compare && self.measure {
            (SHORTS, Repr::U16)
        } else {
            (BYTES, Repr::U8)
        };
        ssa.repr[list.index()] = Repr::of(slot);
        for (repr, &text) in ssa.repr.iter_mut().zip(&self.texts) {
            if text {
                *repr = item;
            }
        }
        for (v, inst) in &mut ssa.code {
            *inst = match *inst {
                Inst::Length(x) if self.texts[x.index()] => {
                    ssa.repr[v.index()] = Repr::U8;
                    Inst::Binary(Bin::To, x, x)
                }
                Inst::Host(Host::EqualWords, args)
                    if self.texts[ssa.operands[args.range().start].index()] =>
                {
                    let vs = &ssa.operands[args.range()];
                    Inst::Binary(Bin::Eq, vs[0], vs[1])
                }
                _ => continue,
            };
        }
    }
}
