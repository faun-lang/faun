//! Compare a text with a literal of up to eight bytes in one read.
use super::Writer;
use crate::check::U8;
use crate::ssa::{Args, Bin, Inst, Repr, Val, wide};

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
