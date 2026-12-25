//! Interprets block operations. It accesses memory through the interpreter's
//! checks, and also checks the alignment and overlap that an operation
//! promises.

use super::super::block::{Block, BlockKind, Match, Overlap};
use super::{Error, Host, Machine, Number, ValueId, invalid};

impl<H: Host> Machine<'_, H> {
    pub(super) fn block(
        &mut self,
        block: Block,
        operands: [ValueId; 3],
    ) -> Result<Option<Number>, Error> {
        let mut numbers = [0; 3];
        for (number, id) in numbers.iter_mut().zip(operands) {
            *number = self.value(id)?.small().ok_or(Error::InvalidMemory)?;
        }
        let [first, second, third] = numbers;
        let unit = u64::from(block.unit.bytes(self.config.word_bits));
        let aligned = |values: &[u64]| values.iter().all(|value| value.is_multiple_of(unit));
        let misaligned = match block.kind {
            BlockKind::Copy(_) => !aligned(&[first, second, third]),
            BlockKind::Fill => !aligned(&[first, second]),
            BlockKind::Difference
            | BlockKind::Equal
            | BlockKind::Find(_)
            | BlockKind::Remainder(_) => false,
        };
        if misaligned {
            return Err(invalid("a block operation off its stated alignment"));
        }
        match block.kind {
            BlockKind::Copy(overlap) => self.copy(overlap, [first, second], third).map(|()| None),
            BlockKind::Fill => {
                let byte = u8::try_from(third).map_err(|_| invalid("a fill byte"))?;
                let bytes = vec![byte; length(second)?];
                self.write_counted(first, &bytes).map(|()| None)
            }
            BlockKind::Difference => {
                let left = self.memory.read(first, length(third)?)?;
                let right = self.memory.read(second, length(third)?)?;
                let at = left.iter().zip(right).position(|(a, b)| a != b);
                Ok(Some(index(at, third)))
            }
            BlockKind::Equal => {
                let left = self.memory.read(first, length(third)?)?;
                let right = self.memory.read(second, length(third)?)?;
                Ok(Some(Number::from(u64::from(left == right))))
            }
            BlockKind::Find(matching) => self.find(matching, first, second, third).map(Some),
            BlockKind::Remainder(divisor) => {
                let run = self.memory.read(first, length(second)?)?;
                let register = run
                    .iter()
                    .fold(third, |register, &byte| divisor.after(register, byte));
                Ok(Some(Number::from(register)))
            }
        }
    }

    fn copy(&mut self, overlap: Overlap, [from, to]: [u64; 2], bytes: u64) -> Result<(), Error> {
        let meets = from < to.saturating_add(bytes) && to < from.saturating_add(bytes);
        match overlap {
            Overlap::Disjoint | Overlap::DisjointShort if meets && bytes > 0 => {
                return Err(invalid("a disjoint block copy whose runs overlap"));
            }
            Overlap::DisjointShort if bytes > 16 => {
                return Err(invalid("a short block copy longer than 16 bytes"));
            }
            Overlap::Downward if to > from => {
                return Err(invalid("a downward block copy writing above its source"));
            }
            Overlap::Disjoint | Overlap::DisjointShort | Overlap::Downward => {}
        }
        let read = self.memory.read(from, length(bytes)?)?.to_vec();
        self.counts.copies += 1;
        self.write_counted(to, &read)
    }

    fn find(&self, matching: Match, start: u64, bytes: u64, byte: u64) -> Result<Number, Error> {
        if matching == Match::Above && byte > 127 {
            return Err(invalid("a search above a bound past 127"));
        }
        let run = self.memory.read(start, length(bytes)?)?;
        let next = |at: usize| run.get(at + 1).copied();
        let at = (0..run.len()).position(|at| match (matching, run[at]) {
            (Match::Equal, b) => u64::from(b) == byte,
            (Match::Above, b) => u64::from(b) > byte,
            (Match::Among(set), b) => set.contains(b),
            (Match::Pair, b) => {
                next(at).is_some_and(|next| u64::from(u16::from_le_bytes([b, next])) == byte)
            }
        });
        Ok(index(at, bytes))
    }

    fn write_counted(&mut self, to: u64, bytes: &[u8]) -> Result<(), Error> {
        self.counts.stores += 1;
        self.counts.stored_bytes += u64::try_from(bytes.len()).expect("a run in memory");
        self.memory.write(to, bytes)
    }
}

fn length(bytes: u64) -> Result<usize, Error> {
    usize::try_from(bytes).map_err(|_| Error::InvalidMemory)
}

fn index(at: Option<usize>, bytes: u64) -> Number {
    Number::from(at.map_or(bytes, |at| u64::try_from(at).expect("an index in memory")))
}
