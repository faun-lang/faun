//! Two bytes read next to each other and joined little-endian are a
//! 16-bit word read at the first.
//!
//! `low | high << 8`, or the same with `+`, where `low` is the byte at `k`
//! of an address and `high` the byte at `k + 1` of the same address, is the
//! 16-bit word at `k` on a little-endian target. Each byte and the shift
//! are read only by the join. Nothing between the two reads writes memory
//! or branches, so the word is read where the later byte was, and the join
//! is that word. The bytes' reads and the shift, read by nothing now, are
//! pruned.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Offset, Op, Program, RegionId, ValueId, Width};

/// `source` with each 16-bit little-endian join of two adjacent byte reads
/// read as one word, if it has any.
#[must_use]
pub(crate) fn join_loads(source: &Program) -> Option<Program> {
    let uses = source.use_counts();
    let mut joined = HashMap::default();
    for region in source.regions.ids() {
        Region::of(source, region, &uses).joins(&mut joined);
    }
    if joined.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Join {
            joined,
            words: HashMap::default(),
        },
    ))
}

/// One region's instructions, and what each value read once is.
struct Region<'p> {
    program: &'p Program,
    steps: Vec<(&'p Op, &'p [ValueId])>,
    uses: &'p [usize],
}

impl<'p> Region<'p> {
    fn of(program: &'p Program, region: RegionId, uses: &'p [usize]) -> Self {
        Self {
            program,
            steps: program.walk(region).collect(),
            uses,
        }
    }

    /// Where in the region `value` is written, if it is read only once.
    fn once(&self, value: ValueId) -> Option<(usize, &'p Op)> {
        if self.uses[value.index()] != 1 {
            return None;
        }
        self.steps
            .iter()
            .position(|(_, results)| results.contains(&value))
            .map(|at| (at, self.steps[at].0))
    }

    /// A byte read, read only once: where, through what and at which byte.
    fn byte(&self, value: ValueId) -> Option<(usize, ValueId, i32)> {
        match self.once(value)? {
            (
                at,
                &Op::Load {
                    width: Width::Byte,
                    address,
                    offset: Offset::Bytes(offset),
                },
            ) => Some((at, address, offset)),
            _ => None,
        }
    }

    /// The byte read a value read only once shifts up by eight.
    fn shifted_byte(&self, value: ValueId) -> Option<(usize, ValueId, i32)> {
        match self.once(value)? {
            (
                _,
                &Op::Shift {
                    direction: Direction::Up,
                    value: byte,
                    by: 8,
                },
            ) => self.byte(byte),
            _ => None,
        }
    }

    /// Note in `joined` each join in the region of two adjacent byte reads:
    /// the later read, which becomes the word's, and the join, which is
    /// that word.
    fn joins(&self, joined: &mut HashMap<ValueId, Joined>) {
        for &(op, results) in &self.steps {
            let Op::Binary {
                op: Binary::Or | Binary::Add,
                left,
                right,
            } = *op
            else {
                continue;
            };
            let Some(((low_at, address, offset), (high_at, high_address, high_offset))) =
                [(left, right), (right, left)]
                    .into_iter()
                    .find_map(|(low, high)| Some((self.byte(low)?, self.shifted_byte(high)?)))
            else {
                continue;
            };
            let fits = self
                .program
                .class(results[0])
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|high| u16::try_from(high).is_ok());
            // Nothing between the two reads writes memory, so the word is
            // read where the later one was.
            let (first, last) = (low_at.min(high_at), low_at.max(high_at));
            let calm = self.steps[first..last].iter().all(|(op, _)| {
                !matches!(
                    op,
                    Op::Store { .. } | Op::Call { .. } | Op::If { .. } | Op::Loop { .. }
                )
            });
            if address == high_address && offset.checked_add(1) == Some(high_offset) && fits && calm
            {
                let read = self.steps[last].1[0];
                joined.insert(read, Joined::Read { address, offset });
                joined.insert(results[0], Joined::Join(read));
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Joined {
    /// The later of two byte reads, which reads the word at `offset`.
    Read { address: ValueId, offset: i32 },
    /// The join of the two bytes the read stands for.
    Join(ValueId),
}

struct Join {
    joined: HashMap<ValueId, Joined>,
    /// The word each later byte read became.
    words: HashMap<ValueId, ValueId>,
}

impl Pass for Join {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Some(&joined) = results.first().and_then(|result| self.joined.get(result)) else {
            return false;
        };
        match joined {
            Joined::Read { address, offset } => {
                // The byte read stays for its shift, which nothing reads
                // once the join is the word, so both are pruned.
                rebuild.copy(b, op, results, self);
                let word = b.load_as(
                    Width::Bits16,
                    rebuild.value(address),
                    Offset::Bytes(offset),
                    Class::fixed(16),
                );
                self.words.insert(results[0], word);
            }
            Joined::Join(read) => {
                let class = rebuild.source().class(results[0]);
                let word = self.words[&read];
                let word = if b.class(word) == class {
                    word
                } else {
                    b.convert(class, word)
                };
                rebuild.stands_for(results[0], word);
            }
        }
        true
    }
}
