//! Loops that build a natural from its digits, or take its digits off, done
//! a word of digits at a time once the natural is long.
//!
//! Multiplying or dividing a long natural takes a step for each of its words,
//! and a loop over its digits does so for each digit. Eighteen decimal digits
//! fit a 64-bit word that is also tagged as a natural. [`built`] gathers that
//! many in a word, then multiplies the natural once. [`taken`] divides that
//! many off the natural at once, then takes each of them from a word.
//!
//! A natural that fits a word is worked on as a number, which also saves
//! asking in each round whether it is an object.

mod built;
mod taken;

use barb::Bounds;
use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, Builder, Class, Exit, FunctionId, Op, Program, Range, RegionId, Terminator, ValueId,
};

/// The fewest digits that are worth gathering in a word.
const FEWEST_DIGITS: u32 = 4;

/// `source` with each such loop working on words of digits, for a target
/// whose word is `word_bits` wide, if it has one.
#[must_use]
pub(super) fn long_digits(source: &Program, word_bits: u16) -> Option<Program> {
    let mut definitions = None;
    let mut plans = HashMap::default();
    for op in &source.ops {
        let Op::Loop { body, .. } = *op else {
            continue;
        };
        let params = source.values(source.region(body).params);
        for (at, &param) in params.iter().enumerate() {
            if source.class(param) != Class::Natural {
                continue;
            }
            let digits = Digits {
                definitions: definitions.get_or_insert_with(|| source.definitions()),
                body,
                at,
                natural: param,
                word_bits,
            };
            let built = built::Plan::of(&digits).map(Plan::Built);
            if let Some(plan) = built.or_else(|| taken::Plan::of(&digits).map(Plan::Taken)) {
                plans.insert(body, plan);
                break;
            }
        }
    }
    if plans.is_empty() {
        return None;
    }
    let mut pass = LongDigits {
        plans,
        around: Vec::new(),
        append: None,
        divide: HashMap::default(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// A natural that a loop carries, which may be built or taken apart.
struct Digits<'a> {
    definitions: &'a Definitions<'a>,
    body: RegionId,
    /// The place of the natural among the parameters of the loop.
    at: usize,
    natural: ValueId,
    word_bits: u16,
}

impl<'a> Digits<'a> {
    const fn source(&self) -> &'a Program {
        self.definitions.source
    }

    /// What each round passes the next as the natural.
    fn passed(&self) -> impl Iterator<Item = ValueId> + 'a {
        let at = self.at;
        let rounds = self.source().exits(self.body, Exit::Continue);
        rounds.into_iter().map(move |values| values[at])
    }

    /// The most a natural held in its handle can be.
    const fn most_small(&self) -> u64 {
        (u64::MAX >> (64 - self.word_bits)) / 2
    }
}

/// What reads a value in the body of a loop.
struct Read<'a> {
    by: Reader<'a>,
    place: Place,
}

/// Where in the body of a loop something is.
#[derive(Clone, Copy)]
struct Place {
    /// Whether the loop can go another round after it.
    goes_on: bool,
    /// Whether it is in a loop inside this one.
    is_nested: bool,
}

enum Reader<'a> {
    Op(&'a [ValueId]),
    Exit(Terminator),
}

struct Reads<'a> {
    source: &'a Program,
    value: ValueId,
    /// The arms that no long natural takes.
    untaken: &'a [RegionId],
    found: Vec<Read<'a>>,
}

impl<'a> Reads<'a> {
    fn of(source: &'a Program, body: RegionId, value: ValueId, untaken: &'a [RegionId]) -> Self {
        let mut reads = Self {
            source,
            value,
            untaken,
            found: Vec::new(),
        };
        let end = Place {
            goes_on: false,
            is_nested: false,
        };
        reads.region(body, end);
        reads
    }

    /// Find the reads in `region`, which is followed by `after`. Returns
    /// whether another round can follow its start.
    fn region(&mut self, region: RegionId, after: Place) -> bool {
        if self.untaken.contains(&region) {
            return false;
        }
        let end = self.source.region(region).terminator;
        let is_nested = after.is_nested;
        let mut goes_on = match end.map(|end| end.exit) {
            Some(Exit::Yield) => after.goes_on,
            Some(Exit::Continue) => !is_nested,
            _ => is_nested && after.goes_on,
        };
        if let Some(end) = end
            && self.source.values(end.values).contains(&self.value)
        {
            let place = Place { goes_on, is_nested };
            let by = Reader::Exit(end);
            self.found.push(Read { by, place });
        }
        for (op, results) in self.source.walk(region).rev() {
            goes_on = self.within(op, Place { goes_on, is_nested });
            if self.source.operands(op).any(|read| read == self.value) {
                let place = Place { goes_on, is_nested };
                let by = Reader::Op(results);
                self.found.push(Read { by, place });
            }
        }
        goes_on
    }

    /// Find the reads in the regions of `op`, which is at `place`. Returns
    /// whether another round can follow the start of `op`.
    fn within(&mut self, op: &Op, place: Place) -> bool {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let arms = [then_region, else_region].map(|arm| self.region(arm, place));
                place.goes_on || arms.contains(&true)
            }
            Op::Loop { body, .. } => {
                let inside = Place {
                    is_nested: true,
                    ..place
                };
                self.region(body, inside);
                place.goes_on
            }
            _ => place.goes_on,
        }
    }
}

impl Digits<'_> {
    /// Whether nothing but the next round's natural reads `value`.
    fn is_only_passed(&self, value: ValueId) -> bool {
        Reads::of(self.source(), self.body, value, &[])
            .found
            .iter()
            .all(|read| self.passes(read, value))
    }

    /// Whether `read` passes `value` to the next round as its natural.
    fn passes(&self, read: &Read<'_>, value: ValueId) -> bool {
        let Reader::Exit(end) = read.by else {
            return false;
        };
        !read.place.is_nested
            && end.exit == Exit::Continue
            && self
                .source()
                .values(end.values)
                .iter()
                .enumerate()
                .all(|(at, &passed)| passed != value || at == self.at)
    }
}

/// The numbers up to `most`.
const fn upto(most: u64) -> Class {
    Class::Bounded(Bounds {
        low: 0,
        high: Some(most),
    })
}

/// A loop to write, as the old program has it.
#[derive(Clone, Copy)]
struct Written<'a> {
    initial: Range,
    body: RegionId,
    results: &'a [ValueId],
}

#[derive(Clone)]
enum Plan {
    Built(built::Plan),
    Taken(taken::Plan),
}

/// The loop an instruction being written is in.
enum Around {
    /// One that stays as it is.
    Plain,
    Built(built::Round),
    Taken(taken::Round),
}

struct LongDigits {
    plans: HashMap<RegionId, Plan>,
    /// The loops around what is being written, the innermost last.
    around: Vec<Around>,
    /// The routine that puts gathered digits after a natural.
    append: Option<FunctionId>,
    /// The routine that divides a block off, by the scale of the block.
    divide: HashMap<u64, FunctionId>,
}

impl LongDigits {
    /// Write a body once `around` says what loop it is in.
    fn body(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        body: RegionId,
        params: &[ValueId],
        around: Around,
    ) {
        self.around.push(around);
        rebuild.region(b, body, params, self);
        self.around.pop();
    }
}

impl Pass for LongDigits {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        // What reads the whole of a natural whose digits are gathered reads
        // `whole`, and what follows it the natural again.
        let whole = match self.around.last_mut() {
            Some(Around::Built(round)) => {
                if round.op(rebuild, b, results) {
                    return true;
                }
                let reads = |value| rebuild.source().operands(&op).any(|read| read == value);
                round.whole(rebuild, b, reads)
            }
            Some(Around::Taken(round)) => {
                if round.op(rebuild, b, results) {
                    return true;
                }
                None
            }
            Some(Around::Plain) | None => None,
        };
        if let Op::Loop { initial, body } = op {
            let written = Written {
                initial,
                body,
                results,
            };
            match self.plans.get(&body).cloned() {
                Some(Plan::Built(plan)) => plan.write(self, rebuild, b, written),
                Some(Plan::Taken(plan)) => plan.write(self, rebuild, b, written),
                None => {
                    self.around.push(Around::Plain);
                    rebuild.copy(b, op, results, self);
                    self.around.pop();
                }
            }
        } else if whole.is_some() {
            rebuild.copy(b, op, results, self);
        } else {
            return false;
        }
        if let Some(natural) = whole {
            natural.stand_again(rebuild);
        }
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, end: Terminator) -> bool {
        let values = match self.around.last() {
            Some(Around::Built(round)) => round.values(rebuild, b, end),
            Some(Around::Taken(round)) => round.values(rebuild, end),
            Some(Around::Plain) | None => return false,
        };
        b.leave_as(end, &values);
        true
    }
}

/// A natural for which something else stands while one instruction is written.
struct Replaced {
    natural: ValueId,
    before: ValueId,
}

impl Replaced {
    fn stand_again(self, rebuild: &Rebuild<'_>) {
        rebuild.stands_for(self.natural, self.before);
    }
}
