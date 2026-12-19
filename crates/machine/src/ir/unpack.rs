//! A record's fields packed in one word cross a branch as that word.
//!
//! A branch answering a record read from a list, or a record known before
//! the program runs, such as `get` with what it answers where the index is
//! out of range, answers each field taken out of the element's word: a
//! shift down and a narrowing, in one arm, and a constant in the other.
//! Each field is then held on its own past the branch, a register each,
//! however late it is read, and a target with fewer registers than fields
//! keeps them in its frame.
//!
//! Where every arm answers a run of the results so, the branch answers the
//! word instead, a constant one where the arm answered constants, and each
//! field is taken out of it again where it is first read after the branch,
//! as the arm took it out. Only the word is held until then. Each field is
//! the same number as before: a constant arm's word holds each constant
//! where its field is taken out, and the branch is left alone where one
//! cannot.
//!
//! This is one rewrite of each branch, made once.

use rustc_hash::FxHashMap as HashMap;

use super::model::Terminator;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Direction, Op, Program, RegionId, ValueId};

/// How a result is taken out of the word that crosses the branch.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Field {
    by: u16,
    class: Class,
}

/// What each arm of a branch answers in place of its fields: the word it
/// took them from, or one holding the constants it answered.
#[derive(Clone, Copy)]
enum Word {
    Read(ValueId),
    Known(u64),
}

/// A branch whose results at `fields` cross it as one word.
struct Packed {
    fields: Vec<(usize, Field)>,
    then_word: Option<Word>,
    else_word: Option<Word>,
    /// For each field's result, the regions of the instructions after the
    /// branch that read it inside them.
    read_inside: HashMap<ValueId, Vec<RegionId>>,
}

/// `source` with each branch whose arms answer fields of one word answering
/// the word, if any does.
#[must_use]
pub(super) fn unpack_late(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let mut packed = HashMap::default();
    for region in source.regions.ids() {
        let ops: Vec<_> = source.walk(region).collect();
        for (at, &(op, results)) in ops.iter().enumerate() {
            let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            else {
                continue;
            };
            let Some(mut found) = fields(source, &definitions, results, then_region, else_region)
            else {
                continue;
            };
            for &(index, _) in &found.fields {
                let result = results[index];
                let inside = ops[at + 1..]
                    .iter()
                    .flat_map(|&(op, _)| regions_reading(source, *op, result))
                    .collect();
                found.read_inside.insert(result, inside);
            }
            packed.insert(then_region, found);
        }
    }
    if packed.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Unpack {
            packed,
            pending: Vec::new(),
        },
    ))
}

/// The regions `op` holds that read `value`, deep inside or as they leave.
fn regions_reading(source: &Program, op: Op, value: ValueId) -> Vec<RegionId> {
    let mut read = Vec::new();
    if matches!(op, Op::If { .. } | Op::Loop { .. }) {
        super::ownership::deep_uses(source, &op, &mut read);
    }
    if read.contains(&value) {
        held(op)
    } else {
        Vec::new()
    }
}

/// The results of a branch that cross it as one word, and what each arm
/// answers for it, where two or more can.
fn fields(
    source: &Program,
    definitions: &super::definitions::Definitions<'_>,
    results: &[ValueId],
    then_region: RegionId,
    else_region: RegionId,
) -> Option<Packed> {
    let arms: [Option<Vec<Taken>>; 2] = [then_region, else_region].map(|arm| {
        source.yielded(arm).map(|answered| {
            answered
                .iter()
                .map(|&value| taken(source, definitions, value))
                .collect()
        })
    });
    // The word each arm reads the most fields from.
    let words = arms
        .each_ref()
        .map(|arm| arm.as_ref().and_then(|taken| most_read(taken)));
    let fields: Vec<_> = results
        .iter()
        .enumerate()
        .filter_map(|(index, &result)| {
            field_at(&arms, words, index, source.class(result)).map(|field| (index, field))
        })
        .collect();
    if fields.len() < 2 {
        return None;
    }
    // An arm answering constants it cannot hold in one word is left alone.
    let [then_word, else_word] = [0, 1].map(|arm| {
        arms[arm].as_ref().map(|taken| {
            words[arm].map_or_else(
                || known(taken, &fields).map(Word::Known),
                |word| Some(Word::Read(word)),
            )
        })
    });
    let then_word = then_word.map(|word| word.ok_or(())).transpose().ok()?;
    let else_word = else_word.map(|word| word.ok_or(())).transpose().ok()?;
    let reads = |word| matches!(word, Some(Word::Read(_)));
    (reads(then_word) || reads(else_word)).then(|| Packed {
        fields,
        then_word,
        else_word,
        read_inside: HashMap::default(),
    })
}

/// How result `index`, of `class`, is taken out of the word each arm
/// answers it from, where every arm that answers takes it out of its word
/// alike or, with no word, answers a constant.
fn field_at(
    arms: &[Option<Vec<Taken>>; 2],
    words: [Option<ValueId>; 2],
    index: usize,
    class: Class,
) -> Option<Field> {
    if !narrow(class) {
        return None;
    }
    let mut field = None;
    for (arm, word) in arms.iter().zip(words) {
        let Some(taken) = arm else { continue };
        match (taken[index], word) {
            (Taken::Field(from, by, read), Some(word)) if from == word && read == class => {
                if *field.get_or_insert(by) != by {
                    return None;
                }
            }
            (Taken::Constant(_), None) => {}
            _ => return None,
        }
    }
    field.map(|by| Field { by, class })
}

/// Whether a field taken out to `class` keeps the low bits of its word up
/// to a whole number of them: a number from zero to one below a power of
/// two.
fn narrow(class: Class) -> bool {
    class.facts().is_some_and(|bounds| {
        bounds.low == 0
            && bounds
                .high
                .is_some_and(|high| high < u64::MAX && (high + 1).is_power_of_two())
    })
}

/// What an arm answers for one result.
#[derive(Clone, Copy)]
enum Taken {
    /// A word shifted down by so much and narrowed to a class.
    Field(ValueId, u16, Class),
    Constant(u64),
    Other,
}

fn taken(
    source: &Program,
    definitions: &super::definitions::Definitions<'_>,
    value: ValueId,
) -> Taken {
    let word = |value: ValueId| source.class(value) == Class::Word;
    match definitions.op(value) {
        Some(Op::Constant { value }) => Taken::Constant(value),
        Some(Op::Convert { value: from }) if word(from) => {
            let class = source.class(value);
            match definitions.op(from) {
                Some(Op::Shift {
                    direction: Direction::Down,
                    value: read,
                    by,
                }) if word(read) => Taken::Field(read, by, class),
                _ => Taken::Field(from, 0, class),
            }
        }
        _ => Taken::Other,
    }
}

/// The word an arm takes the most fields from, where it takes two or more.
fn most_read(taken: &[Taken]) -> Option<ValueId> {
    let mut counts: HashMap<ValueId, usize> = HashMap::default();
    for taken in taken {
        if let Taken::Field(word, ..) = *taken {
            *counts.entry(word).or_default() += 1;
        }
    }
    let (word, count) = counts
        .into_iter()
        .max_by_key(|&(word, count)| (count, word.index()))?;
    (count >= 2).then_some(word)
}

/// A word from which each field is taken out as the constant an arm
/// answers for it, if there is one.
fn known(taken: &[Taken], fields: &[(usize, Field)]) -> Option<u64> {
    let mut word = 0u64;
    for &(index, Field { by, .. }) in fields {
        let Taken::Constant(value) = taken[index] else {
            return None;
        };
        word |= value.checked_shl(u32::from(by))?;
    }
    fields
        .iter()
        .all(|&(index, Field { by, class })| {
            let Taken::Constant(value) = taken[index] else {
                return false;
            };
            let high = class.facts().and_then(|bounds| bounds.high).unwrap_or(0);
            value <= high && (word >> by) & high == value
        })
        .then_some(word)
}

struct Unpack {
    packed: HashMap<RegionId, Packed>,
    /// Fields taken out of a word that crossed a branch, not yet read here.
    pending: Vec<Pending>,
}

/// A field not yet taken out: its result, the word in the new program,
/// how it is taken out, and the regions held by the instructions after
/// the branch, in the region being written, that read it.
#[derive(Clone)]
struct Pending {
    result: ValueId,
    word: ValueId,
    field: Field,
    inside: Vec<RegionId>,
}

impl Pending {
    /// The same field, read where `ops` and what `leaving` reads say.
    fn within(
        &self,
        source: &Program,
        ops: &[(&Op, &[ValueId])],
        leaving: &[ValueId],
    ) -> Option<Self> {
        let inside: Vec<RegionId> = ops
            .iter()
            .flat_map(|&(op, _)| regions_reading(source, *op, self.result))
            .collect();
        let read = !inside.is_empty()
            || leaving.contains(&self.result)
            || ops
                .iter()
                .any(|&(op, _)| source.operands(op).any(|operand| operand == self.result));
        read.then(|| Self {
            inside,
            ..self.clone()
        })
    }
}

impl Unpack {
    /// Take out each field `reads` says is read here, before it is.
    fn take_out(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        reads: impl Fn(&Pending) -> bool,
    ) {
        let (now, later): (Vec<_>, Vec<_>) = std::mem::take(&mut self.pending)
            .into_iter()
            .partition(|entry| reads(entry));
        self.pending = later;
        for Pending {
            result,
            word,
            field: Field { by, class },
            ..
        } in now
        {
            let shifted = if by == 0 {
                word
            } else {
                b.shift(Class::Word, Direction::Down, word, by)
            };
            let field = b.convert(class, shifted);
            rebuild.stands_for(result, field);
        }
    }

    /// An arm of a branch, with the fields pending that it reads, each taken
    /// out where the arm first reads it; where the branch's own fields cross
    /// it as `word`, answering that after what it answers but the fields.
    fn arm(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        arm: RegionId,
        outer: &[Pending],
        packed: Option<(&[(usize, Field)], Word)>,
    ) {
        let source = rebuild.source();
        let ops: Vec<_> = source.walk(arm).collect();
        let leaving = source.outgoing(arm);
        self.pending = outer
            .iter()
            .filter_map(|entry| entry.within(source, &ops, leaving))
            .collect();
        self.region(arm);
        for &(op, results) in &ops {
            if !self.op(rebuild, b, *op, results) {
                rebuild.copy(b, *op, results, self);
            }
        }
        let terminator = source.region(arm).terminator.expect("an arm leaves");
        let Some((fields, word)) = packed else {
            if !self.exit(rebuild, b, terminator) {
                rebuild.exit(b, terminator);
            }
            return;
        };
        let answered = source.values(terminator.values);
        self.take_out(rebuild, b, |entry| answered.contains(&entry.result));
        let mut kept: Vec<ValueId> = answered
            .iter()
            .enumerate()
            .filter(|(index, _)| !fields.iter().any(|&(field, _)| field == *index))
            .map(|(_, &value)| rebuild.value(value))
            .collect();
        kept.push(match word {
            Word::Read(word) => rebuild.value(word),
            Word::Known(word) => b.constant(Class::Word, word),
        });
        b.yield_(&kept);
    }

    /// A branch, each of its arms taking out where it first reads them the
    /// fields pending that only its arms read, and answering one word for
    /// its own fields where `packed` has them.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        (condition, then_region, else_region): (ValueId, RegionId, RegionId),
        results: &[ValueId],
        packed: Option<Packed>,
    ) {
        let crosses = packed.is_some();
        let (fields, arm_words, read_inside) = packed.map_or_else(
            || (Vec::new(), None, HashMap::default()),
            |packed| {
                let words = [packed.then_word, packed.else_word];
                (packed.fields, Some(words), packed.read_inside)
            },
        );
        let is_field = |index: usize| fields.iter().any(|&(field, _)| field == index);
        let classes = answering(rebuild.source(), results, &fields, crosses);
        let outer = self.pending.clone();
        let condition = rebuild.value(condition);
        // Both arms are written with this pass, one after the other.
        let this = std::cell::RefCell::new(&mut *self);
        let arm = |b: &mut Builder, region: RegionId, which: usize| {
            let word = arm_words.and_then(|words| words[which]);
            let packed = word.map(|word| (fields.as_slice(), word));
            this.borrow_mut().arm(rebuild, b, region, &outer, packed);
        };
        let fresh = b.if_(
            condition,
            &classes,
            |b| arm(b, then_region, 0),
            |b| arm(b, else_region, 1),
        );
        // A field read after the branch is taken out again there.
        self.pending = outer;
        let mut kept = fresh.iter();
        for (index, &result) in results.iter().enumerate() {
            if !is_field(index) {
                rebuild.stands_for(result, *kept.next().expect("a result kept"));
            }
        }
        if crosses {
            let word = *fresh.last().expect("the word crosses the branch");
            self.crossed(word, &fields, results, read_inside);
        }
    }

    /// Hold each field of a branch's `results` pending, to be taken out of
    /// `word`, which crossed it in their place.
    fn crossed(
        &mut self,
        word: ValueId,
        fields: &[(usize, Field)],
        results: &[ValueId],
        mut read_inside: HashMap<ValueId, Vec<RegionId>>,
    ) {
        for &(index, field) in fields {
            let result = results[index];
            self.pending.push(Pending {
                result,
                word,
                field,
                inside: read_inside.remove(&result).unwrap_or_default(),
            });
        }
    }

    /// Take out each pending field `op` reads, but where it is a branch
    /// reading one only in its arms, which take it out there: whether one
    /// is.
    fn before(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op) -> bool {
        if self.pending.is_empty() {
            return false;
        }
        let branch = matches!(op, Op::If { .. });
        let held = held(op);
        let operands: Vec<ValueId> = rebuild.source().operands(&op).collect();
        let inside = |entry: &Pending| entry.inside.iter().any(|region| held.contains(region));
        self.take_out(rebuild, b, |entry| {
            operands.contains(&entry.result) || (!branch && inside(entry))
        });
        branch && self.pending.iter().any(inside)
    }
}

/// The classes a branch answers: those of its `results` but its `fields`,
/// then a word where they cross it as one.
fn answering(
    source: &Program,
    results: &[ValueId],
    fields: &[(usize, Field)],
    crosses: bool,
) -> Vec<Class> {
    let mut classes: Vec<Class> = results
        .iter()
        .enumerate()
        .filter(|&(index, _)| !fields.iter().any(|&(field, _)| field == index))
        .map(|(_, &result)| source.class(result))
        .collect();
    if crosses {
        classes.push(Class::Word);
    }
    classes
}

/// The regions an instruction holds.
fn held(op: Op) -> Vec<RegionId> {
    match op {
        Op::If {
            then_region,
            else_region,
            ..
        } => vec![then_region, else_region],
        Op::Loop { body, .. } => vec![body],
        _ => Vec::new(),
    }
}

impl Pass for Unpack {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let descends = self.before(rebuild, b, op);
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        let packed = self.packed.remove(&then_region);
        if packed.is_none() && !descends {
            return false;
        }
        let branch = (condition, then_region, else_region);
        self.branch(rebuild, b, branch, results, packed);
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if !self.pending.is_empty() {
            let leaving = rebuild.source().values(terminator.values);
            self.take_out(rebuild, b, |entry| leaving.contains(&entry.result));
        }
        false
    }
}
