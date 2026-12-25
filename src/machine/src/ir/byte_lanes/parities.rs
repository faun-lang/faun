//! Numbers whose bits are each the parity of some unknown bits.
//!
//! Exclusive or, shifts and masks keep numbers in this form, as do choices
//! between numbers by one such bit, and reads of tables that were computed
//! that way. The form doesn't depend on how the computation was written, so
//! two loops that give a round the same one compute the same number.

use super::rounds::Defined;
use super::{
    Binary, Class, Definitions, Direction, Exit, HashMap, Offset, Op, Program, RegionId, Relation,
    ValueId, Width,
};
use crate::ir::model::DataId;

/// A set of unknown bits, and at bit 127 whether the parity is inverted.
type Parity = u128;

const INVERTED: Parity = 1 << 127;

/// The most unknown bits that an operation is tabulated over.
const TABULATED: usize = 8;

/// The most instructions that one round may take, with the rounds of the loops
/// inside it counted separately. A bitwise check takes about ten per bit.
const LONGEST: usize = 512;

/// A number given by the parity that each of its bits is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Parities([Parity; 64]);

impl Parities {
    fn constant(number: u64) -> Self {
        Self(std::array::from_fn(|bit| {
            if number >> bit & 1 == 1 { INVERTED } else { 0 }
        }))
    }

    /// `count` unknown bits, which are numbered from `first`.
    pub(super) fn unknown(first: u32, count: u32) -> Self {
        Self(std::array::from_fn(|bit| match u32::try_from(bit) {
            Ok(bit) if bit < count => 1 << (first + bit),
            _ => 0,
        }))
    }

    /// Returns the bits that depend on the unknown bit `unknown`.
    pub(super) fn reached_by(&self, unknown: u32) -> u64 {
        (0..64)
            .filter(|&bit| self.0[bit] >> unknown & 1 == 1)
            .fold(0, |bits, bit| bits | 1 << bit)
    }

    fn known(&self) -> Option<u64> {
        self.0
            .iter()
            .all(|&parity| parity & !INVERTED == 0)
            .then(|| self.when(&[], 0))
    }

    /// The number when `holding` has the parities that are one.
    fn when(&self, unknown: &[Parity], holding: usize) -> u64 {
        let one = |parity: Parity| {
            let known = parity & INVERTED != 0;
            let unknown = unknown.iter().position(|&of| of == parity & !INVERTED);
            known ^ unknown.is_some_and(|at| holding >> at & 1 == 1)
        };
        (0..64)
            .filter(|&bit| one(self.0[bit]))
            .fold(0, |bits, bit| bits | 1 << bit)
    }

    pub(super) fn xor(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|bit| self.0[bit] ^ other.0[bit]))
    }

    /// `if_one` where the lowest bit is one, and otherwise zero. The other
    /// bits aren't read.
    pub(super) fn lowest_times(&self, if_one: u64) -> Self {
        Self(std::array::from_fn(|bit| {
            if if_one >> bit & 1 == 1 { self.0[0] } else { 0 }
        }))
    }

    pub(super) fn shifted(&self, direction: Direction, by: u16) -> Self {
        let by = usize::from(by);
        Self(std::array::from_fn(|bit| {
            let from = match direction {
                Direction::Up => bit.checked_sub(by),
                Direction::Down => bit.checked_add(by),
            };
            from.and_then(|from| self.0.get(from)).copied().unwrap_or(0)
        }))
    }

    fn lowest(&self, count: usize) -> Self {
        Self(std::array::from_fn(|bit| {
            if bit < count { self.0[bit] } else { 0 }
        }))
    }

    /// Combines the bits of two numbers in pairs, if `combine` knows every
    /// result.
    fn pairwise(
        &self,
        other: &Self,
        combine: impl Fn(Parity, Parity) -> Option<Parity>,
    ) -> Option<Self> {
        let mut bits = [0; 64];
        for (bit, (&left, &right)) in bits.iter_mut().zip(self.0.iter().zip(&other.0)) {
            *bit = combine(left, right)?;
        }
        Some(Self(bits))
    }

    fn and(&self, other: &Self) -> Option<Self> {
        self.pairwise(other, |left, right| match (left, right) {
            (0, _) | (_, 0) => Some(0),
            (INVERTED, other) | (other, INVERTED) => Some(other),
            _ => (left == right).then_some(left),
        })
    }

    fn or(&self, other: &Self) -> Option<Self> {
        self.pairwise(other, |left, right| match (left, right) {
            (0, other) | (other, 0) => Some(other),
            (INVERTED, _) | (_, INVERTED) => Some(INVERTED),
            _ => (left == right).then_some(left),
        })
    }

    /// The sum, if no bit is one in both.
    fn disjoint_sum(&self, other: &Self) -> Option<Self> {
        self.pairwise(other, |left, right| {
            (left == 0 || right == 0).then_some(left | right)
        })
    }

    /// `then` where the lowest bit of `self` is one, and otherwise `otherwise`.
    fn choose(&self, then: &Self, otherwise: &Self) -> Option<Self> {
        let condition = self.0[0];
        then.pairwise(otherwise, |then, otherwise| match condition {
            0 => Some(otherwise),
            INVERTED => Some(then),
            _ => match then ^ otherwise {
                0 => Some(otherwise),
                INVERTED => Some(otherwise ^ condition),
                _ => None,
            },
        })
    }

    /// The result of `compute` on numbers that depend on few unknown bits, if
    /// each of its bits is a parity of those.
    fn tabulated<const N: usize>(
        operands: [&Self; N],
        compute: impl Fn([u64; N]) -> Option<u64>,
    ) -> Option<Self> {
        let mut unknown: Vec<Parity> = vec![];
        for parity in operands.iter().flat_map(|operand| operand.0) {
            let parity = parity & !INVERTED;
            if parity != 0 && !unknown.contains(&parity) {
                if unknown.len() == TABULATED {
                    return None;
                }
                unknown.push(parity);
            }
        }
        let entry = |holding: usize| compute(operands.map(|of| of.when(&unknown, holding)));
        let first = entry(0)?;
        let mut result = Self::constant(first);
        let mut changes = vec![];
        for (at, &parity) in unknown.iter().enumerate() {
            let change = entry(1 << at)? ^ first;
            result = result.xor(&Self(std::array::from_fn(|bit| {
                if change >> bit & 1 == 1 { parity } else { 0 }
            })));
            changes.push(change);
        }
        (0..1 << unknown.len())
            .all(|holding: usize| {
                let changes = changes.iter().enumerate();
                let expected = changes
                    .filter(|(at, _)| holding >> at & 1 == 1)
                    .fold(first, |number, (_, change)| number ^ change);
                entry(holding) == Some(expected)
            })
            .then_some(result)
    }
}

#[derive(Clone)]
enum Known {
    Number(Parities),
    /// An address in constant data.
    Within {
        data: DataId,
        offset: u64,
        index: Parities,
    },
}

/// Computes a round of a loop on unknown bits.
pub(super) struct Evaluation<'a> {
    p: &'a Program,
    defs: &'a Definitions<'a>,
    known: HashMap<ValueId, Known>,
    /// The instructions that may still be evaluated.
    left: usize,
}

impl<'a> Evaluation<'a> {
    /// `given` has the numbers that the round starts with.
    pub(super) fn new(
        p: &'a Program,
        defs: &'a Definitions<'a>,
        given: impl IntoIterator<Item = (ValueId, Parities)>,
    ) -> Self {
        let known = given
            .into_iter()
            .map(|(value, number)| (value, Known::Number(number)))
            .collect();
        Self {
            p,
            defs,
            known,
            left: LONGEST,
        }
    }

    /// Evaluates the instructions of a round, and returns the load of the byte
    /// that `read` is taken to be: the first that reads anything but a table.
    ///
    /// Leaves out results that aren't parities, such as the address of the
    /// byte. Returns `None` if anything else than computing and reading might
    /// happen.
    pub(super) fn round(&mut self, ops: &[Defined<'_>], read: Parities) -> Option<(Op, ValueId)> {
        let mut byte = None;
        for &(&op, results) in ops {
            if self.op(op, results).is_some() {
                continue;
            }
            match (op, results) {
                (
                    Op::Load {
                        width: Width::Byte, ..
                    },
                    &[result],
                ) if byte.is_none() => {
                    self.define(result, Known::Number(read))?;
                    byte = Some((op, result));
                }
                (
                    Op::Load { .. }
                    | Op::Binary { .. }
                    | Op::Compare { .. }
                    | Op::Convert { .. }
                    | Op::Shift { .. }
                    | Op::Select { .. },
                    _,
                ) => {}
                _ => return None,
            }
        }
        byte
    }

    pub(super) fn number(&self, value: ValueId) -> Option<Parities> {
        match self.get(value)? {
            Known::Number(number) => Some(number),
            Known::Within { .. } => None,
        }
    }

    fn get(&self, value: ValueId) -> Option<Known> {
        if let Some(known) = self.known.get(&value) {
            return Some(known.clone());
        }
        if let Some(number) = self.p.constant_value(value) {
            return Some(Known::Number(Parities::constant(number)));
        }
        match self.defs.op(value)? {
            Op::AddressOf(data) => Some(Known::Within {
                data,
                offset: 0,
                index: Parities::constant(0),
            }),
            _ => None,
        }
    }

    fn op(&mut self, op: Op, results: &[ValueId]) -> Option<()> {
        self.left = self.left.checked_sub(1)?;
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => return self.branch(condition, [then_region, else_region], results),
            Op::Loop { initial, body } => {
                let initial = self.p.values(initial);
                return self.repeat(initial, body, results);
            }
            _ => {}
        }
        let &[result] = results else {
            return None;
        };
        let known = match op {
            Op::Constant { value } => Known::Number(Parities::constant(value)),
            Op::Binary { op, left, right } => self.binary(op, self.get(left)?, self.get(right)?)?,
            Op::Convert { value } => self.get(value)?,
            Op::AddressOf(_) => self.get(result)?,
            Op::Load {
                width,
                address,
                offset,
            } => Known::Number(self.entry(width, address, offset)?),
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let (left, right) = (self.number(left)?, self.number(right)?);
                Known::Number(Parities::tabulated(
                    [&left, &right],
                    |[left, right]| match relation {
                        Relation::Equal => Some(u64::from(left == right)),
                        Relation::Less => Some(u64::from(left < right)),
                        Relation::FloatNotAbove(_) => None,
                    },
                )?)
            }
            Op::Shift {
                direction,
                value,
                by,
            } => Known::Number(self.number(value)?.shifted(direction, by)),
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                let (then, otherwise) = (self.number(then)?, self.number(otherwise)?);
                Known::Number(self.number(condition)?.choose(&then, &otherwise)?)
            }
            _ => return None,
        };
        self.define(result, known)
    }

    /// Keeps the bits that the class of `result` holds.
    fn define(&mut self, result: ValueId, known: Known) -> Option<()> {
        let known = match (self.p.class(result), known) {
            (Class::Address | Class::Word, known) => known,
            (class @ Class::Bounded(_), Known::Number(number)) => {
                let bits = class.width().filter(|&bits| bits <= 64)?;
                Known::Number(number.lowest(usize::from(bits)))
            }
            _ => return None,
        };
        self.known.insert(result, known);
        Some(())
    }

    fn binary(&self, op: Binary, left: Known, right: Known) -> Option<Known> {
        let (left, right) = match (left, right) {
            (Known::Number(left), Known::Number(right)) => (left, right),
            (
                Known::Within {
                    data,
                    offset,
                    index,
                },
                Known::Number(by),
            )
            | (
                Known::Number(by),
                Known::Within {
                    data,
                    offset,
                    index,
                },
            ) if op == Binary::Add => {
                let (offset, index) = match by.known() {
                    Some(by) => (offset.checked_add(by)?, index),
                    None => (offset, index.disjoint_sum(&by)?),
                };
                return Some(Known::Within {
                    data,
                    offset,
                    index,
                });
            }
            _ => return None,
        };
        let by_bits = match op {
            Binary::Xor => Some(left.xor(&right)),
            Binary::And => left.and(&right),
            Binary::Or => left.or(&right),
            Binary::Add => left.disjoint_sum(&right),
            _ => None,
        };
        by_bits
            .or_else(|| {
                Parities::tabulated([&left, &right], |[left, right]| match op {
                    Binary::Add => Some(left.wrapping_add(right)),
                    Binary::Sub => Some(left.wrapping_sub(right)),
                    Binary::Monus => Some(left.saturating_sub(right)),
                    Binary::Mul => Some(left.wrapping_mul(right)),
                    Binary::And => Some(left & right),
                    Binary::Or => Some(left | right),
                    _ => None,
                })
            })
            .map(Known::Number)
    }

    /// Reads a table of constants.
    fn entry(&self, width: Width, address: ValueId, past: Offset) -> Option<Parities> {
        let Known::Within {
            data,
            offset,
            index,
        } = self.get(address)?
        else {
            return None;
        };
        let table = self.p.constant_datum(data)?;
        let past = match past {
            Offset::Bytes(bytes) => i64::from(bytes),
            Offset::Words(words) => i64::from(words) * i64::from(self.p.word().bits() / 8),
        };
        let bytes = usize::try_from(width.bytes(self.p.word().bits())).ok()?;
        Parities::tabulated([&index], |[index]| {
            let start = offset.checked_add(index)?.checked_add_signed(past)?;
            let start = usize::try_from(start).ok()?;
            let entry = table.get(start..start.checked_add(bytes)?)?;
            let bytes = entry.iter().rev();
            Some(bytes.fold(0, |number, &byte| number << 8 | u64::from(byte)))
        })
    }

    fn branch(
        &mut self,
        condition: ValueId,
        [then, otherwise]: [RegionId; 2],
        results: &[ValueId],
    ) -> Option<()> {
        let condition = self.number(condition)?;
        let then = self.region(then)?;
        let otherwise = self.region(otherwise)?;
        let ((Exit::Yield, then), (Exit::Yield, otherwise)) = (then, otherwise) else {
            return None;
        };
        for ((&result, then), otherwise) in results.iter().zip(then).zip(otherwise) {
            let chosen = condition.choose(&then, &otherwise)?;
            self.define(result, Known::Number(chosen))?;
        }
        Some(())
    }

    /// Evaluates a region, and returns how it ends.
    fn region(&mut self, region: RegionId) -> Option<(Exit, Vec<Parities>)> {
        let p = self.p;
        for (&op, results) in p.walk(region) {
            // A branch that decides whether a loop goes on ends its region.
            if results.is_empty()
                && let Op::If {
                    condition,
                    then_region,
                    else_region,
                } = op
            {
                self.left = self.left.checked_sub(1)?;
                let taken = match self.number(condition)?.known()? {
                    0 => else_region,
                    _ => then_region,
                };
                match self.region(taken)? {
                    (Exit::Yield, _) => continue,
                    exit => return Some(exit),
                }
            }
            self.op(op, results)?;
        }
        let terminator = p.region(region).terminator?;
        let values = p.values(terminator.values).iter();
        let values = values.map(|&value| self.number(value));
        Some((terminator.exit, values.collect::<Option<_>>()?))
    }

    /// Evaluates the rounds of a loop whose number of rounds is known.
    fn repeat(&mut self, initial: &[ValueId], body: RegionId, results: &[ValueId]) -> Option<()> {
        let params = self.p.values(self.p.region(body).params);
        let mut state: Vec<_> = initial
            .iter()
            .map(|&value| self.number(value))
            .collect::<Option<_>>()?;
        loop {
            for (&param, number) in params.iter().zip(state) {
                self.define(param, Known::Number(number))?;
            }
            match self.region(body)? {
                (Exit::Continue, next) => state = next,
                (Exit::Break, values) => {
                    for (&result, number) in results.iter().zip(values) {
                        self.define(result, Known::Number(number))?;
                    }
                    return Some(());
                }
                _ => return None,
            }
        }
    }
}
