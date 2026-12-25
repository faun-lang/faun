//! Cyclic redundancy checks of a list of bytes.
//!
//! A round of such a check divides by a polynomial over bits, however it is
//! written: with a table for each byte, with one for each half of a byte, or
//! bit by bit.
//!
//! ```text
//! for i { r = table[(r ^ x[i]) & 255] ^ (r >> 8) }
//!   =>  r = remainder(x, r)
//! ```
//!
//! [`BlockKind::Remainder`] takes all but the last few rounds.

use super::parities::{Evaluation, Parities};
use super::rounds::Defined;
use super::totals::walk;
use super::{
    Batch, Beside, Binary, Builder, Class, Definitions, Direction, FunctionId, FxHashSet, Map,
    Offset, Op, Program, Rebuild, RegionId, Relation, Rounds, Span, ValueId, W, any,
};
use crate::ir::block::{Block, BlockKind};
use crate::ir::polynomial::Polynomial;
use crate::platform::{CARRYLESS_AVAILABLE, Returns, Routine};

const REGISTER: Class = Class::fixed(64);

/// The block takes a whole number of these.
const BYTES: u64 = 8;

/// The numbers of the first unknown bits of the register and of the byte.
const OF_REGISTER: u32 = 0;
const OF_BYTE: u32 = 64;

pub(super) struct Remainder {
    map: Map,
    divisor: Polynomial,
    /// The load of the byte.
    address: ValueId,
    /// Which of the loop's parameters is the register.
    register: usize,
}

impl Remainder {
    pub(super) fn read(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let params = p.values(p.region(body).params);
        let rounds = Rounds::read(p, defs, body)?;
        let mut changed = (1..params.len()).filter(|&at| params[at] != rounds.state[at - 1]);
        let (Some(register), None) = (changed.next(), changed.next()) else {
            return None;
        };
        let class = p.class(params[register]);
        let bits = match class {
            Class::Word => 64,
            _ => class.width().filter(|&bits| bits <= 64)?,
        };
        let before = Parities::unknown(OF_REGISTER, u32::from(bits));
        let byte = Parities::unknown(OF_BYTE, 8);
        let mut evaluation = Evaluation::new(p, defs, [(params[register], before)]);
        let (load, loaded) = evaluation.round(&rounds.ops, byte)?;
        let divisor = divisor(
            before.xor(&byte),
            evaluation.number(rounds.state[register - 1])?,
        )?;
        let Op::Load { address, .. } = load else {
            return None;
        };
        let ops = needed(p, &rounds.ops, (load, loaded), &params[1..])?;
        let walk = walk(params[0], rounds.ends, &ops)?;
        let outs: Vec<_> = ops.iter().map(|&(_, out)| [out]).collect();
        let written = ops.iter().zip(&outs).map(|((op, _), out)| (op, &out[..]));
        let (mut map, kinds) = Map::lanes_of(p, Batch::Sixteen, walk, written, Beside::default())?;
        map.check_strides(p, &kinds)?;
        Some(Self {
            map,
            divisor,
            address,
            register,
        })
    }

    /// Takes all but the last rounds at once, if `available` returns one.
    /// Returns the state from which the loop continues.
    pub(super) fn emit(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        initial: &[ValueId],
        available: FunctionId,
    ) -> Vec<ValueId> {
        let index = r.source().class(self.map.walk.index);
        let start = b.convert(index, initial[0]);
        r.stands_for(self.map.walk.index, start);
        let Span {
            mut refused,
            last,
            len,
        } = self.map.span(r, b, start, BYTES);
        self.map.reach(r, b, &mut refused, last);
        let available = b.call_one(available, &[]);
        let zero = b.constant(Class::fixed(1), 0);
        refused.push(b.compare(Relation::Equal, available, zero));
        let refused = any(b, refused);
        let before = initial[self.register];
        let class = b.class(before);
        let after = b.if_(
            refused,
            &[index, class],
            |b| b.yield_(&[start, before]),
            |b| {
                let block = Block::new(BlockKind::Remainder(self.divisor));
                let at = b.convert(W, r.value(self.address));
                let Offset::Bytes(offset) = self.map.walk.offset else {
                    unreachable!("a list of bytes starts at a byte")
                };
                let offset = b.constant(W, i64::from(offset).cast_unsigned());
                let at = b.binary(Binary::Add, at, offset);
                let at = b.convert(Class::Address, at);
                let register = b.convert(REGISTER, before);
                let register = b.block(block, &[at, len, register]);
                let register = register.expect("a remainder returns the register");
                let register = b.convert(class, register);
                let done = b.convert(index, len);
                let next = b.binary_at(index, Binary::Add, start, done);
                b.yield_(&[next, register]);
            },
        );
        let mut state = initial.to_vec();
        state[0] = after[0];
        state[self.register] = after[1];
        state
    }
}

/// Declares the routine that says whether [`Remainder::emit`] can be used.
pub(super) fn ask_for_carryless(p: &mut Program) -> FunctionId {
    let returns = Returns::Value(Class::fixed(1));
    let routine = Routine::new(CARRYLESS_AVAILABLE, &[], returns).declare(p);
    p.mark_inert(routine);
    routine
}

/// Returns the polynomial of a check whose register is `after` a round, if the
/// round divides by one. `mixed` is the register with the byte added.
fn divisor(mixed: Parities, after: Parities) -> Option<Polynomial> {
    // The highest bit of the byte alone has reached the lowest place after
    // seven steps, so the eighth leaves the polynomial.
    let divisor = Polynomial::new(after.reached_by(OF_BYTE + 7))?;
    let divided = (0..8).fold(mixed, |register, _| {
        let carry = register.lowest_times(divisor.bits());
        register.shifted(Direction::Down, 1).xor(&carry)
    });
    (divided == after).then_some(divisor)
}

/// Returns the instructions that `load` needs and itself, unless its address
/// depends on the `state` beside the index.
fn needed(
    p: &Program,
    ops: &[Defined<'_>],
    load: (Op, ValueId),
    state: &[ValueId],
) -> Option<Vec<(Op, ValueId)>> {
    let mut wanted: FxHashSet<_> = p.operands(&load.0).collect();
    let mut needed = vec![load];
    for &(op, outs) in ops.iter().rev() {
        if let &[out] = outs
            && wanted.contains(&out)
        {
            wanted.extend(p.operands(op));
            needed.push((*op, out));
        } else if outs.iter().any(|out| wanted.contains(out)) {
            return None;
        }
    }
    needed.reverse();
    (!state.iter().any(|param| wanted.contains(param))).then_some(needed)
}
