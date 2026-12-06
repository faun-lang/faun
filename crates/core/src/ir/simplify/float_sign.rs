//! Recognize the sign of a difference after NaN canonicalization. Matching
//! the observation matters: a raw NaN bit pattern can have either sign.
use super::{Exit, Format, Op, Operation, Program, RegionId, Relation, ValueId, Wrote};

struct Choice {
    condition: ValueId,
    then_value: ValueId,
    else_value: ValueId,
}

#[derive(PartialEq, Eq)]
struct Comparison {
    left: ValueId,
    right: ValueId,
}

pub(super) struct Difference {
    pub(super) format: Format,
    pub(super) left: ValueId,
    pub(super) right: ValueId,
}

impl Wrote {
    fn yielded(p: &Program, region: RegionId) -> Option<ValueId> {
        let end = p.region(region).terminator?;
        let &[value] = p.values(end.values) else {
            return None;
        };
        (end.exit == Exit::Yield).then_some(value)
    }

    fn choice(&self, p: &Program, value: ValueId) -> Option<Choice> {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = self.0[value.index()]?.0
        else {
            return None;
        };
        Some(Choice {
            condition,
            then_value: Self::yielded(p, then_region)?,
            else_value: Self::yielded(p, else_region)?,
        })
    }

    fn comparison(&self, value: ValueId, expected: Relation) -> Option<Comparison> {
        let Op::Compare {
            relation,
            left,
            right,
        } = self.0[value.index()]?.0
        else {
            return None;
        };
        (relation == expected).then_some(Comparison { left, right })
    }

    /// The standard observation returns the original bits for magnitudes
    /// below or equal to infinity, and a positive NaN for larger magnitudes.
    fn observed(&self, p: &Program, value: ValueId, bits: u16, infinity: u64) -> Option<ValueId> {
        let Choice {
            condition: keep,
            then_value: raw,
            else_value: nan,
        } = self.choice(p, value)?;
        if self.number(nan)? >> (bits - 1) != 0 {
            return None;
        }
        let keep = self.comparison(keep, Relation::Equal)?;
        let Choice {
            condition: below,
            then_value: finite,
            else_value: at_limit,
        } = self.choice(p, keep.left)?;
        let bounds = self.comparison(below, Relation::Less)?;
        let Choice {
            condition: equal,
            then_value: at_infinity,
            else_value: above,
        } = self.choice(p, at_limit)?;
        if self.comparison(equal, Relation::Equal)? != bounds
            || self.number(bounds.right)? != infinity
            || self.number(keep.right)? != 0
            || self.number(finite)? != 0
            || self.number(at_infinity)? != 0
            || self.number(above)? == 0
        {
            return None;
        }
        let Op::Convert { value: original } = self.0[bounds.left.index()]?.0 else {
            return None;
        };
        (original == raw && p.class(bounds.left).width() == Some(bits - 1)).then_some(raw)
    }

    pub(super) fn nonnegative_difference(
        &self,
        p: &Program,
        seen: ValueId,
        sign: ValueId,
    ) -> Option<Difference> {
        let sign_bit = self.number(sign)?;
        let (format, infinity) = match sign_bit {
            0x8000_0000 => (Format::Binary32, 0x7f80_0000),
            0x8000_0000_0000_0000 => (Format::Binary64, 0x7ff0_0000_0000_0000),
            _ => return None,
        };
        let raw = self.observed(p, seen, format.bits(), infinity)?;
        let Op::Float { float, operands } = self.0[raw.index()]?.0 else {
            return None;
        };
        if float.format != format || float.operation != Operation::Sub {
            return None;
        }
        let &[a, b] = p.values(operands) else {
            return None;
        };
        // With round-to-nearest and gradual underflow, two distinct finite
        // operands differ by at least one subnormal. Only -0 minus +0 yields
        // a negative zero. Exclude that pair before using an ordered compare.
        if self.number(a).is_some_and(|n| n != sign_bit) || self.number(b).is_some_and(|n| n != 0) {
            Some(Difference {
                format,
                left: a,
                right: b,
            })
        } else {
            None
        }
    }
}
