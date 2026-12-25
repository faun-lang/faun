//! Checks that arithmetic between plain numbers has an exact result in its
//! type.
//!
//! A plain number is a numeral, arithmetic between plain numbers, or a name
//! bound to one (see [`t::Plain`]). If the exact result doesn't fit the type,
//! that is an error. A use elsewhere can decide the type of a plain number, but
//! it must not change the number.

use faun_diagnostics::literals::{OutOfRange, decided_by};
use num_traits::ToPrimitive;

use super::{
    BigInt, ModuleSite, Narrowed, NumeralType, PassError, Specializer, Symbol, Type, h, t,
};

/// The most bits that a result can have before it is dropped. No word type
/// holds a longer result, and `Nat` holds all of them.
const LONGEST: u64 = 1024;

impl<'a> Specializer<'a> {
    /// The exact result at type `ty` of the arithmetic at `site`, if it is
    /// written between plain numbers.
    ///
    /// Returns `None` for `Int`, which holds every result, and for a float,
    /// which rounds.
    pub(super) fn exact(&mut self, site: h::SiteId, ty: Type) -> Result<Option<BigInt>, PassError> {
        let Some(arithmetic) = self.arithmetic.get(&site) else {
            return Ok(None);
        };
        let Some(numeral_type @ (NumeralType::Nat | NumeralType::Word(_))) = self.numeral_type(ty)
        else {
            return Ok(None);
        };
        if let Some(known) = self.exact.get(&(site, ty)) {
            return Ok(known.clone());
        }
        let exact = self.applied(arithmetic, ty)?;
        if let Some(exact) = &exact
            && !self.fits(arithmetic.at, exact, ty, numeral_type)?
        {
            return Err(self.unfit(arithmetic, exact, ty, numeral_type)?);
        }
        let exact = exact.filter(|exact| exact.bits() <= LONGEST);
        self.exact.insert((site, ty), exact.clone());
        Ok(exact)
    }

    fn applied(
        &mut self,
        arithmetic: &'a t::Arithmetic,
        ty: Type,
    ) -> Result<Option<BigInt>, PassError> {
        use t::ArithmeticOperator as Operator;
        let [left, right] = &arithmetic.sides;
        let distance = matches!(arithmetic.operator, Operator::ShiftLeft);
        let right_type = if distance {
            Type::named(self.prelude.nat, Vec::new())
        } else {
            ty
        };
        let left = self.plain(left, ty)?;
        let right = self.plain(right, right_type)?;
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(None);
        };
        Ok(Some(match arithmetic.operator {
            Operator::Add => left + right,
            Operator::Subtract => left - right,
            Operator::Multiply => left * right,
            // A shift by `LONGEST` already makes the result too long, so a
            // larger shift doesn't need to be computed.
            Operator::ShiftLeft => left << right.to_u64().map_or(LONGEST, |by| by.min(LONGEST)),
        }))
    }

    fn plain(&mut self, plain: &'a t::Plain, ty: Type) -> Result<Option<BigInt>, PassError> {
        match plain {
            t::Plain::Numeral(number) => Ok(Some(number.clone().into())),
            t::Plain::Arithmetic(site) => self.exact(*site, ty),
            t::Plain::Value(name) => {
                let value = self.plain_values.get(name);
                value.map_or(Ok(None), |value| self.plain(value, ty))
            }
        }
    }

    fn fits(
        &self,
        at: ModuleSite,
        exact: &BigInt,
        ty: Type,
        numeral_type: NumeralType<'_>,
    ) -> Result<bool, PassError> {
        let Some(number) = exact.to_biguint() else {
            return Ok(false);
        };
        let NumeralType::Word(word) = numeral_type else {
            return Ok(true);
        };
        let converted = self.converted(at, word.from_nat, &number, ty)?;
        Ok(matches!(converted, Narrowed::Value(_)))
    }

    fn unfit(
        &self,
        arithmetic: &t::Arithmetic,
        exact: &BigInt,
        ty: Type,
        numeral_type: NumeralType<'_>,
    ) -> Result<PassError, PassError> {
        let name = self.type_name(ty);
        let most = if matches!(numeral_type, NumeralType::Word(_)) {
            // A word type holds every number below some power of two.
            let mut end = BigInt::from(2);
            while self.fits(arithmetic.at, &end, ty, numeral_type)? {
                end *= 2i32;
            }
            Some((end - 1i32).to_string())
        } else {
            None
        };
        let error = OutOfRange {
            exact: &exact.to_string(),
            name: &name,
            most: most.as_deref(),
        }
        .at(arithmetic.at);
        let used = arithmetic.value.and_then(|value| self.deciding_use(value));
        Ok(match used {
            Some((value, used)) => decided_by(error, self.symbols.spelling(value), &name, used),
            None => error,
        })
    }

    /// The use elsewhere that decided the type of `value`, or of a top-level
    /// value that is computed from it.
    fn deciding_use(&self, value: Symbol) -> Option<(Symbol, ModuleSite)> {
        if let Some(used) = self.deciding_uses.get(&value) {
            return Some((value, *used));
        }
        let made =
            (self.deciding_uses.iter()).filter(|(whole, _)| self.is_made_from(**whole, value));
        made.map(|(whole, used)| (*whole, *used))
            .min_by_key(|(_, used)| (used.module, used.span.start))
    }

    fn is_made_from(&self, whole: Symbol, part: Symbol) -> bool {
        let mut waiting: Vec<_> = self.plain_values.get(&whole).into_iter().collect();
        let mut seen = Vec::new();
        while let Some(plain) = waiting.pop() {
            match plain {
                t::Plain::Value(name) if *name == part => return true,
                t::Plain::Value(name) if !seen.contains(name) => {
                    seen.push(*name);
                    waiting.extend(self.plain_values.get(name));
                }
                t::Plain::Arithmetic(site) => {
                    waiting.extend(
                        self.arithmetic
                            .get(site)
                            .iter()
                            .flat_map(|made| &made.sides),
                    );
                }
                t::Plain::Value(_) | t::Plain::Numeral(_) => {}
            }
        }
        false
    }
}
