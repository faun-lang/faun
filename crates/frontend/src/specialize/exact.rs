//! Arithmetic between plain numbers is exact in its type, or an error.
//!
//! A plain number is a numeral, arithmetic between plain numbers, or a
//! top-level value that is one. A use elsewhere may decide its type, and must
//! not change what it is.

use num_bigint::Sign;

use super::{
    Advised, BigInt, BigUint, ModuleId, ModuleSite, Narrowed, NumeralType, PassError, Specializer,
    Symbol, Type, t,
};
use crate::blessed::{LiteralExpr, Word};

/// A step of arithmetic whose exact result its type does not have.
struct Unfit<'a> {
    at: ModuleSite,
    exact: &'a BigInt,
    ty: Type,
    numeral_type: NumeralType<'a>,
    /// The top-level value the step is written in.
    value: Option<Symbol>,
}

impl<'a> Specializer<'a> {
    pub(super) fn check_exact(
        &mut self,
        module: ModuleId,
        expression: &t::Expr,
        ty: Type,
    ) -> Result<(), PassError> {
        if self.arithmetic.contains_key(&expression.site) {
            self.plain_number(module, expression, ty)?;
        }
        Ok(())
    }

    /// The plain number `expression` is, if one. An `Int` has every result,
    /// and a float rounds, so neither is asked.
    pub(super) fn plain_number(
        &mut self,
        module: ModuleId,
        expression: &t::Expr,
        ty: Type,
    ) -> Result<Option<BigInt>, PassError> {
        let Some(numeral_type @ (NumeralType::Nat | NumeralType::Word(_))) = self.numeral_type(ty)
        else {
            return Ok(None);
        };
        Ok(match &expression.kind {
            t::ExprKind::Literal(
                LiteralExpr::Natural(number)
                | LiteralExpr::Narrowed {
                    written: number, ..
                },
            ) => Some(number.clone().into()),
            t::ExprKind::Numeral(numeral) if !numeral.sign.is_negative() => {
                Some(numeral.magnitude.clone().into())
            }
            t::ExprKind::Block(body) if body.bindings.is_empty() => {
                self.plain_number(module, &body.result, ty)?
            }
            t::ExprKind::Call(head, arguments) if arguments.is_empty() => match head.kind {
                t::ExprKind::Function(name) => self.plain_value(name, ty)?,
                _ => None,
            },
            t::ExprKind::Method(_, sides) => {
                let Some(&arithmetic) = self.arithmetic.get(&expression.site) else {
                    return Ok(None);
                };
                let left = self.plain_number(module, &sides[0], ty)?;
                let right = self.plain_number(module, &sides[1], ty)?;
                let (Some(left), Some(right)) = (left, right) else {
                    return Ok(None);
                };
                let exact = match arithmetic.operator {
                    t::ArithmeticOperator::Add => left + right,
                    t::ArithmeticOperator::Subtract => left - right,
                    t::ArithmeticOperator::Multiply => left * right,
                };
                let at = ModuleSite {
                    module,
                    span: expression.span,
                };
                if !self.fits(at, &exact, ty, numeral_type)? {
                    return Err(self.unfit(&Unfit {
                        at,
                        exact: &exact,
                        ty,
                        numeral_type,
                        value: arithmetic.value,
                    })?);
                }
                Some(exact)
            }
            _ => None,
        })
    }

    fn plain_value(&mut self, name: Symbol, ty: Type) -> Result<Option<BigInt>, PassError> {
        if let Some(known) = self.plain_values.get(&(name, ty)) {
            return Ok(known.clone());
        }
        // A value that uses itself is no plain number.
        self.plain_values.insert((name, ty), None);
        let function = self.definitions[&name];
        let t::Definition::Body(clauses) = &function.definition else {
            return Ok(None);
        };
        let [clause] = &clauses[..] else {
            return Ok(None);
        };
        if !clause.patterns.is_empty() || !clause.body.bindings.is_empty() {
            return Ok(None);
        }
        let number = self.plain_number(function.module, &clause.body.result, ty)?;
        self.plain_values.insert((name, ty), number.clone());
        Ok(number)
    }

    fn fits(
        &self,
        at: ModuleSite,
        exact: &BigInt,
        ty: Type,
        numeral_type: NumeralType<'_>,
    ) -> Result<bool, PassError> {
        match (exact.to_biguint(), numeral_type) {
            (None, _) => Ok(false),
            (Some(number), NumeralType::Word(word)) => self.word_has(at, word, &number, ty),
            (Some(_), _) => Ok(true),
        }
    }

    fn word_has(
        &self,
        at: ModuleSite,
        word: &Word,
        number: &BigUint,
        ty: Type,
    ) -> Result<bool, PassError> {
        let converted = self.converted(at, word.from_nat, number, ty)?;
        Ok(matches!(converted, Narrowed::Value(_)))
    }

    fn unfit(
        &self,
        &Unfit {
            at,
            exact,
            ty,
            numeral_type,
            value,
        }: &Unfit<'_>,
    ) -> Result<PassError, PassError> {
        let name = self.type_name(ty);
        let mut error = PassError::at(
            at.module,
            at.span,
            format!("`{exact}` is out of range for `{name}`"),
        )
        .label(format!("this is `{exact}`"));
        if let NumeralType::Word(word) = numeral_type {
            // A word has every number below some power of two.
            let mut end = BigUint::from(2u8);
            while self.word_has(at, word, &end, ty)? {
                end *= 2u8;
            }
            error = error.note(format!("a `{name}` is from `0` to `{}`", end - 1u8));
        }
        if let Some((value, used)) = value.and_then(|value| self.deciding_use(value)) {
            let value = self.symbols.spelling(value);
            error = error
                .also(
                    used.module,
                    used.span,
                    format!("this use makes `{value}` a `{name}`"),
                )
                .help(format!("give `{value}` a signature"));
        }
        Ok(match (exact.sign(), numeral_type) {
            (Sign::Minus, NumeralType::Word(_)) => {
                error.help(format!("to wrap, write `{name}.wrap({exact})`"))
            }
            (Sign::Minus, _) => error.help("use `Int`, which has negative numbers"),
            (_, NumeralType::Word(_)) => {
                error.help(format!("to wrap, write the whole in `{name}.wrap(…)`"))
            }
            _ => error,
        })
    }

    /// The use elsewhere that decided the type of `value`, or of a top-level
    /// value made from it.
    fn deciding_use(&self, value: Symbol) -> Option<(Symbol, ModuleSite)> {
        let decided = |value| Some((value, *self.deciding_uses.get(&value)?));
        decided(value).or_else(|| {
            let mut uses: Vec<_> = self.deciding_uses.iter().collect();
            uses.sort_by_key(|(_, used)| (used.module, used.span.start));
            let from = uses.iter().map(|&(&from, _)| from);
            decided(
                from.into_iter()
                    .find(|&from| self.is_made_from(from, value))?,
            )
        })
    }

    fn is_made_from(&self, whole: Symbol, part: Symbol) -> bool {
        let mut found = false;
        let t::Definition::Body(clauses) = &self.definitions[&whole].definition else {
            return false;
        };
        for expression in clauses.iter().flat_map(t::Clause::exprs) {
            expression.for_each_within(&mut |inner| {
                if let t::ExprKind::Function(name) = inner.kind {
                    let is_value = self.deciding_uses.contains_key(&name) || name == part;
                    found |= name == part
                        || (is_value && name != whole && self.is_made_from(name, part));
                }
            });
        }
        found
    }
}
