//! The standard definitions that Faun's syntax refers to.
//!
//! A numeral starts as a natural number. Its type can convert it with
//! `from_nat`, and a signed literal can call `neg`. A string literal is built
//! with the private constructor of `Str`.

use crate::literal::{IntegerLiteral, Notation, Sign};
use serde::{Deserialize, Serialize};

use num_bigint::BigUint;

use super::diagnostic::Diagnostic;
use super::modules::{LoadedProgram, Modules, TypeBinding};
use super::{Symbol, Symbols};
pub use faun_diagnostics::literals::LiteralElaborationError;
use faun_diagnostics::standard;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreludeIds {
    pub bool_: Symbol,
    pub nat: Symbol,
    pub int: Symbol,
    pub str_: Symbol,
    pub u8_: Symbol,
    pub list: Symbol,
    pub int_from_nat: Symbol,
    pub int_neg: Symbol,
    pub bool_not: Symbol,
    pub bool_false: Symbol,
    pub bool_true: Symbol,
    pub str_constructor: Symbol,
    pub str_concat: Symbol,
    pub str_equals: Symbol,
    /// Only the operators skip the right operand when the left one decides. A
    /// direct call evaluates both.
    pub bool_and: Symbol,
    pub bool_or: Symbol,
    pub u8_constructor: Symbol,
    pub nat_zero: Symbol,
    pub nat_succ: Symbol,
    pub int_pos: Symbol,
    pub int_neg_succ: Symbol,
    pub list_nil: Symbol,
    pub list_cons: Symbol,
    /// The methods that split a list for a pattern such as `[*front, last]`.
    pub list_size: Symbol,
    pub list_keep: Symbol,
    pub list_drop: Symbol,
    /// The type that `compare` returns, and the methods that turn it into the
    /// `Bool` of `<`, `<=`, `>` and `>=`.
    pub order: Symbol,
    pub order_lt: Symbol,
    pub order_le: Symbol,
    pub order_gt: Symbol,
    pub order_ge: Symbol,
    /// Continues the comparison of two tuples when a position is equal.
    pub order_or: Symbol,
    pub order_eq: Symbol,
    pub order_less: Symbol,
    pub order_greater: Symbol,
    pub order_is_eq: Symbol,
    /// The members that a type can have because of its structure. They are
    /// found by their spelling, and only when a program uses them.
    pub equals: Option<Symbol>,
    pub compare: Option<Symbol>,
    pub inspect: Option<Symbol>,
    pub hash_into: Option<Symbol>,
    /// Hashing calls this before it feeds the fields of a value. It passes the
    /// constructor's index, or for a tag a word made from its name.
    pub write_u64: Option<Symbol>,
    /// The type and constructors that `?` takes apart.
    pub result: Symbol,
    pub result_ok: Symbol,
    pub result_error: Symbol,
    pub words: Vec<Word>,
    /// The first float is the default for a decimal whose type the context
    /// doesn't decide.
    pub floats: Vec<Float>,
}

/// A float type. A decimal is `digits / 10^scale`, and `round_of_decimal`
/// converts it. For example, `1.25` has the digits 125 and the scale 2. A
/// negative decimal is then passed to `neg`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Float {
    pub ty: Symbol,
    pub name: String,
    pub round_of_decimal: Symbol,
    pub neg: Symbol,
}

/// A fixed-width integer type. A numeral of this type has the value inside the
/// `Ok` that `from_nat` returns, which is computed at compile time.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Word {
    pub ty: Symbol,
    pub name: String,
    pub from_nat: Symbol,
    pub equals: Symbol,
}

impl PreludeIds {
    /// Finds the standard definitions that syntax refers to.
    ///
    /// This includes the constructor of `Str`, although its module doesn't
    /// export it.
    ///
    /// # Errors
    /// Reports the first missing standard type, constructor, or method.
    pub fn find_in(program: &LoadedProgram) -> Result<Self, Diagnostic> {
        Self::find_among(&program.view())
    }

    /// Like [`Self::find_in`], for modules that are already in view.
    ///
    /// # Errors
    /// See [`Self::find_in`].
    #[expect(
        clippy::too_many_lines,
        reason = "one standard identity per line, in the order the struct declares them"
    )]
    pub(crate) fn find_among(program: &Modules<'_>) -> Result<Self, Diagnostic> {
        let bool_ = binding(program, "Bool")?;
        let nat = binding_with_constructors(program, "Nat")?;
        let int = binding_with_constructors(program, "Int")?;
        let str_ = binding_with_constructors(program, "Str")?;
        let u8_ = binding_with_constructors(program, "U8")?;
        let list = binding_with_constructors(program, "List")?;
        let order = binding(program, "Order")?;
        let result = binding(program, "Result")?;
        let words = ["U8", "U16", "U32", "U64"]
            .into_iter()
            .filter_map(|name| word(program, name))
            .collect();
        let floats = ["F64", "F32"]
            .into_iter()
            .filter_map(|name| {
                let binding = binding(program, name).ok()?;
                Some(Float {
                    ty: binding.canonical,
                    name: name.to_owned(),
                    round_of_decimal: method(program, &binding, name, "round_of_decimal").ok()?,
                    neg: method(program, &binding, name, "neg").ok()?,
                })
            })
            .collect();
        Ok(Self {
            bool_: bool_.canonical,
            nat: nat.canonical,
            int: int.canonical,
            str_: str_.canonical,
            u8_: u8_.canonical,
            list: list.canonical,
            int_from_nat: method(program, &int, "Int", "from_nat")?,
            int_neg: method(program, &int, "Int", "neg")?,
            bool_not: method(program, &bool_, "Bool", "not")?,
            bool_false: constructor(program, &bool_, "Bool", "False")?,
            bool_true: constructor(program, &bool_, "Bool", "True")?,
            str_constructor: constructor(program, &str_, "Str", "Str")?,
            str_concat: method(program, &str_, "Str", "concat")?,
            str_equals: method(program, &str_, "Str", "equals")?,
            bool_and: method(program, &bool_, "Bool", "and")?,
            bool_or: method(program, &bool_, "Bool", "or")?,
            u8_constructor: constructor(program, &u8_, "U8", "U8")?,
            nat_zero: constructor(program, &nat, "Nat", "Zero")?,
            nat_succ: constructor(program, &nat, "Nat", "Succ")?,
            int_pos: constructor(program, &int, "Int", "Pos")?,
            int_neg_succ: constructor(program, &int, "Int", "NegSucc")?,
            list_nil: constructor(program, &list, "List", "Nil")?,
            list_cons: constructor(program, &list, "List", "Cons")?,
            list_size: method(program, &list, "List", "size")?,
            list_keep: method(program, &list, "List", "keep")?,
            list_drop: method(program, &list, "List", "drop")?,
            order: order.canonical,
            order_lt: method(program, &order, "Order", "lt")?,
            order_le: method(program, &order, "Order", "le")?,
            order_gt: method(program, &order, "Order", "gt")?,
            order_ge: method(program, &order, "Order", "ge")?,
            order_or: method(program, &order, "Order", "or")?,
            order_eq: constructor(program, &order, "Order", "Eq")?,
            order_less: constructor(program, &order, "Order", "Lt")?,
            order_greater: constructor(program, &order, "Order", "Gt")?,
            order_is_eq: method(program, &order, "Order", "eq")?,
            equals: program.symbols.find("equals"),
            compare: program.symbols.find("compare"),
            inspect: program.symbols.find("inspect"),
            hash_into: program.symbols.find("hash_into"),
            write_u64: program.symbols.find("write_u64"),
            result: result.canonical,
            result_ok: constructor(program, &result, "Result", "Ok")?,
            result_error: constructor(program, &result, "Result", "Error")?,
            words,
            floats,
        })
    }

    /// The type of the word that `write_u64` feeds a hasher.
    pub(crate) fn u64_(&self) -> Option<Symbol> {
        let word = self.words.iter().find(|word| word.name == "U64")?;
        Some(word.ty)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralType<'a> {
    Nat,
    Int,
    Word(&'a Word),
}

/// A literal in terms of the standard definitions that build it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LiteralExpr {
    Natural(BigUint),
    /// The bytes of a string, kept together so that each one isn't a
    /// constructor.
    Bytes(Vec<u8>),
    Construct(Symbol, Vec<Self>),
    Call(Symbol, Vec<Self>),
    /// A numeral whose value is the result of `from_nat`. It's evaluated later,
    /// when the numeral's type is known and `from_nat` has been checked.
    Narrowed {
        from_nat: Symbol,
        written: BigUint,
        /// Preserve character notation for diagnostics.
        notation: Notation,
    },
}

/// Returns the call that converts `digits / 10^scale` to `float`.
#[must_use]
pub fn decimal(digits: BigUint, scale: u32, sign: Sign, float: &Float) -> LiteralExpr {
    let value = LiteralExpr::Call(
        float.round_of_decimal,
        vec![
            LiteralExpr::Natural(digits),
            LiteralExpr::Natural(BigUint::from(scale)),
        ],
    );
    if sign.is_negative() {
        LiteralExpr::Call(float.neg, vec![value])
    } else {
        value
    }
}

/// Elaborates a numeral at its selected integer type.
///
/// # Errors
/// Rejects a negative numeral at `Nat` or at a word type.
pub(crate) fn numeral(
    IntegerLiteral {
        magnitude,
        sign,
        notation,
    }: IntegerLiteral,
    ty: NumeralType<'_>,
    prelude: &PreludeIds,
) -> Result<LiteralExpr, LiteralElaborationError> {
    if let NumeralType::Word(word) = ty {
        if sign.is_negative() {
            return Err(LiteralElaborationError::Negative(word.name.clone()));
        }
        // Defer conversion until the definition of `from_nat` has been checked.
        return Ok(LiteralExpr::Narrowed {
            from_nat: word.from_nat,
            written: magnitude,
            notation,
        });
    }
    let integer = |written| LiteralExpr::Narrowed {
        from_nat: prelude.int_from_nat,
        written,
        notation,
    };
    match (ty, sign) {
        (NumeralType::Nat, Sign::Nonnegative) => Ok(LiteralExpr::Natural(magnitude)),
        (NumeralType::Nat, Sign::Negative) => Err(LiteralElaborationError::NegativeNat),
        (NumeralType::Int, Sign::Nonnegative) => Ok(integer(magnitude)),
        (NumeralType::Int, Sign::Negative) => {
            Ok(LiteralExpr::Call(prelude.int_neg, vec![integer(magnitude)]))
        }
        (NumeralType::Word(_), _) => unreachable!("a word is elaborated above"),
    }
}

/// Check a character literal at its selected type.
///
/// # Errors
/// Rejects a `U8` character whose UTF-8 encoding takes more than one byte.
pub fn character(
    magnitude: &BigUint,
    ty: NumeralType<'_>,
    prelude: &PreludeIds,
) -> Result<(), LiteralElaborationError> {
    let NumeralType::Word(word) = ty else {
        return Ok(());
    };
    if word.ty != prelude.u8_ {
        return Ok(());
    }
    let scalar = u32::try_from(magnitude).ok().and_then(char::from_u32);
    match scalar {
        Some(scalar) if !scalar.is_ascii() => Err(LiteralElaborationError::NotOneByte {
            scalar,
            name: word.name.clone(),
        }),
        _ => Ok(()),
    }
}

/// Build a `Str` from valid UTF-8 through its private wrappers.
#[must_use]
pub fn string(bytes: &[u8], prelude: &PreludeIds) -> LiteralExpr {
    LiteralExpr::Construct(
        prelude.str_constructor,
        vec![LiteralExpr::Bytes(bytes.to_vec())],
    )
}

fn word(program: &Modules<'_>, name: &str) -> Option<Word> {
    let binding = binding(program, name).ok()?;
    let from_nat = method(program, &binding, name, "from_nat").ok()?;
    let equals = method(program, &binding, name, "equals").ok()?;
    Some(Word {
        ty: binding.canonical,
        name: name.to_owned(),
        from_nat,
        equals,
    })
}

fn binding(program: &Modules<'_>, name: &str) -> Result<TypeBinding, Diagnostic> {
    let local = symbol(program.symbols, name)?;
    program
        .module(program.prelude)
        .public
        .types
        .get(&local)
        .cloned()
        .ok_or_else(|| standard::unexported_type(name))
}

fn binding_with_constructors(program: &Modules<'_>, name: &str) -> Result<TypeBinding, Diagnostic> {
    let public = binding(program, name)?;
    let local = symbol(program.symbols, name)?;
    program
        .modules
        .iter()
        .filter_map(|module| module.scope.types.get(&local))
        .find(|binding| binding.canonical == public.canonical && !binding.constructors.is_empty())
        .cloned()
        .ok_or_else(|| standard::no_constructors(name))
}

fn method(
    program: &Modules<'_>,
    binding: &TypeBinding,
    owner: &str,
    name: &str,
) -> Result<Symbol, Diagnostic> {
    let local = symbol(program.symbols, name)?;
    binding
        .methods
        .get(&local)
        .copied()
        .ok_or_else(|| standard::missing_method(owner, name))
}

fn constructor(
    program: &Modules<'_>,
    binding: &TypeBinding,
    owner: &str,
    name: &str,
) -> Result<Symbol, Diagnostic> {
    let local = symbol(program.symbols, name)?;
    binding
        .constructors
        .get(&local)
        .copied()
        .ok_or_else(|| standard::missing_constructor(owner, name))
}

fn symbol(symbols: &Symbols, name: &str) -> Result<Symbol, Diagnostic> {
    symbols
        .find(name)
        .ok_or_else(|| standard::missing_name(name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modules;

    use crate::scratch::Scratch as Fixture;

    fn loaded() -> LoadedProgram {
        let fixture = Fixture::new("blessed");
        let root = fixture.standard();
        let entry = fixture.write("main.fn", "id(x) -> x\n");
        // The loader owns the source text and survives fixture removal.
        let host = fixture.write("host.fn", "export {Host}\nHost : {argc: Nat}\n");
        modules::load_program(&entry, &root, &host).unwrap()
    }

    #[test]
    fn converts_int_numerals() {
        let loaded = loaded();
        let ids = PreludeIds::find_in(&loaded).unwrap();
        let elaborate = |magnitude: u8, sign, ty| {
            numeral(
                IntegerLiteral {
                    magnitude: magnitude.into(),
                    sign,
                    notation: Notation::Numeric,
                },
                ty,
                &ids,
            )
        };
        assert_eq!(
            elaborate(42u8, Sign::Negative, NumeralType::Int).unwrap(),
            LiteralExpr::Call(
                ids.int_neg,
                vec![LiteralExpr::Narrowed {
                    from_nat: ids.int_from_nat,
                    written: BigUint::from(42u8),
                    notation: Notation::Numeric,
                }]
            )
        );
        assert_eq!(
            elaborate(42u8, Sign::Nonnegative, NumeralType::Nat).unwrap(),
            LiteralExpr::Natural(BigUint::from(42u8))
        );
        assert_eq!(
            elaborate(1u8, Sign::Negative, NumeralType::Nat),
            Err(LiteralElaborationError::NegativeNat)
        );
    }

    #[test]
    fn wraps_utf8_bytes() {
        let loaded = loaded();
        let ids = PreludeIds::find_in(&loaded).unwrap();
        let value = string("é".as_bytes(), &ids);
        assert_eq!(
            value,
            LiteralExpr::Construct(
                ids.str_constructor,
                vec![LiteralExpr::Bytes("é".as_bytes().to_vec())]
            )
        );
    }
}
