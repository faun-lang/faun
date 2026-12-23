//! Connect literal syntax to prelude definitions.
//!
//! A numeral starts as a natural number. Its chosen type can convert it through
//! `from_nat`, and a signed literal can apply `neg`. String literals use their
//! wrapper's private constructor.

use crate::literal::{IntegerLiteral, Notation, Sign};
use serde::{Deserialize, Serialize};
use std::fmt;

use num_bigint::BigUint;

use super::diagnostic::{Advised, Diagnostic, PassError};
use super::modules::{LoadedProgram, Modules, TypeBinding};
use super::{Symbol, Symbols};
use crate::diagnostic::with_article;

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
    /// Only the operator form short-circuits. Direct calls evaluate both
    /// operands.
    pub bool_and: Symbol,
    pub bool_or: Symbol,
    pub u8_constructor: Symbol,
    pub list_nil: Symbol,
    pub list_cons: Symbol,
    /// These methods split lists for suffix patterns such as `[*front, last]`.
    pub list_size: Symbol,
    pub list_keep: Symbol,
    pub list_drop: Symbol,
    /// Each ordering operator selects a view of the `compare` result.
    pub order: Symbol,
    pub order_lt: Symbol,
    pub order_le: Symbol,
    pub order_gt: Symbol,
    pub order_ge: Symbol,
    /// Continue a tuple comparison past an equal position.
    pub order_or: Symbol,
    pub order_eq: Symbol,
    pub order_less: Symbol,
    pub order_greater: Symbol,
    pub order_is_eq: Symbol,
    /// Structural members are discovered by their spelling when used.
    pub equals: Option<Symbol>,
    pub compare: Option<Symbol>,
    pub inspect: Option<Symbol>,
    pub hash_into: Option<Symbol>,
    /// Hashing feeds the constructor index before its fields.
    pub write_u64: Option<Symbol>,
    /// The constructors used to lower `?`.
    pub result: Symbol,
    pub result_ok: Symbol,
    pub result_error: Symbol,
    pub words: Vec<Word>,
    /// Use the first float when no context selects one.
    pub floats: Vec<Float>,
}

/// Construct decimals as `digits / 10^scale` and negate them when needed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Float {
    pub ty: Symbol,
    pub name: String,
    pub round_of_decimal: Symbol,
    pub neg: Symbol,
}

/// A fixed-width numeral is the compile-time success value of `from_nat`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Word {
    pub ty: Symbol,
    pub name: String,
    pub from_nat: Symbol,
    pub equals: Symbol,
}

impl PreludeIds {
    /// Locate the prelude definitions that literal syntax requires.
    ///
    /// String syntax can use private wrappers in their defining module.
    ///
    /// # Errors
    /// Reports the first missing standard type, constructor, or method.
    pub fn find_in(program: &LoadedProgram) -> Result<Self, Diagnostic> {
        Self::find_among(&program.view())
    }

    /// Find literal definitions among the loaded modules.
    ///
    /// # Errors
    /// See [`Self::find_in`].
    #[expect(
        clippy::too_many_lines,
        reason = "one standard identity per line, in the order the struct declares them"
    )]
    pub(crate) fn find_among(program: &Modules<'_>) -> Result<Self, Diagnostic> {
        let bool_ = binding(program, "Bool")?;
        let nat = binding(program, "Nat")?;
        let int = binding(program, "Int")?;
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralType<'a> {
    Nat,
    Int,
    Word(&'a Word),
}

/// Represent elaborated literals independently of source syntax.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LiteralExpr {
    Natural(BigUint),
    /// Keep the bytes together instead of allocating one constructor per byte.
    Bytes(Vec<u8>),
    Construct(Symbol, Vec<Self>),
    Call(Symbol, Vec<Self>),
    /// Evaluate `from_nat` when the numeral's concrete type is known.
    Narrowed {
        from_nat: Symbol,
        written: BigUint,
        /// Preserve character notation for diagnostics.
        notation: Notation,
    },
}

/// Call the selected float's conversion for `digits / 10^scale`.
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

/// Elaborate a numeral at its selected integer type.
///
/// # Errors
/// Rejects negative natural numerals.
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiteralElaborationError {
    NegativeNat,
    Negative(String),
    /// The conversion returned `Error` for the numeral.
    TooLarge {
        written: BigUint,
        notation: Notation,
        name: String,
        /// The conversion result in source notation.
        result: String,
    },
    NotOneByte {
        scalar: char,
        name: String,
    },
}

impl fmt::Display for LiteralElaborationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NegativeNat => f.write_str("this negative numeral cannot be a `Nat`"),
            Self::Negative(name) => {
                write!(f, "this negative numeral cannot be {}", with_article(name))
            }
            Self::TooLarge {
                written,
                notation: Notation::Character,
                name,
                ..
            } => {
                // The lexer already validated the Unicode scalar.
                let scalar = u32::try_from(written).expect("a character literal is a scalar");
                let shown = char::from_u32(scalar).expect("a character literal is a scalar");
                let shown = shown.escape_debug();
                write!(
                    f,
                    "`'{shown}'` (U+{scalar:04X}, {written}) is out of range for `{name}`"
                )
            }
            Self::TooLarge { written, name, .. } => {
                write!(f, "`{written}` is out of range for `{name}`")
            }
            Self::NotOneByte { scalar, name } => {
                write!(
                    f,
                    "`{scalar:?}` is not one byte in UTF-8, so it cannot be a `{name}`"
                )
            }
        }
    }
}

impl LiteralElaborationError {
    #[must_use]
    pub fn note(&self) -> Option<String> {
        match self {
            Self::TooLarge {
                written,
                name,
                result,
                ..
            } => Some(format!("`{name}.from_nat({written})` is `{result}`")),
            Self::NotOneByte { scalar, .. } => {
                let mut encoded = [0; 4];
                let bytes = scalar.encode_utf8(&mut encoded).as_bytes();
                let shown: Vec<String> = bytes.iter().map(|byte| format!("{byte:#04x}")).collect();
                Some(format!(
                    "`{scalar:?}` is {} bytes in UTF-8: `[{}]`",
                    bytes.len(),
                    shown.join(", ")
                ))
            }
            Self::NegativeNat | Self::Negative(_) => None,
        }
    }

    /// Checking and specialization should report the same advice for a literal.
    pub(crate) fn at(&self, module: crate::ModuleId, span: crate::ast::Span) -> PassError {
        self.advise(PassError::at(module, span, self.to_string()))
    }

    #[must_use]
    pub fn advise<R: Advised>(&self, diagnostic: R) -> R {
        let diagnostic = match self.note() {
            Some(note) => diagnostic.note(note),
            None => diagnostic,
        };
        match self.help() {
            Some(help) => diagnostic.help(help),
            None => diagnostic,
        }
    }

    #[must_use]
    pub fn help(&self) -> Option<String> {
        match self {
            Self::NotOneByte { scalar, .. } => {
                let text = format!("{:?}", scalar.to_string());
                let code = u32::from(*scalar);
                if code < 256 {
                    Some(format!(
                        "write `{code:#04x}` for the byte {code}, or `{text}.to_utf8()` for its encoding"
                    ))
                } else {
                    Some(format!("write `{text}.to_utf8()` for its encoding"))
                }
            }
            Self::NegativeNat | Self::Negative(_) => {
                Some("use `Int`, which has negative numbers".to_owned())
            }
            Self::TooLarge { .. } => None,
        }
    }
}

impl std::error::Error for LiteralElaborationError {}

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
        .ok_or_else(|| Diagnostic::new(format!("the prelude needs to export type `{name}`")))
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
        .ok_or_else(|| Diagnostic::new(format!("standard type `{name}` has no constructors")))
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
        .ok_or_else(|| Diagnostic::new(format!("standard type `{owner}` has no method `{name}`")))
}

fn constructor(
    program: &Modules<'_>,
    binding: &TypeBinding,
    owner: &str,
    name: &str,
) -> Result<Symbol, Diagnostic> {
    let local = symbol(program.symbols, name)?;
    binding.constructors.get(&local).copied().ok_or_else(|| {
        Diagnostic::new(format!(
            "standard type `{owner}` has no constructor `{name}`"
        ))
    })
}

fn symbol(symbols: &Symbols, name: &str) -> Result<Symbol, Diagnostic> {
    symbols
        .find(name)
        .ok_or_else(|| Diagnostic::new(format!("the standard library has no name `{name}`")))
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
