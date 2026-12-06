//! The small syntax-to-prelude contract for literals.
//!
//! These are not runtime intrinsics. A numeral is an ordinary `Nat` value,
//! and at any other type that takes one it is what the type's `from_nat`
//! answers for that natural, negated through `neg` where an `Int` is
//! written so, while a string literal is permitted to construct the
//! private `Str`/`List`/`U8` representation. Canonical identities are discovered once from the loaded
//! standard package instead of compared by spelling throughout later passes.

use crate::literal::{IntegerLiteral, Notation, Sign};
use serde::{Deserialize, Serialize};
use std::fmt;

use num_bigint::BigUint;

use super::diagnostic::{Advised, Diagnostic};
use super::modules::{LoadedProgram, Modules, TypeBinding};
use super::{Symbol, Symbols};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreludeIds {
    pub bool_: Symbol,
    pub nat: Symbol,
    pub int: Symbol,
    pub str_: Symbol,
    pub u8_: Symbol,
    pub list: Symbol,
    /// What says which `Int` a natural is: an integer numeral's value.
    pub int_from_nat: Symbol,
    pub int_neg: Symbol,
    pub bool_not: Symbol,
    pub bool_false: Symbol,
    pub bool_true: Symbol,
    pub str_constructor: Symbol,
    /// How an interpolated string's pieces are joined.
    pub str_concat: Symbol,
    /// What a string pattern is tested with.
    pub str_equals: Symbol,
    /// The methods `&` and `|` call at `Bool`, where the operator is the
    /// connective, working out its right side only where the left has not
    /// decided. A call of either method otherwise spelled is an ordinary
    /// call.
    pub bool_and: Symbol,
    pub bool_or: Symbol,
    pub u8_constructor: Symbol,
    pub list_nil: Symbol,
    pub list_cons: Symbol,
    /// What a clause splits a list with to match its end, `[*front, last]`.
    pub list_len: Symbol,
    pub list_take: Symbol,
    pub list_drop: Symbol,
    /// A comparison's answer, and the fixed view of it each ordering
    /// operator reads: `<` is `lt`, `<=` is `le`, and so on.
    pub order: Symbol,
    pub order_lt: Symbol,
    pub order_le: Symbol,
    pub order_gt: Symbol,
    pub order_ge: Symbol,
    /// How a tuple's `cmp` goes on past an equal position.
    pub order_or: Symbol,
    pub order_eq: Symbol,
    /// The other two answers, which a derived `cmp` gives between two
    /// constructors.
    pub order_less: Symbol,
    pub order_greater: Symbol,
    /// Whether an order is `Eq`: an ordered type's `equals`.
    pub order_is_eq: Symbol,
    /// The spellings of the members a closed record, a tuple or a tag row
    /// has without declaring them, where anything spells them.
    pub equals: Option<Symbol>,
    pub cmp: Option<Symbol>,
    pub to_str: Option<Symbol>,
    pub hash_into: Option<Symbol>,
    /// How a derived `hash_into` feeds which constructor it took apart.
    pub write_u64: Option<Symbol>,
    /// What `?` takes apart and answers with.
    pub result: Symbol,
    pub result_ok: Symbol,
    pub result_err: Symbol,
    /// The fixed-width words a numeral may be, each what its `from_nat`
    /// answers for the number written.
    pub words: Vec<Word>,
    /// The floats a decimal numeral may be, each built with its
    /// `of_decimal`, the first the one nothing else decides.
    pub floats: Vec<Float>,
}

/// A prelude float a decimal numeral may be: the type, how `digits /
/// 10^scale` becomes one, and how it is negated.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Float {
    pub ty: Symbol,
    pub name: String,
    pub of_decimal: Symbol,
    pub neg: Symbol,
}

/// A prelude word a numeral may be: the type, and its `from_nat`.
///
/// `from_nat` says whether a natural is one and which: a numeral of the
/// word is what it answers `Ok` with for the number written, worked out
/// where it is compiled.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Word {
    pub ty: Symbol,
    pub name: String,
    pub from_nat: Symbol,
    /// What a numeral pattern of the word is tested with.
    pub equals: Symbol,
}

impl PreludeIds {
    /// Locate and validate identities needed by literal syntax.
    ///
    /// Private wrapper constructors are read from their defining module, not
    /// its public interface. This is the precise privilege string syntax has.
    ///
    /// # Errors
    ///
    /// Reports the first missing standard type, constructor, or method.
    pub fn find_in(program: &LoadedProgram) -> Result<Self, Diagnostic> {
        Self::find_among(&program.view())
    }

    /// [`Self::find_in`], among the modules loaded so far.
    ///
    /// # Errors
    ///
    /// As [`Self::find_in`].
    #[expect(
        clippy::too_many_lines,
        reason = "one standard identity per line, in the order the struct declares them"
    )]
    pub(crate) fn find_among(program: &Modules<'_>) -> Result<Self, Diagnostic> {
        let bool_ = binding(program, "Bool")?;
        let nat = binding(program, "Nat")?;
        let int = binding(program, "Int")?;
        let str_ = binding_with_private_constructor(program, "Str")?;
        let u8_ = binding_with_private_constructor(program, "U8")?;
        let list = binding(program, "List")?;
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
                    of_decimal: method(program, &binding, name, "of_decimal").ok()?,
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
            list_len: method(program, &list, "List", "len")?,
            list_take: method(program, &list, "List", "take")?,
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
            cmp: program.symbols.find("cmp"),
            to_str: program.symbols.find("to_str"),
            hash_into: program.symbols.find("hash_into"),
            write_u64: program.symbols.find("write_u64"),
            result: result.canonical,
            result_ok: constructor(program, &result, "Result", "Ok")?,
            result_err: constructor(program, &result, "Result", "Err")?,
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

/// Literal-focused core syntax. It is independent of the surface tree so type
/// inference can decide a numeral first and Barb lowering can consume the
/// result without knowing source spellings.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LiteralExpr {
    Natural(BigUint),
    /// A list of bytes known whole, held as its bytes rather than a
    /// constructor per byte, however long it is.
    Bytes(Vec<u8>),
    Construct(Symbol, Vec<Self>),
    Call(Symbol, Vec<Self>),
    /// What a type's `from_nat`, the definition named, answers `Ok` with
    /// for the number written: worked out where the numeral's type is
    /// known whole, and refused there where the answer is `Err`.
    Narrowed {
        from_nat: Symbol,
        written: BigUint,
        /// Written as a character literal, which is how a refusal names it.
        notation: Notation,
    },
}

/// A decimal numeral, `digits / 10^scale`, as the float context selected:
/// its `of_decimal`, negated through its `neg` where it is written with a
/// `-`.
#[must_use]
pub fn decimal(digits: BigUint, scale: u32, sign: Sign, float: &Float) -> LiteralExpr {
    let value = LiteralExpr::Call(
        float.of_decimal,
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

/// Elaborate a numeral after context has selected `Nat` or `Int`.
/// `character` says it was written as a character literal, which is how a
/// refusal names it.
///
/// # Errors
///
/// Rejects a negative `Nat`; callers cannot accidentally erase its sign.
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
        // Whether the word takes the number is its `from_nat`'s to say,
        // which is asked where every definition has been checked.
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

/// A character literal at `ty`, which at a `U8` must be ASCII: a byte of a
/// `Str` is one of its UTF-8, which writes every other character as more
/// than one.
///
/// # Errors
///
/// Refuses a character at a `U8` that UTF-8 does not write as one byte.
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
    /// A word has no negative numerals.
    Negative(String),
    /// A numeral its type's `from_nat` answers `Err` for.
    TooLarge {
        written: BigUint,
        /// Written as a character literal, whose scalar `written` is.
        notation: Notation,
        name: String,
        /// What `from_nat` answered, as the source would write it.
        result: String,
    },
    /// A character literal at a `U8` that UTF-8 writes as more than one
    /// byte.
    NotOneByte {
        scalar: char,
        name: String,
    },
}

impl fmt::Display for LiteralElaborationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NegativeNat => f.write_str("a negative numeral cannot be a `Nat`"),
            Self::Negative(name) => write!(f, "a `{name}` has no negative numerals"),
            Self::TooLarge {
                written,
                notation: Notation::Character,
                name,
                ..
            } => {
                // A scalar the literal held, so it fits a `u32` and is a `char`.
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
    /// What explains it, beyond what it says.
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

    /// `diagnostic` with what explains this and how to write what was meant.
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

    /// How to write what was meant instead.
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
            Self::NegativeNat | Self::Negative(_) | Self::TooLarge { .. } => None,
        }
    }
}

impl std::error::Error for LiteralElaborationError {}

/// Build a `Str` directly from valid UTF-8 bytes using its private wrappers.
#[must_use]
pub fn string(bytes: &[u8], prelude: &PreludeIds) -> LiteralExpr {
    LiteralExpr::Construct(
        prelude.str_constructor,
        vec![LiteralExpr::Bytes(bytes.to_vec())],
    )
}

/// The word the prelude exports as `name`, where it has a `from_nat`.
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
        .ok_or_else(|| Diagnostic::new(format!("the prelude does not export type `{name}`")))
}

fn binding_with_private_constructor(
    program: &Modules<'_>,
    name: &str,
) -> Result<TypeBinding, Diagnostic> {
    let public = binding(program, name)?;
    let local = symbol(program.symbols, name)?;
    program
        .modules
        .iter()
        .filter_map(|module| module.scope.types.get(&local))
        .find(|binding| {
            binding.canonical == public.canonical && binding.constructors.contains_key(&local)
        })
        .cloned()
        .ok_or_else(|| {
            Diagnostic::new(format!(
                "standard type `{name}` has no private wrapper constructor `{name}`"
            ))
        })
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
        .ok_or_else(|| Diagnostic::new(format!("standard name `{name}` was never declared")))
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
        // The loader owns all source text, so removing the fixture afterwards
        // does not invalidate the program.
        let host = fixture.write("host.fn", "export {Host}\nHost : {argc: Nat}\n");
        modules::load_program(&entry, &root, &host).unwrap()
    }

    #[test]
    fn int_numerals_use_library_conversions() {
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

    /// A string is its UTF-8 bytes behind the private wrapper, held whole
    /// rather than a constructor per byte.
    #[test]
    fn strings_are_their_utf8_bytes_behind_the_wrapper() {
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
