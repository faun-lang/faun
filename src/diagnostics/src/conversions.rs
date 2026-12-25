//! Suggestions for converting a value to the type that is needed.
//!
//! The names of the methods follow `docs/STYLE.md`.

use crate::Span;
use crate::diagnostic::{Piece, Rewrite};

/// Code around a value that turns it into another type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Conversion {
    /// `n.to_int()`, for which the method is `to_int`.
    Method(String),
    /// `Int.of_nat(n)`, for which the function is `Int.of_nat`.
    Function(String),
    /// `F64.round_of_int(n)`, for which the method is `round_of_int`.
    Rounding {
        number: String,
        method: String,
    },
    IntegerPart,
    /// The function returns a `Result`.
    Checked(String),
    /// The type of the bits, such as `U8`.
    LowBits(String),
    /// The value in a `Result`, where the body can use `?`.
    TriedValue,
    /// The value in a `Result`, where the body cannot use `?`.
    ValueOrFallback,
    /// The type of the number that a string is read as.
    Parsing(String),
    Utf8Bytes,
    Decoding,
    Interpolation,
    WrapInOk,
    /// The constructor that wraps the record.
    WrapRecord(String),
    OfEach(Box<Self>),
}

/// How well a conversion keeps a value, from best to worst.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fit {
    /// Every value keeps its meaning.
    Exact,
    Lossy,
    /// The conversion returns a `Result`.
    Partial,
}

/// The code before and after a value.
struct Around {
    before: String,
    value: fn(Span) -> Piece,
    after: String,
}

impl Around {
    fn call(function: &str) -> Self {
        Self {
            before: format!("{function}("),
            value: Piece::Source,
            after: ")".to_owned(),
        }
    }

    fn method(call: &str) -> Self {
        Self {
            before: String::new(),
            value: Piece::Receiver,
            after: format!(".{call}"),
        }
    }
}

impl Conversion {
    #[must_use]
    pub fn fit(&self) -> Fit {
        match self {
            Self::Method(_)
            | Self::Function(_)
            | Self::Utf8Bytes
            | Self::Interpolation
            | Self::WrapInOk
            | Self::WrapRecord(_) => Fit::Exact,
            Self::Rounding { .. } | Self::LowBits(_) => Fit::Lossy,
            Self::Checked(_)
            | Self::IntegerPart
            | Self::TriedValue
            | Self::ValueOrFallback
            | Self::Parsing(_)
            | Self::Decoding => Fit::Partial,
            Self::OfEach(element) => element.fit(),
        }
    }

    /// Returns the conversion that applies this one to each element of a list,
    /// or `None` if this one returns a `Result`.
    #[must_use]
    pub fn of_each(self) -> Option<Self> {
        (self.fit() != Fit::Partial).then(|| Self::OfEach(Box::new(self)))
    }

    fn help(&self) -> String {
        match self {
            Self::Method(_) | Self::Function(_) => "convert it".to_owned(),
            Self::Rounding { number, .. } => format!("round it to an `{number}`"),
            Self::IntegerPart => "take its integer part, an `Int` in a `Result`".to_owned(),
            Self::Checked(_) => "convert it, which returns a `Result`".to_owned(),
            Self::LowBits(word) => {
                let bits = word.trim_start_matches(char::is_alphabetic);
                format!("keep its low {bits} bits")
            }
            Self::TriedValue => {
                "take the value out with `?`, or give a fallback for an `Error`".to_owned()
            }
            Self::ValueOrFallback => {
                "take the value out, with a fallback for an `Error`".to_owned()
            }
            Self::Parsing(_) => "parse it, which returns a `Result`".to_owned(),
            Self::Utf8Bytes => "take its UTF-8 bytes".to_owned(),
            Self::Decoding => "decode it, which returns a `Result`".to_owned(),
            Self::Interpolation => "insert the value into a string".to_owned(),
            Self::WrapInOk => "wrap it in `Ok`".to_owned(),
            Self::WrapRecord(constructor) => format!("wrap the record in `{constructor}`"),
            Self::OfEach(_) => "convert each element".to_owned(),
        }
    }

    fn around(&self) -> Around {
        match self {
            Self::Method(method) => Around::method(&format!("{method}()")),
            Self::Function(function) | Self::Checked(function) => Around::call(function),
            Self::Rounding { number, method } => Around::call(&format!("{number}.{method}")),
            Self::IntegerPart => Around::method("integer_part()"),
            Self::LowBits(word) => Around::call(&format!("{word}.wrap")),
            Self::TriedValue | Self::ValueOrFallback => Around::method("ok_or(…)"),
            Self::Parsing(number) => Around::call(&format!("{number}.from_str")),
            Self::Utf8Bytes => Around::method("to_utf8()"),
            Self::Decoding => Around::call("Str.from_utf8"),
            Self::Interpolation => Around {
                before: "\"${".to_owned(),
                value: Piece::Interpolation,
                after: "}\"".to_owned(),
            },
            Self::WrapInOk => Around::call("Ok"),
            Self::WrapRecord(constructor) => Around::call(constructor),
            Self::OfEach(element) => {
                let Around { before, after, .. } = element.around();
                Around::method(&format!("map(|x| {before}x{after})"))
            }
        }
    }

    fn code(&self, span: Span) -> Vec<Piece> {
        let Around {
            before,
            value,
            after,
        } = self.around();
        vec![Piece::Text(before), value(span), Piece::Text(after)]
    }

    /// Suggests converting the value at `span`.
    #[must_use]
    pub fn of(&self, span: Span) -> Rewrite {
        Rewrite {
            help: self.help(),
            code: self.code(span),
        }
    }

    /// Suggests converting both operands of `operator`. A numeral takes the
    /// type of the other operand, so it needs at most a `.0` to be a float.
    #[must_use]
    pub fn of_operands(&self, [left, right]: [Operand; 2], operator: &str) -> Rewrite {
        let is_fraction = match self {
            Self::Method(method) | Self::Rounding { number: method, .. } => method
                .to_lowercase()
                .trim_start_matches("to_")
                .starts_with('f'),
            _ => false,
        };
        let point = if is_fraction { ".0" } else { "" };
        let code = |operand: Operand| match operand.written {
            OperandKind::Number => vec![Piece::Source(operand.span), Piece::text(point)],
            OperandKind::Value | OperandKind::String => self.code(operand.span),
        };
        let operator = vec![Piece::Text(format!(" {operator} "))];
        Rewrite {
            help: "convert before the arithmetic".to_owned(),
            code: [code(left), operator, code(right)].concat(),
        }
    }
}

/// An operand of an operator, and the kind of code that it is.
#[derive(Clone, Copy, Debug)]
pub struct Operand {
    pub span: Span,
    pub written: OperandKind,
}

#[derive(Clone, Copy, Debug)]
pub enum OperandKind {
    String,
    Number,
    /// Any other value, which is interpolated.
    Value,
}

/// Suggests `left.concat(right)` for `left + right`.
#[must_use]
pub fn concatenation(left: Span, right: Span) -> Rewrite {
    Rewrite {
        help: "join them with `concat`".to_owned(),
        code: vec![
            Piece::Receiver(left),
            Piece::text(".concat("),
            Piece::Source(right),
            Piece::text(")"),
        ],
    }
}

/// Suggests `"a${b}c"` for `"a" + b + "c"`.
#[must_use]
pub fn one_string(operands: &[Operand]) -> Rewrite {
    let mut code = vec![Piece::text("\"")];
    for operand in operands {
        let Operand { span, written } = *operand;
        match written {
            OperandKind::String => code.push(Piece::Source(within_quotes(span))),
            OperandKind::Number => code.push(Piece::Source(span)),
            OperandKind::Value => {
                code.extend([
                    Piece::text("${"),
                    Piece::Interpolation(span),
                    Piece::text("}"),
                ]);
            }
        }
    }
    code.push(Piece::text("\""));
    Rewrite {
        help: "write one string".to_owned(),
        code,
    }
}

const fn within_quotes(string: Span) -> Span {
    Span {
        start: string.start + 1,
        end: string.end - 1,
    }
}

/// Suggests `42` for `"42"`.
#[must_use]
pub fn unquoted_numeral(digits: &str) -> Rewrite {
    Rewrite {
        help: "write a number".to_owned(),
        code: vec![Piece::text(digits)],
    }
}

/// Suggests `'a'` for `"a"`, where a byte is needed.
#[must_use]
pub fn unquoted_character(character: char) -> Rewrite {
    Rewrite {
        help: "write a character".to_owned(),
        code: vec![Piece::Text(format!("'{character}'"))],
    }
}
