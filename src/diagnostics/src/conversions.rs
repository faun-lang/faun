//! What to write where a value of one type is needed as another.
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
    /// The value in a `Result`, where the body cannot.
    ValueOrFallback,
    /// The type of the number that a string is read as.
    Parsing(String),
    Utf8Bytes,
    Decoding,
    Splice,
    WrapInOk,
    /// The constructor that holds the record.
    WrapRecord(String),
    OfEach(Box<Self>),
}

/// How well a conversion keeps a value, the best first.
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
            | Self::Splice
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

    /// The conversion of a list whose elements need this one.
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
            Self::Splice => "splice the value into a string".to_owned(),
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
            Self::Splice => Around {
                before: "\"${".to_owned(),
                value: Piece::Splice,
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

    /// The conversion of the value at `span`.
    #[must_use]
    pub fn of(&self, span: Span) -> Rewrite {
        Rewrite {
            help: self.help(),
            code: self.code(span),
        }
    }
}

/// An operand of a `+` that joins text.
#[derive(Clone, Copy, Debug)]
pub struct Operand {
    pub span: Span,
    pub written: OperandKind,
}

#[derive(Clone, Copy, Debug)]
pub enum OperandKind {
    Text,
    /// Its digits can be written in a string.
    Numeral,
    /// Any other value, which is spliced into a string.
    Value,
}

/// `left + right` written with `concat`.
#[must_use]
pub fn concatenation(left: Operand, right: Operand) -> Rewrite {
    let written = |operand: Operand, whole: fn(Span) -> Piece| match operand.written {
        OperandKind::Text => vec![whole(operand.span)],
        OperandKind::Numeral => vec![
            Piece::text("\""),
            Piece::Source(operand.span),
            Piece::text("\""),
        ],
        OperandKind::Value => Conversion::Splice.code(operand.span),
    };
    let mut code = written(left, Piece::Receiver);
    code.push(Piece::text(".concat("));
    code.extend(written(right, Piece::Source));
    code.push(Piece::text(")"));
    Rewrite {
        help: "join them with `concat`".to_owned(),
        code,
    }
}

/// A string of `digits` stands for a numeral.
#[must_use]
pub fn unquoted_numeral(digits: &str) -> Rewrite {
    Rewrite {
        help: "write a number".to_owned(),
        code: vec![Piece::text(digits)],
    }
}

/// A string of one character stands for its byte.
#[must_use]
pub fn unquoted_character(character: char) -> Rewrite {
    Rewrite {
        help: "write a character".to_owned(),
        code: vec![Piece::Text(format!("'{character}'"))],
    }
}
