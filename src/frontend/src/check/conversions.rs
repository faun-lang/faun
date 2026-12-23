//! What to write where a value of one type is needed as another.
//!
//! A conversion is suggested only where the types have the method it calls,
//! and the names of those methods follow `docs/STYLE.md`.

use super::render::differ;
use super::{Checker, ModuleId, ModuleSite, PassError, Symbol, Ty, TypedSpan, View, h};
use crate::ast::Span;
use crate::diagnostic::{Advised, Piece, Rewrite};
use crate::spelling;

/// The code around a value that turns it into another type.
pub(super) struct Conversion {
    help: String,
    before: String,
    value: fn(Span) -> Piece,
    after: String,
    fit: Fit,
}

/// How well a conversion keeps a value, the best first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fit {
    /// Every value keeps its meaning.
    Exact,
    Lossy,
    /// The conversion returns a `Result`.
    Partial,
}

impl Conversion {
    fn call(help: impl Into<String>, function: &str, fit: Fit) -> Self {
        Self {
            help: help.into(),
            before: format!("{function}("),
            value: Piece::Source,
            after: ")".to_owned(),
            fit,
        }
    }

    fn method(help: impl Into<String>, method: &str, fit: Fit) -> Self {
        Self {
            help: help.into(),
            before: String::new(),
            value: Piece::Receiver,
            after: format!(".{method}"),
            fit,
        }
    }

    fn splice() -> Self {
        Self {
            help: "splice the value into a string".to_owned(),
            before: "\"${".to_owned(),
            value: Piece::Splice,
            after: "}\"".to_owned(),
            fit: Fit::Exact,
        }
    }

    /// The conversion of a list whose elements need this one.
    fn of_each(self) -> Option<Self> {
        (self.fit != Fit::Partial).then(|| Self {
            help: "convert each element".to_owned(),
            before: String::new(),
            value: Piece::Receiver,
            after: format!(".map(|x| {}x{})", self.before, self.after),
            fit: self.fit,
        })
    }

    pub(super) fn of(self, span: Span) -> Rewrite {
        Rewrite {
            help: self.help,
            code: vec![
                Piece::Text(self.before),
                (self.value)(span),
                Piece::Text(self.after),
            ],
        }
    }
}

/// An operand of a `+` that joins text.
pub(super) struct Operand {
    pub(super) span: Span,
    /// Whether the operand is no string, and is spliced into one.
    pub(super) is_spliced: bool,
}

/// `left + right` written with `concat`.
pub(super) fn concatenation(left: Operand, right: Operand) -> Rewrite {
    let written = |operand: Operand, whole: fn(Span) -> Piece| {
        if operand.is_spliced {
            Conversion::splice().of(operand.span).code
        } else {
            vec![whole(operand.span)]
        }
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

impl Checker<'_> {
    pub(super) fn is_sum(&self, operator: Symbol) -> bool {
        self.symbols.text(operator) == "add"
    }

    /// Say how to write the marked value, an `actual`, where an `expected`
    /// is needed.
    pub(super) fn convert(&self, error: PassError, actual: Ty, expected: Ty) -> PassError {
        let (module, span) = (error.at.module, error.at.span);
        let types = [actual, expected].map(|ty| self.env.infer.resolve(ty));
        if let ([true, _], Some(number)) = (types.map(|ty| self.is_text(ty)), self.number(types[1]))
            && let Some(string) = self.string_at(error.at)
        {
            return match self.string_as_number(string, number) {
                Some((help, code)) => error.rewrite(help, vec![Piece::Text(code)]),
                None => error,
            };
        }
        // Only an expression is converted, not a pattern.
        let is_marked = |expression: &h::Expr| expression.span == span;
        if self.program.find_expression(module, is_marked).is_none() {
            return error;
        }
        match self.conversion(module, types) {
            Some(conversion) => error.rewritten(conversion.of(span)),
            None => error,
        }
    }

    /// The parts of the string written at `at`.
    fn string_at(&self, at: ModuleSite) -> Option<&[h::StringPart]> {
        let is_string = |expression: &h::Expr| {
            expression.span == at.span && matches!(expression.kind, h::ExprKind::String(_))
        };
        let string = self.program.find_expression(at.module, is_string)?;
        match &string.kind {
            h::ExprKind::String(parts) => Some(parts),
            _ => None,
        }
    }

    /// The numeral or the character that a string stands for.
    fn string_as_number(
        &self,
        string: &[h::StringPart],
        number: Symbol,
    ) -> Option<(&'static str, String)> {
        let [h::StringPart::Text(text)] = string else {
            return None;
        };
        let string = std::str::from_utf8(text).ok()?;
        let is_numeral = !string.is_empty() && string.bytes().all(|byte| byte.is_ascii_digit());
        if is_numeral && !self.is_float(number) {
            return Some(("write a numeral", string.to_owned()));
        }
        let mut characters = string.chars();
        let is_byte = number == self.prelude.u8_;
        let character = characters.next().filter(|character| {
            is_byte && character.is_ascii_graphic() && !matches!(character, '\'' | '\\')
        })?;
        characters
            .next()
            .is_none()
            .then(|| ("write a character", format!("'{character}'")))
    }

    /// Say how to write the operands of an operator that takes two values of
    /// one type. The error marks the right one, but the left may have the
    /// conversion that keeps more of its value.
    pub(super) fn convert_operands(
        &self,
        error: PassError,
        operator: Symbol,
        [left, right]: [TypedSpan; 2],
    ) -> PassError {
        let module = error.at.module;
        let is_string = self.string_at(error.at).is_some();
        if error.at.span != right.span || (is_string && error.rewrite.is_some()) {
            return error;
        }
        let types = [left.ty, right.ty].map(|ty| self.env.infer.resolve(ty));
        let [left_type, right_type] = types;
        let has_text = types.iter().any(|ty| self.is_text(*ty));
        if has_text && types.iter().all(|ty| self.is_printable(*ty)) && self.is_sum(operator) {
            let operand = |ty, span| Operand {
                span,
                is_spliced: !self.is_text(ty),
            };
            return error.rewritten(concatenation(
                operand(left_type, left.span),
                operand(right_type, right.span),
            ));
        }
        if is_string {
            return error;
        }
        let to_left = self.conversion(module, [right_type, left_type]);
        let to_right = self.conversion(module, [left_type, right_type]);
        match to_right {
            Some(to_right) if to_left.is_none_or(|to_left| to_right.fit < to_left.fit) => {
                error.rewritten(to_right.of(left.span))
            }
            _ => error,
        }
    }

    /// A type variable whose name is a type's but for its capital, as in
    /// `f : int -> int`.
    pub(super) fn meant_as_type(&self, error: PassError, variable: &str) -> Option<PassError> {
        let ty = self.type_spelled(error.at.module, variable)?;
        let error = error.note("a lowercase name in a signature is a type variable");
        Some(error.did_you_mean(Some(ty)))
    }

    fn type_spelled(&self, module: ModuleId, variable: &str) -> Option<&str> {
        // `a` names a type variable, whatever a type `A` is.
        if variable.len() < 2 {
            return None;
        }
        let (first, rest) = variable.split_at(1);
        let capitalized = format!("{}{rest}", first.to_uppercase());
        let familiar = spelling::familiar_type(&capitalized);
        let own = self
            .program
            .data
            .values()
            .filter(|data| data.module == module);
        let prelude = self.prelude;
        [
            prelude.nat,
            prelude.int,
            prelude.str_,
            prelude.bool_,
            prelude.list,
        ]
        .into_iter()
        .chain(prelude.words.iter().map(|word| word.ty))
        .chain(prelude.floats.iter().map(|float| float.ty))
        .chain(own.map(|data| data.name))
        .map(|name| self.symbols.spelling(name))
        .find(|name| *name == familiar.unwrap_or(&capitalized))
    }

    /// Splice the marked number into a string, where text is needed.
    pub(super) fn splice_text(&self, error: PassError, expected: Ty) -> PassError {
        if self.is_text(expected) {
            let span = error.at.span;
            error.rewritten(Conversion::splice().of(span))
        } else {
            error
        }
    }

    /// The use that needs `ty` of the value at `at`, where the value only
    /// takes that type through a name bound to it or a generic function
    /// called with it.
    pub(super) fn carried(&self, at: ModuleSite, ty: Ty) -> Option<Span> {
        let mut carried = None;
        let mut span = at.span;
        while let Some(next) = self.carrier(ModuleSite { span, ..at }, ty) {
            // A name is bound before it is used, and a call contains what it
            // is passed, so this ends.
            span = next;
            carried = Some(span);
        }
        carried
    }

    fn carrier(&self, at: ModuleSite, ty: Ty) -> Option<Span> {
        let has_type = |expression: &h::Expr| {
            let recorded = self.recorded_type(expression);
            recorded.is_some_and(|found| self.env.infer.resolve(found) == ty)
        };
        if let Some(name) = self.program.bound_to(at) {
            let is_misused = |expression: &h::Expr| {
                let at = ModuleSite {
                    span: expression.span,
                    ..at
                };
                expression.kind == h::ExprKind::Local(name.local)
                    && self.work.causes.contains_key(&at)
                    && has_type(expression)
            };
            let misused = name
                .scope
                .exprs()
                .find_map(|expression| expression.find(&is_misused));
            return misused.map(|expression| expression.span);
        }
        let is_carrier = |expression: &h::Expr| match &expression.kind {
            h::ExprKind::Call(head, arguments) => {
                matches!(head.kind, h::ExprKind::Global(name) if self.is_unsigned(name))
                    && matches!(&arguments[..], [argument] if argument.span == at.span)
                    && has_type(expression)
            }
            _ => false,
        };
        let call = self.program.find_expression(at.module, is_carrier)?;
        Some(call.span)
    }

    fn conversion(&self, module: ModuleId, types: [Ty; 2]) -> Option<Conversion> {
        if let [
            View::Named(from, &[from_element]),
            View::Named(to, &[to_element]),
        ] = types.map(Ty::view)
            && [from, to] == [self.prelude.list; 2]
        {
            let elements = [from_element, to_element];
            return self.conversion(module, elements)?.of_each();
        }
        self.number_to_number(types)
            .or_else(|| self.unwrapped(types))
            .or_else(|| self.parsed(types))
            .or_else(|| self.spliced(types))
            .or_else(|| self.wrapped(module, types))
    }

    /// The conversion of a number to the number type whose name in lower case
    /// is `target`.
    pub(super) fn conversion_to(&self, from: Ty, target: &str) -> Option<Conversion> {
        let prelude = self.prelude;
        let to = [prelude.nat, prelude.int]
            .into_iter()
            .chain(prelude.words.iter().map(|word| word.ty))
            .chain(prelude.floats.iter().map(|float| float.ty))
            .find(|name| self.symbols.spelling(*name).to_lowercase() == target)?;
        self.number_to_number([self.env.infer.resolve(from), Ty::named(to, Vec::new())])
    }

    fn number_to_number(&self, types: [Ty; 2]) -> Option<Conversion> {
        let [from, to] = types.map(|ty| self.number(ty));
        let (from, to) = (from?, to?);
        if from == to {
            return None;
        }
        let [source, target] = [from, to].map(|name| self.symbols.spelling(name));
        let suffix = source.to_lowercase();
        let method = format!("to_{}", target.to_lowercase());
        if self.has_method(from, &method) {
            return Some(Conversion::method(
                "convert it",
                &format!("{method}()"),
                Fit::Exact,
            ));
        }
        let exact = format!("of_{suffix}");
        if self.has_method(to, &exact) {
            let function = format!("{target}.{exact}");
            return Some(Conversion::call("convert it", &function, Fit::Exact));
        }
        let rounded = format!("round_of_{suffix}");
        if self.has_method(to, &rounded) {
            let help = format!("round it to an `{target}`");
            let function = format!("{target}.{rounded}");
            return Some(Conversion::call(help, &function, Fit::Lossy));
        }
        if self.is_float(from) {
            let help = "take its integer part, an `Int` in a `Result`";
            return (!self.is_float(to) && self.has_method(from, "integer_part"))
                .then(|| Conversion::method(help, "integer_part()", Fit::Partial));
        }
        // `abs` would fit the types and hide a mistake: a position below zero
        // would name another element.
        if to == self.prelude.nat {
            return self.has_method(to, &format!("from_{suffix}")).then(|| {
                let function = format!("{target}.from_{suffix}");
                Conversion::call(
                    "convert it, which returns a `Result`",
                    &function,
                    Fit::Partial,
                )
            });
        }
        let bits = target.trim_start_matches(char::is_alphabetic);
        let help = format!("keep its low {bits} bits");
        self.has_method(to, "wrap")
            .then(|| Conversion::call(help, &format!("{target}.wrap"), Fit::Lossy))
    }

    /// The value in a `Result`, where only the value is needed.
    fn unwrapped(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        let value = self.success(from)?;
        let is_known = |ty: Ty| !matches!(ty.view(), View::Var(_));
        (is_known(value) && is_known(to) && !differ(value, to)).then(|| self.value_or_fallback())
    }

    pub(super) fn value_or_fallback(&self) -> Conversion {
        let help = if self.returns_result() {
            "take the value out with `?`, or give a fallback for an `Error`"
        } else {
            "take the value out, with a fallback for an `Error`"
        };
        Conversion::method(help, "ok_or(…)", Fit::Partial)
    }

    /// Text parsed as a number, or as its bytes.
    fn parsed(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if self.is_text(from) && self.is_bytes(to) {
            let help = "take its UTF-8 bytes";
            return Some(Conversion::method(help, "to_utf8()", Fit::Exact));
        }
        let number = self.number(to).filter(|_| self.is_text(from))?;
        self.has_method(number, "from_str").then(|| {
            let function = format!("{}.from_str", self.symbols.spelling(number));
            Conversion::call(
                "parse it, which returns a `Result`",
                &function,
                Fit::Partial,
            )
        })
    }

    fn spliced(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if !self.is_text(to) || self.is_text(from) {
            return None;
        }
        if self.is_bytes(from) {
            let help = "decode it, which returns a `Result`";
            return Some(Conversion::call(help, "Str.from_utf8", Fit::Partial));
        }
        self.is_printable(from).then(Conversion::splice)
    }

    /// The value in the `Ok` or the wrapper that is needed.
    fn wrapped(&self, module: ModuleId, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if let Some(value) = self.success(to) {
            let is_value = match from.view() {
                View::Var(_) | View::Variants(..) => false,
                View::Record(fields, _) => !fields.is_empty(),
                _ => self.success(from).is_none(),
            };
            return (is_value && !differ(from, value))
                .then(|| Conversion::call("wrap it in `Ok`", "Ok", Fit::Exact));
        }
        let View::Named(owner, _) = to.view() else {
            return None;
        };
        let constructor = *self.env.record_wrappers.get(&owner)?;
        let View::Function(&[record], _) = self.env.constructors.get(&constructor)?.ty.view()
        else {
            return None;
        };
        let is_visible = self.program.visible_constructors[&module].contains(&constructor);
        (is_visible && matches!(from.view(), View::Record(..)) && !differ(from, record)).then(
            || {
                let name = self.symbols.spelling(constructor);
                Conversion::call(format!("wrap the record in `{name}`"), name, Fit::Exact)
            },
        )
    }

    /// The type of the value in an `Ok`, where `ty` is a `Result`.
    pub(super) fn success(&self, ty: Ty) -> Option<Ty> {
        match ty.view() {
            View::Named(name, &[value, _]) if name == self.prelude.result => {
                Some(self.env.infer.resolve(value))
            }
            _ => None,
        }
    }

    /// Whether the signature of the definition being checked returns a
    /// `Result`, so that its body can use `?`.
    pub(super) fn returns_result(&self) -> bool {
        self.work.signature.is_some_and(|signature| {
            matches!(signature.result, h::Type::Named(name, _) if name == self.prelude.result)
        })
    }

    fn number(&self, ty: Ty) -> Option<Symbol> {
        match ty.view() {
            View::Named(name, []) if self.is_numeric(ty) => Some(name),
            _ => None,
        }
    }

    fn is_float(&self, name: Symbol) -> bool {
        self.prelude.floats.iter().any(|float| float.ty == name)
    }

    pub(super) fn is_text(&self, ty: Ty) -> bool {
        matches!(ty.view(), View::Named(name, []) if name == self.prelude.str_)
    }

    fn is_bytes(&self, ty: Ty) -> bool {
        matches!(ty.view(), View::Named(name, &[element]) if name == self.prelude.list
            && matches!(element.view(), View::Named(byte, []) if byte == self.prelude.u8_))
    }

    /// Whether a string can splice a value of the type.
    fn is_printable(&self, ty: Ty) -> bool {
        let all = |parts: &[Ty]| parts.iter().all(|part| self.is_printable(*part));
        match self.env.infer.resolve(ty).view() {
            View::Named(name, arguments) => self.has_method(name, "inspect") && all(arguments),
            View::Tuple(members) => all(members),
            View::Record(fields, None) => {
                !fields.is_empty() && fields.iter().all(|(_, field)| self.is_printable(*field))
            }
            View::Variants(tags, None) => {
                !tags.is_empty() && tags.iter().all(|(_, fields)| all(fields))
            }
            _ => false,
        }
    }

    pub(super) fn has_method(&self, owner: Symbol, method: &str) -> bool {
        self.symbols
            .find(method)
            .and_then(|method| self.env.methods.get(&method))
            .is_some_and(|found| found.iter().any(|method| method.owner == owner))
    }
}
