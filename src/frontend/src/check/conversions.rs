//! Suggests what to write where a value of one type is needed as another.
//!
//! A suggestion that calls a method is made only if the type has that method.

use super::render::differ;
use super::{Checker, ModuleId, ModuleSite, PassError, Symbol, Ty, TypedSpan, View, h};
use crate::ast::{BinaryOp, Span};
use crate::diagnostic::Rewrite;
use crate::spelling;
use faun_diagnostics::conversions::{self, Conversion, Operand, OperandKind, concatenation};
use faun_diagnostics::types;

impl Checker<'_> {
    pub(super) fn is_sum(&self, operator: Symbol) -> bool {
        self.symbols.text(operator) == "add"
    }

    /// Suggests how to write the marked value, which has the type `actual`, as
    /// an `expected`.
    pub(super) fn convert(&self, error: PassError, actual: Ty, expected: Ty) -> PassError {
        let (module, span) = (error.at.module, error.at.span);
        let types = [actual, expected].map(|ty| self.env.infer.resolve(ty));
        if let ([true, _], Some(number)) = (types.map(|ty| self.is_text(ty)), self.number(types[1]))
            && let Some(string) = self.string_at(error.at)
        {
            return match self.string_as_number(string, number) {
                Some(number) => error.rewritten(number),
                None => error,
            };
        }
        // The error may mark a pattern, which can't be converted.
        let is_marked = |expression: &h::Expr| expression.span == span;
        if self.program.find_expression(module, is_marked).is_none() {
            return error;
        }
        if self.is_text(types[1])
            && let Some(string) = self.sum_as_string(module, span)
        {
            return error.rewritten(string);
        }
        let Some(conversion) = self.conversion(module, types) else {
            return error;
        };
        // `n - 1` on a `Nat` stops at zero, and `n / 2` drops the half. In
        // `(n - 1).to_int()` that happens before the conversion, so convert the
        // operands instead.
        let loses = |expression: &h::Expr| {
            expression.span == span
                && matches!(
                    expression.kind,
                    h::ExprKind::Binary(BinaryOp::Subtract | BinaryOp::Divide, ..)
                )
        };
        let is_wider = matches!(
            conversion,
            Conversion::Method(_) | Conversion::Rounding { .. }
        );
        if let Some(arithmetic) = self.program.find_expression(module, loses)
            && let h::ExprKind::Binary(operator, left, right) = &arithmetic.kind
            && is_wider
        {
            let symbol = if *operator == BinaryOp::Subtract {
                "-"
            } else {
                "/"
            };
            return error
                .rewritten(conversion.of_operands([operand(left), operand(right)], symbol));
        }
        error.rewritten(conversion.of(span))
    }

    /// Suggests one string in place of the arguments of a call.
    pub(super) fn arguments_as_string(&self, module: ModuleId, arguments: &[Span]) -> Rewrite {
        let operands: Vec<Operand> = arguments
            .iter()
            .filter_map(|&span| {
                self.program
                    .find_expression(module, |expression| expression.span == span)
                    .map(operand)
            })
            .collect();
        conversions::one_string(&operands)
    }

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

    /// Suggests the numeral or the character to write in place of a string,
    /// such as `12` for `"12"`.
    fn string_as_number(&self, string: &[h::StringPart], number: Symbol) -> Option<Rewrite> {
        let [h::StringPart::Text(text)] = string else {
            return None;
        };
        let string = std::str::from_utf8(text).ok()?;
        let is_numeral = !string.is_empty() && string.bytes().all(|byte| byte.is_ascii_digit());
        if is_numeral && !self.is_float(number) {
            return Some(conversions::unquoted_numeral(string));
        }
        let mut characters = string.chars();
        let is_byte = number == self.prelude.u8_;
        let character = characters.next().filter(|character| {
            is_byte && character.is_ascii_graphic() && !matches!(character, '\'' | '\\')
        })?;
        characters
            .next()
            .is_none()
            .then(|| conversions::unquoted_character(character))
    }

    /// Suggests a conversion for the operands of an operator that takes two
    /// values of one type. The error marks the right operand, but converting
    /// the left one may keep more of its value.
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
            let are_text = types.iter().all(|ty| self.is_text(*ty));
            return error.rewritten(self.joined_text(module, [left.span, right.span], are_text));
        }
        if is_string {
            return error;
        }
        let to_left = self.conversion(module, [right_type, left_type]);
        let to_right = self.conversion(module, [left_type, right_type]);
        match to_right {
            Some(to_right) if to_left.is_none_or(|to_left| to_right.fit() < to_left.fit()) => {
                error.rewritten(to_right.of(left.span))
            }
            _ => error,
        }
    }

    /// Explains a type variable that was probably meant as a type, as in
    /// `f : int -> int`. With a capital, `int` would be the name of a type.
    pub(super) fn meant_as_type(&self, error: PassError, variable: &str) -> Option<PassError> {
        let ty = self.type_spelled(error.at.module, variable)?;
        Some(types::variable_meant_as_type(error, ty))
    }

    /// Explains a signature's `[Nat]` where a list is passed. `[Nat]` is a row
    /// with the tag `Nat`, which is also the name of a type.
    pub(super) fn meant_as_list(&self, error: PassError, ty: Ty) -> Option<PassError> {
        let View::Variants([(tag, fields)], None) = ty.view() else {
            return None;
        };
        if !fields.is_empty() {
            return None;
        }
        let element = self.type_spelled(error.at.module, self.symbols.spelling(*tag))?;
        Some(types::tag_meant_as_element(error, element))
    }

    fn type_spelled(&self, module: ModuleId, variable: &str) -> Option<&str> {
        // A single letter such as `a` is a type variable, even if there is a
        // type `A`.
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

    /// Suggests putting the marked value in a string, if text is needed there.
    pub(super) fn interpolation_text(&self, error: PassError, expected: Ty) -> PassError {
        if self.is_text(expected) {
            let (module, span) = (error.at.module, error.at.span);
            let string = self.sum_as_string(module, span);
            error.rewritten(string.unwrap_or_else(|| Conversion::Interpolation.of(span)))
        } else {
            error
        }
    }

    /// Suggests what to write for `left + right`, together with each later `+`
    /// that adds to the same text.
    pub(super) fn joined_text(
        &self,
        module: ModuleId,
        [left, right]: [Span; 2],
        are_text: bool,
    ) -> Rewrite {
        let adds = |expression: &h::Expr| {
            sums(expression).any(|[first, second]| first.span == left && second.span == right)
        };
        let whole = self.program.find_expression(module, adds);
        let operands: Vec<Operand> = whole.map_or_else(Vec::new, |whole| {
            let mut after: Vec<&h::Expr> = Vec::new();
            for [first, second] in sums(whole) {
                after.push(second);
                if first.span == left {
                    after.push(first);
                    break;
                }
            }
            after.into_iter().rev().map(operand).collect()
        });
        let is_value = |operand: &Operand| matches!(operand.written, OperandKind::Value);
        if operands.is_empty() || are_text && operands.len() == 2 && operands.iter().all(is_value) {
            concatenation(left, right)
        } else {
            conversions::one_string(&operands)
        }
    }

    /// Suggests one string for the `+` that `span` marks or is an operand of.
    fn sum_as_string(&self, module: ModuleId, span: Span) -> Option<Rewrite> {
        let is_string = |operand: &h::Expr| matches!(operand.kind, h::ExprKind::String(_));
        let find = |test: &dyn Fn(&h::Expr) -> bool| self.program.find_expression(module, test);
        // Only the first `+` counts. If the string comes later, the operands
        // before it might be numbers to add.
        let marked = find(&|expression| expression.span == span)
            .and_then(|marked| sums(marked).last())
            .filter(|operands| operands.iter().any(|operand| is_string(operand)));
        let is_operand = |operands: &[&h::Expr; 2]| {
            operands.iter().any(|operand| operand.span == span)
                && operands.iter().any(|operand| is_string(operand))
        };
        let [first, second] = marked.or_else(|| {
            find(&|expression| sum(expression).is_some_and(|operands| is_operand(&operands)))
                .and_then(sum)
        })?;
        Some(self.joined_text(module, [first.span, second.span], false))
    }

    /// Follows the value at `at` to the use that needs it to have the type
    /// `ty`.
    ///
    /// The value can reach that use through a name bound to it, or through a
    /// function without a signature that is called with it. Returns `None` if
    /// there is no such use.
    pub(super) fn carried(&self, at: ModuleSite, ty: Ty) -> Option<Span> {
        let mut carried = None;
        let mut span = at.span;
        while let Some(next) = self.carrier(ModuleSite { span, ..at }, ty) {
            span = next;
            carried = Some(span);
        }
        carried
    }

    /// Returns the next use for [`Self::carried`] to follow. Each use ends
    /// after the one before, because a name is bound before it is used and a
    /// call contains its argument. The search therefore ends.
    fn carrier(&self, at: ModuleSite, ty: Ty) -> Option<Span> {
        // In a builder or an update of a nested field, a local is read at the
        // same place as the value it holds. That isn't a later use.
        let is_later = |expression: &h::Expr| expression.span.end > at.span.end;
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
                    && is_later(expression)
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
                    && is_later(expression)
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
            .or_else(|| self.interpolated(types))
            .or_else(|| self.wrapped(module, types))
    }

    /// Returns the conversion to the number type whose name in lower case is
    /// `target`. A few names from other languages work too, such as `float`.
    pub(super) fn conversion_to(&self, from: Ty, target: &str) -> Option<Conversion> {
        let prelude = self.prelude;
        let target = match target {
            "float" | "double" => "f64",
            "integer" => "int",
            exact => exact,
        };
        let to = [prelude.nat, prelude.int]
            .into_iter()
            .chain(prelude.words.iter().map(|word| word.ty))
            .chain(prelude.floats.iter().map(|float| float.ty))
            .find(|name| self.symbols.spelling(*name).to_lowercase() == target)?;
        let from = self.env.infer.resolve(from);
        if self.is_text(from) {
            return self
                .has_method(to, "from_str")
                .then(|| Conversion::Parsing(self.symbols.spelling(to).to_owned()));
        }
        self.number_to_number([from, Ty::named(to, Vec::new())])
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
            return Some(Conversion::Method(method));
        }
        let exact = format!("of_{suffix}");
        if self.has_method(to, &exact) {
            return Some(Conversion::Function(format!("{target}.{exact}")));
        }
        let number = target.to_owned();
        let method = format!("round_of_{suffix}");
        if self.has_method(to, &method) {
            return Some(Conversion::Rounding { number, method });
        }
        if self.is_float(from) {
            return (!self.is_float(to) && self.has_method(from, "integer_part"))
                .then_some(Conversion::IntegerPart);
        }
        // `abs` would have the right type but hide a mistake. An index below
        // zero would then select another element.
        if to == self.prelude.nat {
            let checked = format!("from_{suffix}");
            return self
                .has_method(to, &checked)
                .then(|| Conversion::Checked(format!("{target}.{checked}")));
        }
        self.has_method(to, "wrap")
            .then_some(Conversion::LowBits(number))
    }

    /// Returns the conversion that takes the value out of a `Result`, if the
    /// value has the type that is needed.
    fn unwrapped(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        let value = self.success(from)?;
        let is_known = |ty: Ty| !matches!(ty.view(), View::Var(_));
        (is_known(value) && is_known(to) && !differ(value, to)).then(|| self.value_or_fallback())
    }

    pub(super) fn value_or_fallback(&self) -> Conversion {
        if self.returns_result() {
            Conversion::TriedValue
        } else {
            Conversion::ValueOrFallback
        }
    }

    /// Returns the conversion that parses text as a number or gives its bytes.
    fn parsed(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if self.is_text(from) && self.is_bytes(to) {
            return Some(Conversion::Utf8Bytes);
        }
        let number = self.number(to).filter(|_| self.is_text(from))?;
        self.has_method(number, "from_str")
            .then(|| Conversion::Parsing(self.symbols.spelling(number).to_owned()))
    }

    fn interpolated(&self, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if !self.is_text(to) || self.is_text(from) {
            return None;
        }
        if self.is_bytes(from) {
            return Some(Conversion::Decoding);
        }
        self.is_printable(from).then_some(Conversion::Interpolation)
    }

    /// Returns the conversion that wraps a value in the `Ok` or the wrapper
    /// that is needed.
    fn wrapped(&self, module: ModuleId, [from, to]: [Ty; 2]) -> Option<Conversion> {
        if let Some(value) = self.success(to) {
            let is_value = match from.view() {
                View::Var(_) | View::Variants(..) => false,
                View::Record(fields, _) => !fields.is_empty(),
                _ => self.success(from).is_none(),
            };
            return (is_value && !differ(from, value)).then_some(Conversion::WrapInOk);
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
        (is_visible && matches!(from.view(), View::Record(..)) && !differ(from, record))
            .then(|| Conversion::WrapRecord(self.symbols.spelling(constructor).to_owned()))
    }

    /// Returns the type of the value in `Ok`, if `ty` is a `Result`.
    pub(super) fn success(&self, ty: Ty) -> Option<Ty> {
        match ty.view() {
            View::Named(name, &[value, _]) if name == self.prelude.result => {
                Some(self.env.infer.resolve(value))
            }
            _ => None,
        }
    }

    /// Returns whether the definition being checked has a signature that
    /// returns a `Result`. Its body can then use `?`.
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

    pub(super) fn is_bytes(&self, ty: Ty) -> bool {
        matches!(ty.view(), View::Named(name, &[element]) if name == self.prelude.list
            && matches!(element.view(), View::Named(byte, []) if byte == self.prelude.u8_))
    }

    /// Returns whether a value of the type can be interpolated in a string.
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

/// Returns the operands of each `+` in `a + b + c`, starting with the last `+`.
fn sums(expression: &h::Expr) -> impl Iterator<Item = [&h::Expr; 2]> {
    std::iter::successors(sum(expression), |[left, _]| sum(left))
}

fn sum(expression: &h::Expr) -> Option<[&h::Expr; 2]> {
    match &expression.kind {
        h::ExprKind::Binary(BinaryOp::Add, left, right) => Some([left, right]),
        _ => None,
    }
}

const fn operand(expression: &h::Expr) -> Operand {
    let written = match expression.kind {
        h::ExprKind::String(_) => OperandKind::String,
        h::ExprKind::Number(_) | h::ExprKind::Decimal(..) => OperandKind::Number,
        _ => OperandKind::Value,
    };
    Operand {
        span: expression.span,
        written,
    }
}
