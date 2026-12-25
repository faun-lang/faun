//! Reports errors in the calls that a record builder expands to.
//!
//! Resolution expands `f.{a: x, b: y}` into calls of `f`, which are checked
//! like other calls. If a field doesn't fit, or `f` doesn't take three
//! arguments, the error is about the builder that the program wrote.

use super::{Checker, ModuleId, PassError, Symbol, Ty, View, h, show};
use faun_diagnostics::calls::{self, BuiltField};

impl Checker<'_> {
    /// The error for a field that doesn't fit the parameter that it is passed
    /// to.
    pub(super) fn built_field_mismatch(
        &self,
        module: ModuleId,
        head: &h::Expr,
        argument: &h::Expr,
        field: Symbol,
        (found, parameter): (Ty, Ty),
    ) -> PassError {
        let found = show(self.env.infer.resolve(found), &self.names);
        let field = self.symbols.text(field);
        let (expected, function) = match head.kind {
            h::ExprKind::Global(function) => (
                self.paired_shape(function, parameter),
                Some(self.symbols.spelling(function)),
            ),
            _ => (show(self.env.infer.resolve(parameter), &self.names), None),
        };
        calls::built_field(BuiltField {
            field,
            found: &found,
            expected: &expected,
            function,
        })
        .at(module, argument.span)
    }

    /// The error for a function that doesn't take a builder's three arguments,
    /// which are the record so far, a field and a function.
    pub(super) fn miscounted_builder(
        &self,
        module: ModuleId,
        head: &h::Expr,
        parameters: usize,
    ) -> PassError {
        let function = match head.kind {
            h::ExprKind::Global(function) => Some(self.symbols.spelling(function)),
            _ => None,
        };
        calls::miscounted_builder(function, parameters).at(module, head.span)
    }

    /// The type that a builder's function takes, such as `Result(_, e)`.
    ///
    /// The arguments that differ between its first two parameters are shown as
    /// `_`. The others are shown as inferred, or by their name in the signature
    /// if they are still unknown.
    fn paired_shape(&self, function: Symbol, parameter: Ty) -> String {
        let parameter = self.env.infer.resolve(parameter);
        let written = self.written_arguments(function);
        let View::Named(shape, arguments) = parameter.view() else {
            return show(parameter, &self.names);
        };
        if written.len() != arguments.len() {
            return show(parameter, &self.names);
        }
        let shown: Vec<String> = arguments
            .iter()
            .zip(&written)
            .map(|(ty, written)| {
                let ty = self.env.infer.resolve(*ty);
                match (written, ty.view()) {
                    (Written::Varies, _) => "_".to_owned(),
                    (Written::Shared(Some(name)), View::Var(_)) => name.clone(),
                    (Written::Shared(_), _) => show(ty, &self.names),
                }
            })
            .collect();
        format!("{}({})", self.symbols.spelling(shape), shown.join(", "))
    }

    /// Compares the type arguments of the first two parameters of `function`.
    /// The result is empty unless both parameters have the same named type.
    fn written_arguments(&self, function: Symbol) -> Vec<Written> {
        let Some(scheme) = self.env.values.get(&function) else {
            return Vec::new();
        };
        let View::Function(&[first, second, ..], _) = scheme.ty.view() else {
            return Vec::new();
        };
        let (View::Named(shape, firsts), View::Named(other, seconds)) =
            (first.view(), second.view())
        else {
            return Vec::new();
        };
        if shape != other || firsts.len() != seconds.len() {
            return Vec::new();
        }
        let names = self.env.variable_names.get(&function);
        firsts
            .iter()
            .zip(seconds)
            .map(|(first, second)| {
                if first != second {
                    return Written::Varies;
                }
                let View::Var(variable) = first.view() else {
                    return Written::Shared(None);
                };
                let name = names.and_then(|names| {
                    names
                        .iter()
                        .find(|(_, index)| **index == variable)
                        .map(|(name, _)| self.symbols.text(*name).to_owned())
                });
                Written::Shared(name)
            })
            .collect()
    }
}

/// A type argument in the first two parameters of a builder's function.
enum Written {
    /// The two parameters have different arguments, such as `a` and `b`.
    Varies,
    /// Both parameters have the same argument, such as `e`. This holds its name
    /// in the signature.
    Shared(Option<String>),
}
