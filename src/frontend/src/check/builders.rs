//! Report a record builder's calls that do not fit its function.
//!
//! Resolution expands `f.{a: x, b: y}` into calls of `f`, which are
//! checked as any others. A field that does not fit, or a function that does
//! not take three arguments, is reported here as the builder's.

use super::{Advised, Checker, ModuleId, PassError, Symbol, Ty, View, counted, h, show};
use crate::diagnostic::with_article;

impl Checker<'_> {
    /// A builder's field that does not fit the parameter its function
    /// passes it to.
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
        let (expected, called) = match head.kind {
            h::ExprKind::Global(function) => (
                self.paired_shape(function, parameter),
                self.symbols.spelling(function),
            ),
            _ => (
                show(self.env.infer.resolve(parameter), &self.names),
                "the function",
            ),
        };
        let message = format!(
            "field `{field}` is {}, not {}",
            with_article(&found),
            with_article(&expected)
        );
        PassError::at(module, argument.span, message)
            .label(format!("expected `{expected}`"))
            .note(format!(
                "`{called}` is passed each field, so each must be {}",
                with_article(&expected)
            ))
    }

    /// A builder's function that does not take the record so far, a field
    /// and a function.
    pub(super) fn miscounted_builder(
        &self,
        module: ModuleId,
        head: &h::Expr,
        parameters: usize,
    ) -> PassError {
        let called = match head.kind {
            h::ExprKind::Global(function) => format!("`{}`", self.symbols.spelling(function)),
            _ => "this function".to_owned(),
        };
        let message = format!(
            "{called} takes {}, and a builder passes three",
            counted(parameters, "argument")
        );
        PassError::at(module, head.span, message)
            .note("a builder passes its function two values and a function that combines them, as `Result.map2(a, b, |x, y| …)`")
            .help("name a function of three parameters before `.{`, such as `Result.map2`")
    }

    /// The shape a builder's function takes, as `Result(_, e)`: what varies
    /// between its first two parameters is left out, and what they share is
    /// shown as now known, or by its name in the signature.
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

    /// For each argument of the type of `function`'s first parameter, whether
    /// it differs from the second parameter's, and the name the signature
    /// gives it otherwise.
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

/// An argument of the type a builder's function pairs.
enum Written {
    /// It differs between the two values paired, as `a` and `b` do.
    Varies,
    /// It is the same in both, as `e` is, with its name in the signature.
    Shared(Option<String>),
}
