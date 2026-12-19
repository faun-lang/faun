//! Type a record builder: a call of a pairing function with one record.
//!
//! `Result.map2(r)`, where `Result.map2` pairs two `Result`s and `r` is a
//! record of `Result`s, is typed as the calls it stands for. The first pairs
//! the first two fields with a lambda building a record of their values, and
//! each later call pairs the record so far with the next field. Fields are
//! taken in name order, as the record's type keeps them, so a record held by
//! a name builds what the same record written in place does.

use super::{
    Advised, Checker, ModuleId, PassError, Symbol, Ty, View, WrittenCall, counted, h, show,
};
use crate::ast::{Arrow, Span};
use crate::diagnostic::ModuleSite;

/// The calls one builder stands for, which elaboration writes out.
#[derive(Clone, Debug)]
pub(super) struct Build {
    /// The record's fields, in name order, with their types.
    pub(super) fields: Vec<(Symbol, Ty)>,
    pub(super) record: Ty,
    /// The second field onward each make one call.
    pub(super) steps: Vec<BuildStep>,
}

/// One call of the pairing function and the lambda it is passed.
#[derive(Clone, Debug)]
pub(super) struct BuildStep {
    pub(super) function: Ty,
    pub(super) result: Ty,
    pub(super) combine: Ty,
    /// The lambda's parameters: the first field's value or the record so
    /// far, and the added field's value.
    pub(super) so_far: Ty,
    pub(super) added: Ty,
    pub(super) built: Ty,
    /// The fields read from the record so far, from the third step on.
    pub(super) kept: Vec<Ty>,
}

impl Build {
    pub(super) fn resolved(&self, resolve: impl Fn(Ty) -> Ty) -> Self {
        Self {
            fields: self
                .fields
                .iter()
                .map(|(name, ty)| (*name, resolve(*ty)))
                .collect(),
            record: resolve(self.record),
            steps: self
                .steps
                .iter()
                .map(|step| BuildStep {
                    function: resolve(step.function),
                    result: resolve(step.result),
                    combine: resolve(step.combine),
                    so_far: resolve(step.so_far),
                    added: resolve(step.added),
                    built: resolve(step.built),
                    kept: step.kept.iter().map(|ty| resolve(*ty)).collect(),
                })
                .collect(),
        }
    }
}

impl Checker<'_> {
    /// Whether `ty` is `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)`, the
    /// shape of a function that builds records.
    pub(super) fn pairs(&self, ty: Ty) -> bool {
        let resolve = |ty: Ty| self.env.infer.resolve(ty);
        let View::Function(&[first, second, combine], result) = resolve(ty).view() else {
            return false;
        };
        let (
            View::Named(shape, [left, rest @ ..]),
            View::Named(other, [right, other_rest @ ..]),
            View::Function(&[left_taken, right_taken], combined),
            View::Named(produced, [made, produced_rest @ ..]),
        ) = (
            resolve(first).view(),
            resolve(second).view(),
            resolve(combine).view(),
            resolve(result).view(),
        )
        else {
            return false;
        };
        let variables = [*left, *right, combined].map(resolve);
        variables
            .iter()
            .all(|variable| matches!(variable.view(), View::Var(_) | View::Rigid(_)))
            && variables[0] != variables[1]
            && variables[0] != variables[2]
            && variables[1] != variables[2]
            && shape == other
            && shape == produced
            && resolve(left_taken) == variables[0]
            && resolve(right_taken) == variables[1]
            && resolve(*made) == variables[2]
            && rest == other_rest
            && rest == produced_rest
    }

    /// Type a call of a pairing function with one argument as the calls a
    /// field at a time that it stands for.
    pub(super) fn built_record(
        &mut self,
        module: ModuleId,
        call: WrittenCall<'_>,
        function: Symbol,
    ) -> Result<Ty, PassError> {
        let name = self.symbols.spelling(function).to_owned();
        if !self.env.pairings.contains(&function) {
            let message = format!("`{name}` needs a written signature to build a record");
            return Err(PassError::at(module, call.head.span, message)
                .note(BUILDER_NOTE)
                .help(format!(
                    "write the signature of `{name}`, such as `{name} : (F(a, e), F(b, e), (a, b) -> c) -> F(c, e)`, or pass it three arguments"
                )));
        }
        let [argument] = call.arguments else {
            unreachable!("a builder has one argument")
        };
        let record = call.argument_types[0];
        let mut fields = match self.env.infer.resolve(record).view() {
            View::Record(fields, None) => fields.to_vec(),
            View::Record(_, Some(_)) | View::Var(_) => {
                return Err(PassError::at(
                    module,
                    argument.span,
                    "a builder needs every field of its record, and this record's fields are not known here",
                )
                .note(BUILDER_NOTE)
                .help("write the record's type in a signature"));
            }
            _ => {
                let shown = show(self.env.infer.resolve(record), &self.names);
                let message = format!("a builder takes a record, and this is a `{shown}`");
                return Err(PassError::at(module, argument.span, message)
                    .note(BUILDER_NOTE)
                    .help(format!(
                        "pass `{name}` a record of two fields or more, or three arguments"
                    )));
            }
        };
        // A type keeps its fields by symbol; a builder pairs them by name.
        self.symbols.sort_named(&mut fields);
        if fields.len() < 2 {
            let message = format!(
                "a builder needs two fields or more, and this record has {}",
                if fields.is_empty() { "none" } else { "one" }
            );
            return Err(PassError::at(module, argument.span, message)
                .note(BUILDER_NOTE)
                .help(format!("add a field, or pass `{name}` three arguments")));
        }
        let field_span = |at: usize| match &argument.kind {
            h::ExprKind::Record(written) => written
                .iter()
                .find(|(written, _)| *written == fields[at].0)
                .map_or(argument.span, |(_, value)| value.span),
            _ => argument.span,
        };
        let mut steps = Vec::with_capacity(fields.len() - 1);
        let mut so_far = fields[0].1;
        for added in 1..fields.len() {
            let instance = self.instance(module, call.head.span, function)?;
            let View::Function(&[first, second, combine], result) =
                self.env.infer.resolve(instance).view()
            else {
                unreachable!("a pairing function takes three parameters")
            };
            let at = ModuleSite {
                module,
                span: field_span(0),
            };
            if added == 1 {
                self.builder_field(at, function, fields[0], first)?;
            } else {
                self.unify_at(module, call.span, &first, &so_far)?;
            }
            let at = ModuleSite {
                module,
                span: field_span(added),
            };
            self.builder_field(at, function, fields[added], second)?;
            let (whole, value) = (self.env.infer.fresh(), self.env.infer.fresh());
            let kept: Vec<Ty> = if added == 1 {
                Vec::new()
            } else {
                (0..added).map(|_| self.env.infer.fresh()).collect()
            };
            let built = if added == 1 {
                Ty::record(vec![(fields[0].0, whole), (fields[1].0, value)], None)
            } else {
                let earlier: Vec<_> = fields[..added]
                    .iter()
                    .zip(&kept)
                    .map(|((name, _), ty)| (*name, *ty))
                    .collect();
                let partial = Ty::record(earlier.clone(), None);
                self.unify_at(module, call.span, &whole, &partial)?;
                Ty::record(
                    earlier
                        .into_iter()
                        .chain([(fields[added].0, value)])
                        .collect(),
                    None,
                )
            };
            let lambda = Ty::function(vec![whole, value], Arrow::Pure, built);
            self.unify_at(module, call.span, &combine, &lambda)?;
            steps.push(BuildStep {
                function: instance,
                result,
                combine: lambda,
                so_far: whole,
                added: value,
                built,
                kept,
            });
            so_far = result;
        }
        self.work.builds.push((
            call.site,
            Build {
                fields,
                record,
                steps,
            },
        ));
        Ok(so_far)
    }

    /// A fresh instance of `function`'s type, with its bounds in scope.
    fn instance(
        &mut self,
        module: ModuleId,
        span: Span,
        function: Symbol,
    ) -> Result<Ty, PassError> {
        let scheme = self.env.values[&function].clone();
        let super::unify::Instantiation { ty, replacements } = self.env.infer.instantiated(&scheme);
        self.oblige(module, span, function, &replacements)?;
        Ok(ty)
    }

    /// Fit a field to the parameter that pairs it, or say which field has
    /// another shape.
    fn builder_field(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        function: Symbol,
        (field, ty): (Symbol, Ty),
        parameter: Ty,
    ) -> Result<(), PassError> {
        if self.env.infer.unify(ty, parameter).is_ok() {
            return Ok(());
        }
        let found = show(self.env.infer.resolve(ty), &self.names);
        let expected = self.paired_shape(function, parameter);
        let field = self.symbols.text(field);
        let name = self.symbols.spelling(function);
        let message = format!("field `{field}` is a `{found}`, not a `{expected}`");
        Err(PassError::at(module, span, message)
            .label(format!("expected `{expected}`"))
            .note(format!(
                "`{name}` pairs values of the shape `{expected}`, so each field must be one"
            )))
    }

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
        let message = format!("field `{field}` is a `{found}`, not a `{expected}`");
        PassError::at(module, argument.span, message)
            .label(format!("expected `{expected}`"))
            .note(format!(
                "`{called}` is passed each field, so each must be a `{expected}`"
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
            .help("name a function of three parameters before `<-`, such as `Result.map2`")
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

const BUILDER_NOTE: &str = "a function whose signature pairs two values of one shape, as `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)` does, builds a record when called with one: each field is one value of that shape";
