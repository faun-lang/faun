//! Type a record builder: a call of a pairing function with one record.
//!
//! `Result.map2(r)`, where `Result.map2` pairs two `Result`s and `r` is a
//! record of `Result`s, is typed as the calls it stands for. The first pairs
//! the first two fields with a lambda building a record of their values, and
//! each later call pairs the record so far with the next field. Fields are
//! taken in name order, as the record's type keeps them, so a record held by
//! a name builds what the same record written in place does.

use super::{Advised, Checker, ModuleId, PassError, Symbol, Ty, View, WrittenCall, h, show};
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

    /// The shape a pairing function pairs, as `Result(_, e)`: what it is
    /// paired over is left out, and what it keeps fixed is shown as now
    /// known, or by its name in the signature.
    fn paired_shape(&self, function: Symbol, parameter: Ty) -> String {
        let View::Named(shape, [_, kept @ ..]) = self.env.infer.resolve(parameter).view() else {
            return show(self.env.infer.resolve(parameter), &self.names);
        };
        let written = self.written_kept(function);
        let mut arguments = vec!["_".to_owned()];
        for (at, ty) in kept.iter().enumerate() {
            let ty = self.env.infer.resolve(*ty);
            let named = matches!(ty.view(), View::Var(_))
                .then(|| written.get(at).cloned().flatten())
                .flatten();
            arguments.push(named.unwrap_or_else(|| show(ty, &self.names)));
        }
        format!("{}({})", self.symbols.spelling(shape), arguments.join(", "))
    }

    /// The names the signature gives what its shape keeps fixed, such as
    /// `e` in `Result(a, e)`.
    fn written_kept(&self, function: Symbol) -> Vec<Option<String>> {
        let Some(scheme) = self.env.values.get(&function) else {
            return Vec::new();
        };
        let View::Function(&[first, ..], _) = scheme.ty.view() else {
            return Vec::new();
        };
        let View::Named(_, [_, kept @ ..]) = first.view() else {
            return Vec::new();
        };
        let names = self.env.variable_names.get(&function);
        kept.iter()
            .map(|ty| {
                let View::Var(variable) = ty.view() else {
                    return None;
                };
                names?
                    .iter()
                    .find(|(_, index)| **index == variable)
                    .map(|(name, _)| self.symbols.text(*name).to_owned())
            })
            .collect()
    }
}

const BUILDER_NOTE: &str = "a function whose signature pairs two values of one shape, as `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)` does, builds a record when called with one: each field is one value of that shape";
