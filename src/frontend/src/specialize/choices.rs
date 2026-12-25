//! Specializes patterns that have alternatives, or that name one constructor of
//! several.
//!
//! A clause or an arm gets a row for each choice of its alternatives. A lambda
//! is a function with one clause. A binding with such a pattern becomes an `is`
//! with one arm, and the coverage check has shown that the arm matches every
//! value.

use super::{
    Arm, Binding, Body, Defect, Expr, ExprKind, GuardedPattern, HashMap, LocateDefect, ModuleId,
    ModuleSite, ParameterRow, PassError, Pattern, PatternTests, Specializer, Type, TypeKind,
    TypeVariable, convert_pattern, defect, h, t,
};

impl Specializer<'_> {
    /// Returns a row for each choice of the alternatives in `patterns`. The
    /// tests of a row's literals run before `guard`.
    pub(super) fn rows(
        &mut self,
        site: ModuleSite,
        patterns: &[t::Pattern],
        types: &[Type],
        guard: Option<&Expr>,
    ) -> Result<Vec<ParameterRow>, PassError> {
        let mut next = self.test_locals;
        let mut rows = Vec::new();
        for row in t::Pattern::rows(patterns) {
            let mut tests = Vec::new();
            let patterns = row
                .iter()
                .zip(types)
                .map(|(pattern, ty)| {
                    let tested = PatternTests {
                        next: &mut next,
                        tests: &mut tests,
                    };
                    self.tested(site, pattern, *ty, tested)
                })
                .collect::<Result<_, _>>()?;
            rows.push(ParameterRow {
                patterns,
                guard: self.joined(site.module, site.span, tests, guard.cloned()),
            });
        }
        self.test_locals = next;
        Ok(rows)
    }

    /// Returns the rows of an `is` or of an arm, which has one pattern.
    pub(super) fn guarded_rows(
        &mut self,
        site: ModuleSite,
        pattern: &t::Pattern,
        ty: Type,
        guard: Option<&Expr>,
    ) -> Result<Vec<GuardedPattern>, PassError> {
        let rows = self.rows(site, std::slice::from_ref(pattern), &[ty], guard)?;
        let only = |ParameterRow { patterns, guard }| {
            let pattern = patterns.into_iter().next();
            GuardedPattern {
                pattern: pattern.expect("a row has a pattern for each it was given"),
                guard,
            }
        };
        Ok(rows.into_iter().map(only).collect())
    }

    /// Specializes the lines of a body. If `target` is given, the value is
    /// built at that type.
    ///
    /// If the pattern of a line `P = value` tells constructors apart, the lines
    /// after it become the arm of `value is (P then …)`.
    pub(super) fn lines(
        &mut self,
        module: ModuleId,
        written: &[t::Binding],
        result: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
        target: Option<Type>,
    ) -> Result<Body, PassError> {
        let mut bindings = Vec::with_capacity(written.len());
        for (at, t::Binding { pattern, value, .. }) in written.iter().enumerate() {
            let site = ModuleSite {
                module,
                span: value.span,
            };
            let value = self.expr(module, value, substitution)?;
            if !self.tells_apart(pattern, value.ty).or_defect_at(site)? {
                bindings.push(Binding {
                    pattern: convert_pattern(pattern),
                    value,
                });
                continue;
            }
            // The value may contain a `?` or a `return` that leaves the body.
            // That works in a binding but not in the subject of a match, so
            // bind the value first.
            let whole = h::LocalId(self.test_locals);
            self.test_locals += 1;
            let subject = Expr {
                module,
                span: value.span,
                ty: value.ty,
                kind: ExprKind::Local(whole),
            };
            let rows = self.guarded_rows(site, pattern, value.ty, None)?;
            bindings.push(Binding {
                pattern: Pattern::Bind(whole),
                value,
            });
            let rest = self.lines(module, &written[at + 1..], result, substitution, target)?;
            let (span, ty) = (rest.result.span, rest.result.ty);
            let expr = |kind| Expr {
                module,
                span,
                ty,
                kind,
            };
            let body = expr(ExprKind::Block(Box::new(rest)));
            return Ok(Body {
                bindings,
                result: expr(ExprKind::Match(Box::new(subject), vec![Arm { rows, body }])),
            });
        }
        let result = match target {
            Some(target) => {
                let site = ModuleSite {
                    module,
                    span: result.span,
                };
                self.widened(module, result, substitution, target)
                    .or_defect_at(site)?
            }
            None => self.expr(module, result, substitution)?,
        };
        Ok(Body { bindings, result })
    }

    /// Returns whether `pattern` has alternatives, or names one constructor of
    /// a type that has several.
    ///
    /// The coverage check accepts a binding that names one of several only if
    /// the others have no values, such as the `Error` of `Result(a, [])`.
    fn tells_apart(&self, pattern: &t::Pattern, ty: Type) -> Result<bool, Defect> {
        let parts: Vec<(&t::Pattern, Type)> = match (pattern, ty.kind()) {
            (t::Pattern::Or(_), _) => return Ok(true),
            (t::Pattern::Constructor(name, patterns) | t::Pattern::Tag(name, patterns), _) => {
                if ty.constructors(&self.data, self.symbols)?.len() > 1 {
                    return Ok(true);
                }
                let fields = self.constructor_fields(*name, ty)?;
                patterns.iter().zip(fields).collect()
            }
            (t::Pattern::Tuple(members), TypeKind::Tuple(types)) => {
                members.iter().zip(types.iter().copied()).collect()
            }
            (t::Pattern::Record(named, _), TypeKind::Record(fields)) => named
                .iter()
                .map(|(name, pattern)| {
                    let (_, ty) = fields
                        .iter()
                        .find(|(field, _)| field == name)
                        .ok_or_else(|| defect("a record pattern names a field its type lacks"))?;
                    Ok((pattern, *ty))
                })
                .collect::<Result<_, Defect>>()?,
            _ => Vec::new(),
        };
        for (part, ty) in parts {
            if self.tells_apart(part, ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
