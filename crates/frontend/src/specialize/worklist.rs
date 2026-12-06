use super::members::Undischarged;
use super::{
    Advised, CONCRETE, CallSite, Context, Definition, Function, FunctionKey, HashMap,
    InferredBound, Instance, LocateDefect, ModuleSite, Narrowings, Origin, PassError, Program, Rc,
    Specializer, StepError, Symbol, Ty, Type, TypeKind, VecDeque, concrete_scheme, defect,
    embeds_signature, located, match_parameters, t,
};
use crate::ast::Span;

impl<'a> Specializer<'a> {
    pub(super) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        // The canonical tag order depends on this compilation's symbols.
        CONCRETE.with(|cache| cache.borrow_mut().clear());
        Self::within(program, cx, Rc::new(Narrowings::new(program, cx)))
    }

    pub(super) fn within(
        program: &'a t::Program,
        cx: &'a Context,
        narrowings: Rc<Narrowings<'a>>,
    ) -> Self {
        let constructors = program
            .data
            .values()
            .flat_map(|data| {
                data.constructors
                    .iter()
                    .map(|constructor| {
                        (constructor.name, (data.name, constructor.fields.as_slice()))
                    })
                    .chain(data.wrapper.iter().map(|wrapper| {
                        (
                            wrapper.constructor,
                            (data.name, std::slice::from_ref(&wrapper.field)),
                        )
                    }))
            })
            .collect();
        Self {
            symbols: &cx.symbols,
            package: &cx.package,
            prelude: &cx.prelude,
            members: &program.members,
            definitions: program
                .functions
                .iter()
                .map(|function| (function.name, function))
                .collect(),
            data: program.data.clone(),
            constructors,
            requested: HashMap::default(),
            structural: HashMap::default(),
            queue: VecDeque::new(),
            functions: Vec::new(),
            origins: Vec::new(),
            instances_by_call_site: HashMap::default(),
            current: None,
            test_locals: 1 << 30,
            narrowings,
        }
    }

    /// An entry takes no arguments, or exactly one `Host` for an application.
    pub(super) fn entry_key(
        &self,
        entry: &t::Function,
        application_host: Option<Symbol>,
    ) -> Result<FunctionKey, PassError> {
        let signature = concrete_scheme(&entry.scheme, self.symbols)
            .and_then(Type::into_signature)
            .or_defect_at(entry.site())?;
        let valid_parameters = match (application_host, signature.parameters.as_slice()) {
            (None, []) => true,
            (Some(host), [parameter]) => {
                matches!(parameter.kind(), TypeKind::Named(found, arguments) if *found == host && arguments.is_empty())
            }
            _ => false,
        };
        if !valid_parameters {
            let rule = match application_host {
                Some(_) => "an application entry takes exactly one `Host`",
                None => "a Barb entry takes no parameters",
            };
            return Err(defect(rule).at(entry.site()));
        }
        Ok(FunctionKey {
            name: entry.name,
            signature,
            instance: Instance::Written,
        })
    }

    /// Specialize the entry's reachable definitions first to preserve their
    /// order.
    pub(super) fn run(
        mut self,
        entry: Option<FunctionKey>,
        roots: Vec<FunctionKey>,
    ) -> Result<Program, PassError> {
        for key in entry.iter().cloned().chain(roots) {
            // A root has no parent request.
            self.current = None;
            self.request(key);
            while let Some(key) = self.queue.pop_front() {
                let index = self.requested[&key];
                self.current = Some(index);
                let function = self
                    .specialize_function(&key)
                    .or_defect_at(
                        self.nearest_site(index, |_| true)
                            .expect("a root is defined"),
                    )
                    .map_err(|error| self.traced_to_package(error, index))?;
                self.functions[index] = Some(function);
            }
        }
        let program = Program {
            entry,
            functions: self
                .functions
                .into_iter()
                .map(|function| function.expect("every requested function was specialized"))
                .collect(),
            data: self.data,
        };
        Ok(program)
    }

    /// The site of the nearest request that `accept` takes, from `index` up
    /// through its callers.
    fn nearest_site(
        &self,
        index: usize,
        accept: impl Fn(ModuleSite) -> bool,
    ) -> Option<ModuleSite> {
        let mut at = Some(index);
        while let Some(index) = at {
            let Origin { key, caller, .. } = &self.origins[index];
            let written = self.definitions.get(&key.name).map(|found| found.site());
            let site = self.structural.get(key).copied().or(written);
            if let Some(site) = site.filter(|site| accept(*site)) {
                return Some(site);
            }
            at = *caller;
        }
        None
    }

    /// Names the package's own definition where an error is in a dependency.
    fn traced_to_package(&self, error: PassError, index: usize) -> PassError {
        if self.package.contains(&error.at.module) {
            return error;
        }
        match self.nearest_site(index, |site| self.package.contains(&site.module)) {
            Some(ModuleSite { module, span }) => {
                error.also(module, span, "needed by this definition")
            }
            None => error,
        }
    }

    pub(super) fn request(&mut self, key: FunctionKey) {
        self.enqueue(key);
    }

    pub(super) fn enqueue(&mut self, key: FunctionKey) -> usize {
        if let Some(&index) = self.requested.get(&key) {
            return index;
        }
        let index = self.functions.len();
        self.requested.insert(key.clone(), index);
        self.functions.push(None);
        let depth = self
            .current
            .map_or(0, |caller| self.origins[caller].depth + 1);
        self.origins.push(Origin {
            key: key.clone(),
            caller: self.current,
            depth,
        });
        self.queue.push_back(key);
        index
    }

    pub(super) fn request_at(&mut self, key: FunctionKey, at: ModuleSite) -> Result<(), PassError> {
        if self.is_structural(key.name, &key.signature.parameters) {
            self.structural.entry(key.clone()).or_insert(at);
        }
        self.request_from(key, at)
    }

    /// Reject a recursive request at a larger type. Repeating a call that grows
    /// its types would produce infinitely many definitions.
    pub(super) fn request_from(
        &mut self,
        key: FunctionKey,
        at: ModuleSite,
    ) -> Result<(), PassError> {
        if self.requested.contains_key(&key) {
            return Ok(());
        }
        // Compare only requests first made at this call site that are ancestors
        // of the current request.
        let site = CallSite {
            name: key.name,
            location: at,
        };
        let grows = self
            .instances_by_call_site
            .get(&site)
            .into_iter()
            .flatten()
            .any(|&earlier| {
                embeds_signature(&self.origins[earlier].key.signature, &key.signature)
                    && self.reached_through(earlier)
            });
        if grows {
            let name = self.symbols.spelling(key.name);
            let message = format!("this recursive call uses `{name}` at a larger type");
            return Err(located(at.module, at.span, &message)
                .note("the compiler builds a definition for each type, without end")
                .help(format!("pass `{name}` arguments of the same types")));
        }
        let index = self.enqueue(key);
        self.instances_by_call_site
            .entry(site)
            .or_default()
            .push(index);
        Ok(())
    }

    pub(super) fn reached_through(&self, earlier: usize) -> bool {
        let depth = self.origins[earlier].depth;
        let mut at = self.current;
        while let Some(index) = at {
            let origin = &self.origins[index];
            if index == earlier || origin.depth <= depth {
                return index == earlier;
            }
            at = origin.caller;
        }
        false
    }

    pub(super) fn specialize_function(&mut self, key: &FunctionKey) -> Result<Function, StepError> {
        if let Some(&at) = self.structural.get(key) {
            return Ok(self.structural_function(key, at)?);
        }
        let function = *self
            .definitions
            .get(&key.name)
            .ok_or_else(|| defect("a called definition is missing"))?;
        let clauses = match &function.definition {
            t::Definition::External(provider) => {
                return Ok(Function {
                    key: key.clone(),
                    site: function.site(),
                    definition: Definition::External(*provider),
                });
            }
            t::Definition::Body(clauses) => clauses,
        };
        let module = function.module;
        let mut specialized = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let site = ModuleSite {
                module,
                span: clause.span,
            };
            let mut substitution = HashMap::default();
            match_parameters(
                &clause.signature.parameters,
                &clause.signature.result,
                &key.signature,
                &mut substitution,
            )
            .or_defect_at(site)?;
            self.discharge(&clause.bounds, &mut substitution)
                .map_err(|failure| match failure {
                    Undischarged::Undetermined(bound) => self.undetermined(function, clause, bound),
                    Undischarged::Defect(defect) => defect.at(site),
                })?;
            specialized.extend(self.clause(
                module,
                clause,
                &substitution,
                &key.signature.parameters,
            )?);
        }
        Ok(Function {
            key: key.clone(),
            site: function.site(),
            definition: Definition::Body(specialized),
        })
    }

    fn undetermined(
        &self,
        function: &t::Function,
        clause: &t::Clause,
        bound: &InferredBound,
    ) -> PassError {
        let name = self.symbols.spelling(function.name);
        if is_signed(bound.ty) {
            let member = self.symbols.text(bound.member);
            let message = format!("`{name}` bounds `{member}` with a type that no call determines");
            return located(function.module, clause.span, &message)
                .help("name each of the bound's types in a parameter or the result");
        }
        let span = self.use_of(clause, bound).unwrap_or(clause.span);
        located(
            function.module,
            span,
            &format!("`{name}` needs a signature"),
        )
        .label("the compiler cannot infer a type here")
        .help(format!("write one above the definition: `{name} : … -> …`"))
    }

    fn use_of(&self, clause: &t::Clause, bound: &InferredBound) -> Option<Span> {
        let mut direct = None;
        let mut inherited = None;
        let inherits = |name: &Symbol| {
            self.definitions.get(name).is_some_and(|function| {
                let mut bounds = function.scheme.bounds.iter();
                bounds.any(|callee| callee.member == bound.member)
            })
        };
        for expression in clause.exprs() {
            expression.for_each_within(&mut |inner| match &inner.kind {
                t::ExprKind::Method(target, _)
                | t::ExprKind::Connective(target, ..)
                | t::ExprKind::Spliced(target, _) => match target {
                    t::Target::Bound { owner, member, .. }
                        if *owner == bound.owner && *member == bound.member =>
                    {
                        direct.get_or_insert(inner.span);
                    }
                    t::Target::Direct(name) if inherits(name) => {
                        inherited.get_or_insert(inner.span);
                    }
                    _ => {}
                },
                t::ExprKind::Numeral(_) if bound.associated && inner.ty == bound.owner => {
                    direct.get_or_insert(inner.span);
                }
                t::ExprKind::Function(name) if inherits(name) => {
                    inherited.get_or_insert(inner.span);
                }
                _ => {}
            });
        }
        direct.or(inherited)
    }
}

/// Only a written type has rigid variables.
fn is_signed(ty: Ty) -> bool {
    ty.as_variable().is_some_and(|variable| variable.rigid) || ty.parts().into_iter().any(is_signed)
}

#[cfg(test)]
mod tests {
    use super::super::monomorphize_from_entry;
    use std::path::Path;

    /// The error for a definition of `utilities.fn` once one it reaches is
    /// lost.
    fn error_without(lost: &str, entry: &str) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let checked = crate::checked_for_test(&root.join("examples/utilities.fn"));
        let crate::Checked {
            mut program,
            mut cx,
        } = checked;
        let functions = &mut program.functions;
        functions.retain(|function| cx.symbols.spelling(function.name) != lost);
        let mut functions = program.functions.iter();
        let entry = functions.rfind(|function| cx.symbols.spelling(function.name) == entry);
        let entry = entry.unwrap();
        cx.package = vec![entry.module];
        let error = monomorphize_from_entry(&program, &cx, entry).unwrap_err();
        cx.to_diagnostic(error).relative_to(root).to_string()
    }

    #[test]
    fn locates_defect_at_nearest_definition() {
        assert_eq!(
            error_without("increment", "mapped"),
            "error: this code triggers a compiler bug
 --> examples/utilities.fn:5:1
  |
5 | mapped = [1, 2, 3].map(|n| increment(n))
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  |
  = note: a called definition is missing
  = help: report the bug with the program that triggers it"
        );
    }

    #[test]
    fn traces_dependency_defect_to_package() {
        let shown = error_without("Nat.add", "signed_sum");
        assert!(shown.contains("needed by this definition"), "{shown}");
    }
}
