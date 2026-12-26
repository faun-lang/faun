use super::members::Undischarged;
use super::{
    CONCRETE, Context, Definition, Function, FunctionKey, HashMap, InferredBound, Instance,
    LocateDefect, ModuleSite, Narrowings, PassError, Program, Rc, Specializer, StepError, Symbol,
    Ty, Type, concrete_scheme, defect, embeds_signature, match_parameters, t,
};
use crate::ast::Span;
use crate::check::Reach;
use faun_diagnostics::definitions::{
    growing_recursion, needed_by, needs_signature, undetermined_bound,
};
use rustc_hash::FxHashSet as HashSet;

struct Origin {
    key: FunctionKey,
    caller: Option<usize>,
    /// Where the caller first calls it.
    called_at: Option<ModuleSite>,
    depth: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CallSite {
    name: Symbol,
    location: ModuleSite,
}

/// The requests, in the order they are discovered. The order never changes,
/// because the index of a request also identifies it as a caller when an error
/// in a dependency is reported.
#[derive(Default)]
pub(super) struct Worklist {
    requested: HashSet<FunctionKey>,
    origins: Vec<Origin>,
    instances_by_call_site: HashMap<CallSite, Vec<usize>>,
    current: Option<usize>,
}

impl Worklist {
    fn start_root(&mut self, key: FunctionKey) {
        self.current = None;
        self.add(key);
    }

    pub(super) fn add(&mut self, key: FunctionKey) {
        if self.requested.insert(key.clone()) {
            let depth = self
                .current
                .map_or(0, |caller| self.origins[caller].depth + 1);
            self.origins.push(Origin {
                key,
                caller: self.current,
                called_at: None,
                depth,
            });
        }
    }

    fn next(&mut self, index: usize) -> Option<FunctionKey> {
        let origin = self.origins.get(index)?;
        self.current = Some(index);
        Some(origin.key.clone())
    }

    /// Rejects a recursive call whose types keep growing, which would need
    /// infinitely many copies.
    fn add_call(
        &mut self,
        key: FunctionKey,
        at: ModuleSite,
        symbols: &crate::Symbols,
    ) -> Result<(), PassError> {
        if self.requested.contains(&key) {
            return Ok(());
        }
        // Compare only with requests that were first made at this call site and
        // that led to the current request.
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
            let name = symbols.spelling(key.name);
            return Err(growing_recursion(name).at(at.module, at.span));
        }
        let index = self.origins.len();
        self.add(key);
        self.origins[index].called_at = Some(at);
        self.instances_by_call_site
            .entry(site)
            .or_default()
            .push(index);
        Ok(())
    }

    /// The definition being specialized, and where it is first called.
    pub(super) fn current_call(&self) -> Option<(Symbol, ModuleSite)> {
        let origin = &self.origins[self.current?];
        Some((origin.key.name, origin.called_at?))
    }

    fn reached_through(&self, earlier: usize) -> bool {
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
}

impl<'a> Specializer<'a> {
    pub(super) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        // The cache may have types from another compilation. Their tags are in
        // an order that depends on that compilation's symbols.
        CONCRETE.with(|cache| cache.borrow_mut().clear());
        Self::within(program, cx, Rc::new(Narrowings::new(program, cx)))
    }

    pub(super) fn within(
        program: &'a t::Program,
        cx: &'a Context,
        narrowings: Rc<Narrowings<'a>>,
    ) -> Self {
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
            work: Worklist::default(),
            structural: HashMap::default(),
            arithmetic: &program.arithmetic,
            deciding_uses: &program.deciding_uses,
            plain_values: &program.plain_values,
            exact: HashMap::default(),
            test_locals: 1 << 30,
            narrowings,
            answer: None,
        }
    }

    pub(super) fn entry_key(&self, entry: &t::Function) -> Result<FunctionKey, PassError> {
        let signature = concrete_scheme(&entry.scheme, self.symbols)
            .and_then(Type::into_signature)
            .or_defect_at(entry.site())?;
        if !signature.parameters.is_empty() {
            return Err(defect("an entry takes no parameters").at(entry.site()));
        }
        Ok(FunctionKey {
            name: entry.name,
            signature,
            instance: Instance::Written,
        })
    }

    /// Starts with the entry, so that the definitions it reaches come first and
    /// keep their order.
    pub(super) fn specialize(
        mut self,
        entry: Option<FunctionKey>,
        roots: Vec<FunctionKey>,
    ) -> Result<Program, PassError> {
        let mut functions = Vec::new();
        for root in entry.iter().cloned().chain(roots) {
            self.work.start_root(root);
            // Each body can request more definitions. They are processed in
            // order, so the next request to process is at the index
            // `functions.len()`.
            while let Some(key) = self.work.next(functions.len()) {
                let function = self.specialize_instance(&key, functions.len())?;
                functions.push(function);
            }
        }
        Ok(Program {
            entry,
            functions,
            data: self.data,
        })
    }

    fn specialize_instance(
        &mut self,
        key: &FunctionKey,
        index: usize,
    ) -> Result<Function, PassError> {
        self.specialize_function(key)
            .or_defect_at(
                self.nearest_site(index, |_| true)
                    .expect("a root is defined"),
            )
            .map_err(|error| self.traced_to_package(error, index))
    }

    /// Returns the first site that `accept` takes, starting at the request
    /// `index` and continuing through its callers.
    fn nearest_site(
        &self,
        index: usize,
        accept: impl Fn(ModuleSite) -> bool,
    ) -> Option<ModuleSite> {
        let mut at = Some(index);
        while let Some(index) = at {
            let Origin { key, caller, .. } = &self.work.origins[index];
            let written = self.definitions.get(&key.name).map(|found| found.site());
            let site = self.structural.get(key).copied().or(written);
            if let Some(site) = site.filter(|site| accept(*site)) {
                return Some(site);
            }
            at = *caller;
        }
        None
    }

    /// If the error is in a dependency, adds the definition in the package that
    /// needs that code.
    fn traced_to_package(&self, error: PassError, index: usize) -> PassError {
        if self.package.contains(&error.at.module) {
            return error;
        }
        match self.nearest_site(index, |site| self.package.contains(&site.module)) {
            Some(definition) => needed_by(definition, error),
            None => error,
        }
    }

    pub(super) fn request_at(&mut self, key: FunctionKey, at: ModuleSite) -> Result<(), PassError> {
        if self.is_structural(key.name, &key.signature.parameters) {
            self.structural.entry(key.clone()).or_insert(at);
        }
        self.request_from(key, at)
    }

    pub(super) fn request_from(
        &mut self,
        key: FunctionKey,
        at: ModuleSite,
    ) -> Result<(), PassError> {
        self.work.add_call(key, at, self.symbols)
    }

    fn specialize_function(&mut self, key: &FunctionKey) -> Result<Function, StepError> {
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
                    captured: 0,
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
            let site = ModuleSite::new(module, clause.span);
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
            let outer = self.answer.replace(key.signature.result);
            let clause = self.clause(module, clause, &substitution, &key.signature.parameters);
            self.answer = outer;
            specialized.extend(clause?);
        }
        Ok(Function {
            captured: 0,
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
            return undetermined_bound(name, member).at(function.module, clause.span);
        }
        let span = self.use_of(clause, bound).unwrap_or(clause.span);
        needs_signature(name).at(function.module, span)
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
                | t::ExprKind::Interpolated { target, .. } => match target {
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
                t::ExprKind::Numeral(_)
                    if bound.reach == Reach::Type && inner.ty == bound.owner =>
                {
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

/// Returns whether a signature wrote part of `ty`. Only written types have
/// rigid variables.
fn is_signed(ty: Ty) -> bool {
    ty.has_variables()
        && (ty.as_variable().is_some_and(|variable| variable.rigid) || ty.any_part(is_signed))
}

#[cfg(test)]
mod tests {
    use super::super::{Signature, Type, embeds_signature, monomorphize_from_entry};
    use std::path::Path;

    #[test]
    fn signature_growth_compares_corresponding_parts_of_shared_types() {
        let leaf = Type::empty();
        let mut nested = leaf;
        for _ in 0..26 {
            nested = Type::tuple(vec![nested, nested]);
        }
        let signature = |input, result| Signature {
            parameters: vec![input],
            result,
        };
        let small = signature(leaf, nested);
        let large = signature(nested, nested);
        assert!(embeds_signature(&small, &large));
        assert!(!embeds_signature(&large, &small));
        assert!(!embeds_signature(&small, &signature(nested, leaf)));
    }

    /// Returns the error for the definition `entry` of `utilities.fn` when the
    /// definition `lost`, which it uses, is removed.
    fn error_without(lost: &str, entry: &str) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()
            .unwrap();
        let checked =
            crate::checked_for_test(&root.join("src/frontend/tests/programs/utilities.fn"));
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
        cx.report(monomorphize_from_entry(&program, &cx, entry))
            .unwrap_err()
            .relative_to(&root)
            .to_string()
    }

    #[test]
    fn locates_defect_at_nearest_definition() {
        assert_eq!(
            error_without("increment", "mapped"),
            "error: this code triggers a compiler bug
 --> src/frontend/tests/programs/utilities.fn:5:1
  |
5 | mapped = [1, 2, 3].map(increment)
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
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
