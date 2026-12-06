use super::members::Undischarged;
use super::{
    Advised, CONCRETE, CallSite, Context, Definition, Function, FunctionKey, HashMap,
    InferredBound, Instance, ModuleSite, Narrowings, Origin, PassError, Program, Rc, Specializer,
    Symbol, Ty, TypeKind, VecDeque, concrete_scheme, embeds_signature, error, located,
    match_parameters, t,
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
        entry: Symbol,
        application_host: Option<Symbol>,
    ) -> Result<FunctionKey, PassError> {
        let scheme = self
            .definitions
            .get(&entry)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("entry has no inferred type"))?;
        let signature = concrete_scheme(scheme, self.symbols)?.into_signature()?;
        let valid_parameters = match (application_host, signature.parameters.as_slice()) {
            (None, []) => true,
            (Some(host), [parameter]) => {
                matches!(parameter.kind(), TypeKind::Named(found, arguments) if *found == host && arguments.is_empty())
            }
            _ => false,
        };
        if !valid_parameters {
            return Err(error(match application_host {
                Some(_) => "application entry must take exactly one Host",
                None => "Barb entry functions cannot take parameters",
            }));
        }
        Ok(FunctionKey {
            name: entry,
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
                let function = self.specialize_function(&key)?;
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
                .note("each recursive call would require another definition")
                .help("recurse at the types the definition was given"));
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

    pub(super) fn specialize_function(&mut self, key: &FunctionKey) -> Result<Function, PassError> {
        if let Some(&at) = self.structural.get(key) {
            return self.structural_function(key, at);
        }
        let function = *self
            .definitions
            .get(&key.name)
            .ok_or_else(|| error("a called definition is missing"))?;
        let clauses = match &function.definition {
            t::Definition::External(provider) => {
                return Ok(Function {
                    key: key.clone(),
                    definition: Definition::External(*provider),
                });
            }
            t::Definition::Body(clauses) => clauses,
        };
        let module = function.module;
        let mut specialized = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let mut substitution = HashMap::default();
            match_parameters(
                &clause.signature.parameters,
                &clause.signature.result,
                &key.signature,
                &mut substitution,
            )?;
            self.discharge(&clause.bounds, &mut substitution)
                .map_err(|failure| match failure {
                    Undischarged::Undetermined(bound) => self.undetermined(function, clause, bound),
                    Undischarged::Broken(message) => located(module, clause.span, &message),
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
            let message = format!("the `{member}` bound of `{name}` has a type nothing determines");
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
