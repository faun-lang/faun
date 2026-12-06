use super::{
    Advised, CONCRETE, CallSite, Context, Definition, Function, FunctionKey, HashMap, Instance,
    ModuleSite, Narrowings, Origin, PassError, Program, Rc, Specializer, Symbol, TypeKind,
    VecDeque, concrete_scheme, embeds_signature, error, located, match_parameters, t,
};

impl<'a> Specializer<'a> {
    pub(super) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        // A concrete row's tags are in the order of their names, which are
        // this compilation's: what an earlier one worked out is not.
        CONCRETE.with(|cache| cache.borrow_mut().clear());
        Self::within(program, cx, Rc::new(Narrowings::new(program, cx)))
    }

    /// A specializer within the compilation `narrowings` belongs to.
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

    /// The key `entry` is specialized at, checking it takes what an entry
    /// may: nothing, or for an application exactly one `Host`.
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

    /// Specialize everything `entry` reaches, then everything each root
    /// reaches that it did not, so what the entry reaches keeps its order.
    pub(super) fn run(
        mut self,
        entry: Option<FunctionKey>,
        roots: Vec<FunctionKey>,
    ) -> Result<Program, PassError> {
        for key in entry.iter().cloned().chain(roots) {
            // A root is asked for by nothing the last root reached.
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

    /// Ask for `key`, answering where it is held among those asked for.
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

    /// Ask for `key`, which the expression at `at` calls.
    pub(super) fn request_at(&mut self, key: FunctionKey, at: ModuleSite) -> Result<(), PassError> {
        if self.is_structural(key.name, &key.signature.parameters) {
            self.structural.entry(key.clone()).or_insert(at);
        }
        self.request_from(key, at)
    }

    /// Ask for `key`, named at `at`, refusing a call that asks for the
    /// definition it is reached through again at a larger type. Nothing
    /// in a body depends on a type but its bounds, so a call that grew
    /// the types once grows them again from the larger ones, and each
    /// round would ask for another definition.
    pub(super) fn request_from(
        &mut self,
        key: FunctionKey,
        at: ModuleSite,
    ) -> Result<(), PassError> {
        if self.requested.contains_key(&key) {
            return Ok(());
        }
        // Only a definition this call made first can be one it makes again
        // larger, and only where this one is reached through it.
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

    /// Whether the definition being specialized is `earlier`, or was asked
    /// for through it.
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
                .map_err(|message| located(module, clause.span, &message))?;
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
}
