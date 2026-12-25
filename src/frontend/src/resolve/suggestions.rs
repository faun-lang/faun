//! Suggests what a name that isn't in scope was probably meant to be.

use super::{
    ClauseResolver, HashMap, MemberKind, MemberUse, ModuleId, NameError, NameKind, PassError,
    Scope, Symbol, Symbols, TypeBinding, capitalised, error, s, similar,
};
use crate::diagnostic::Message;
use crate::diagnostic::Rewrite;
use crate::modules::{LoadedModule, is_module_of};
use crate::spelling::{self, Purpose};
use crate::unimported::{SealedType, sealed_type};
use faun_diagnostics::constructors::{self, Sealed};
use faun_diagnostics::names::{
    Foreign, conversion_method, host_effect, method_call, written_otherwise,
};

/// A function called by name, with its first argument.
#[derive(Clone, Copy)]
pub(super) struct NamedCall {
    pub(super) name: s::Span,
    pub(super) whole: s::Span,
    pub(super) first: s::ExprId,
    pub(super) count: usize,
}

impl NamedCall {
    pub(super) fn of(
        tree: &s::Tree,
        call: &s::Expr,
        name: s::Span,
        arguments: s::Run<s::ExprId>,
    ) -> Option<Self> {
        Some(Self {
            name,
            whole: call.span,
            first: *tree[arguments].first()?,
            count: arguments.len(),
        })
    }

    fn only_argument(self) -> Option<s::ExprId> {
        (self.count == 1).then_some(self.first)
    }
}

/// A type that a module could import, which an undeclared name could mean.
pub(super) struct ImportableType {
    path: String,
    chance: Chance,
}

/// How likely a name is to mean the type.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Chance {
    Likely,
    /// The program could just as well be missing a type of its own.
    Even,
}

/// Returns the types that `module` could import.
///
/// The host's types without effects have everyday names, such as `Entry` and
/// `Line`. They are included only if the module already imports a type from the
/// host.
pub(super) fn importable_types(
    module: &LoadedModule,
    modules: &[LoadedModule],
    symbols: &Symbols,
) -> HashMap<Symbol, ImportableType> {
    let mut importable = HashMap::default();
    for source in &module.import_sources {
        let types = &source.interface(modules).types;
        let is_host = source.path == "faun.host";
        let is_imported_from = types.values().any(|exported| {
            let mut own = module.scope.types.values();
            own.any(|own| own.canonical == exported.canonical)
        });
        for (&name, binding) in types {
            let chance = if !is_host || has_effect(binding, symbols) {
                Chance::Likely
            } else if is_imported_from {
                Chance::Even
            } else {
                continue;
            };
            importable.entry(name).or_insert_with(|| ImportableType {
                path: source.path.clone(),
                chance,
            });
        }
    }
    importable
}

fn has_effect(binding: &TypeBinding, symbols: &Symbols) -> bool {
    let mut methods = binding.methods.keys();
    methods.any(|&method| symbols.text(method).ends_with('!'))
}

/// Returns the error for the unknown type `name`, written with `arguments` type
/// arguments.
pub(super) fn unknown_type(
    module: ModuleId,
    name: s::Name,
    arguments: usize,
    source: &str,
    scope: &Scope,
    symbols: &Symbols,
) -> PassError {
    let written = name.text(source).to_owned();
    let import = symbols
        .find(&written)
        .and_then(|name| scope.importable_types.get(&name));
    let similar = || {
        familiar_type(&written, scope, symbols)
            .or_else(|| similar(&written, scope.names.types.keys(), symbols))
    };
    let problem = if let Some(ImportableType { path, chance }) = import {
        let import = format!("import {path} {{{written}}}");
        let name = written;
        match chance {
            Chance::Likely => NameError::UnimportedType { name, import },
            Chance::Even => NameError::UndeclaredOrUnimportedType { name, import },
        }
    } else if let Some(similar) = similar() {
        NameError::Unknown {
            kind: NameKind::Type,
            name: written,
            similar: Some(similar),
        }
    } else if written.starts_with('_') && written.len() > 1 && !capitalised(&written) {
        NameError::TypeWithUnderscore { name: written }
    } else {
        NameError::UndeclaredType {
            name: written,
            parameters: arguments,
        }
    };
    error(module, name.0, problem)
}

fn familiar_type(written: &str, scope: &Scope, symbols: &Symbols) -> Option<String> {
    let familiar = spelling::familiar_type(written)?;
    let is_visible = scope.names.types.contains_key(&symbols.find(familiar)?);
    is_visible.then(|| familiar.to_owned())
}

fn has_method(binding: &TypeBinding, method: &str, symbols: &Symbols) -> bool {
    let method = symbols.find(method);
    method.is_some_and(|method| binding.methods.contains_key(&method))
}

/// Returns `to_int` for `Int.from_u8`, if `U8` has that method.
fn converting_method(
    owner: &str,
    member: &str,
    scope: &Scope,
    symbols: &Symbols,
) -> Option<String> {
    let from = spelling::converted_type(member)?;
    let method = format!("to_{}", owner.to_lowercase());
    let mut types = scope.names.types.iter();
    let (_, source) = types.find(|(name, _)| symbols.text(**name).to_lowercase() == from)?;
    has_method(source, &method, symbols).then_some(method)
}

/// Returns the member of a type that `member` was probably meant to be. The
/// type has no `member`.
pub(super) fn similar_member(
    owner: &str,
    member: &str,
    binding: &TypeBinding,
    scope: &Scope,
    symbols: &Symbols,
) -> Option<String> {
    if let Some(from) = spelling::converted_type(member) {
        let conversion =
            spelling::conversions(from).find(|conversion| has_method(binding, conversion, symbols));
        if conversion.is_some() || converting_method(owner, member, scope, symbols).is_some() {
            return conversion;
        }
    }
    let methods = binding.methods.keys().map(|&method| symbols.text(method));
    match spelling::familiar(member, &methods) {
        // `Map.empty` is a value, so replacing only the name in `Map.new()`
        // would leave a call.
        Some("empty") => None,
        Some(familiar) => Some(familiar.to_owned()),
        None => similar(member, binding.methods.keys(), symbols),
    }
}

impl ClauseResolver<'_> {
    pub(super) fn unknown_name(&self, name: s::Name) -> PassError {
        let written = name.text(self.source);
        let error = |problem| error(self.module, name.0, problem);
        match written {
            "not" => return error(NameError::Not),
            "host" => return error(NameError::Host),
            _ => {}
        }
        if let Some(unmarked) = self.unmarked_effect(written) {
            return error(unmarked);
        }
        if let Some(import) = self.import_from_source(written) {
            return error(NameError::UnimportedName {
                name: written.to_owned(),
                import,
            });
        }
        let unknown = |similar| {
            error(NameError::Unknown {
                kind: NameKind::Name,
                name: written.to_owned(),
                similar,
            })
        };
        let is_of_block = self
            .symbols
            .find(written)
            .is_some_and(|name| self.bound_in_block.contains(&name));
        if is_of_block {
            return error(NameError::BoundInBlock {
                name: written.to_owned(),
            });
        }
        let call = self.named_call.filter(|call| call.name == name.0);
        if let Some(method) = call.and_then(|call| self.called_as_method(written, call)) {
            return unknown(None).rewritten(method);
        }
        let similar = self
            .familiar_constructor(written)
            .or_else(|| similar(written, self.values_in_scope(), self.symbols));
        let is_same_word = |similar: &String| {
            let word = |name: &str| name.trim_end_matches('!').to_lowercase();
            word(similar) == word(written)
        };
        if similar.as_ref().is_some_and(is_same_word) {
            return unknown(similar);
        }
        self.foreign(written, call).map_or_else(
            || unknown(similar),
            |foreign| written_otherwise(unknown(None), foreign),
        )
    }

    /// Returns the error for `module.member` if `module` names nothing in
    /// scope.
    pub(super) fn unknown_head(
        &self,
        module: s::Name,
        member: s::Name,
        used: MemberUse,
    ) -> PassError {
        let [written, member] = [module, member].map(|name| name.text(self.source).to_owned());
        let Some(path) = self.module_path(&written, &member) else {
            return self.unknown_name(module);
        };
        let problem = NameError::UnimportedModule {
            module: written,
            used,
            import: format!("import {path} {{{member}}}"),
            member,
        };
        error(self.module, module.0, problem)
    }

    /// Returns the path to import the module `name` with. The module is a file
    /// of this package, or a module of `faun` that exports `member`.
    fn module_path(&self, name: &str, member: &str) -> Option<String> {
        if is_module_of(self.package, self.modules, self.module, name) {
            return Some(name.to_owned());
        }
        let written = name;
        let [name, member] = [name, member].map(|name| self.symbols.find(name));
        let sources = &self.modules[self.module.index()].import_sources;
        let standard = sources.iter().find(|source| source.path == "faun")?;
        let module = *standard.interface(self.modules).modules.get(&name?)?;
        let exported = &self.modules[module.index()].public.values;
        exported
            .contains_key(&member?)
            .then(|| format!("faun.{written}"))
    }

    /// Returns the import of a value that `faun`, the host or an already
    /// imported module exports.
    fn import_from_source(&self, written: &str) -> Option<String> {
        let name = self.symbols.find(written)?;
        let sources = &self.modules[self.module.index()].import_sources;
        let source = sources
            .iter()
            .find(|source| source.interface(self.modules).values.contains_key(&name))?;
        Some(format!("import {} {{{written}}}", source.path))
    }

    /// Returns the error for `greet!` if this module defines `greet` without
    /// the `!` and its body calls an effect.
    fn unmarked_effect(&self, written: &str) -> Option<NameError> {
        let defined = written.strip_suffix('!')?;
        let clauses = self.modules[self.module.index()].syntax.items.iter();
        let clauses = clauses.filter_map(|item| match item {
            s::Item::Clause(clause) if clause.name.text(self.source) == defined => Some(clause),
            _ => None,
        });
        let first = clauses.clone().next()?;
        let effect = clauses
            .flat_map(|clause| self.tree.branches(clause.results))
            .find_map(|branch| self.effect_in(branch.result))?;
        Some(NameError::UnmarkedEffect {
            name: written.to_owned(),
            defined: defined.to_owned(),
            at: first.name.0,
            effect: effect.text(self.source).to_owned(),
        })
    }

    /// Returns a name in `expression` that ends in `!`, if there is one.
    pub(super) fn effect_in(&self, expression: s::ExprId) -> Option<s::Name> {
        self.find(expression, |part| match self.tree[part].kind {
            s::ExprKind::Name(name) | s::ExprKind::Method { name, .. } => {
                Some(name).filter(|name| name.text(self.source).ends_with('!'))
            }
            _ => None,
        })
    }

    /// Returns the first result of `matches` for `expression` and the
    /// expressions inside it. An expression is tried before its parts.
    pub(super) fn find<T>(
        &self,
        expression: s::ExprId,
        mut matches: impl FnMut(s::ExprId) -> Option<T>,
    ) -> Option<T> {
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            let found = matches(expression);
            if found.is_some() {
                return found;
            }
            let _ = self.tree.try_for_each_child(expression, |child| {
                pending.push(child);
                Ok::<(), ()>(())
            });
        }
        None
    }

    /// Returns the error for a type's name that is used as a value.
    pub(super) fn type_as_value(&self, name: s::Name, constructor: Option<String>) -> PassError {
        let written = name.text(self.source);
        let spelling = self.symbols.find(written);
        let binding = spelling.and_then(|spelling| self.scope.names.types.get(&spelling));
        let is_prelude = self.modules[self.module.index()]
            .import_sources
            .iter()
            .filter(|source| source.path == "faun")
            .any(|source| {
                let types = &source.interface(self.modules).types;
                spelling
                    .and_then(|spelling| types.get(&spelling))
                    .is_some_and(|ty| binding.is_some_and(|own| own.canonical == ty.canonical))
            });
        if !is_prelude
            && let Some(binding) = binding
            && let Some(private) = self.private_constructor(name, name, binding)
        {
            return private;
        }
        let is_plain = constructor.is_none();
        let error = error(
            self.module,
            name.0,
            NameError::TypeAsValue {
                name: written.to_owned(),
                constructor,
            },
        );
        let has = |method| binding.is_some_and(|own| has_method(own, method, self.symbols));
        let call = self.named_call.filter(|call| call.name == name.0);
        let argument = call.and_then(NamedCall::only_argument);
        let argument = argument.map(|argument| &self.tree[argument]);
        let foreign = match argument {
            Some(argument) if written == "Str" && self.is_list_of_numbers(argument) => {
                Some(Foreign::Bytes {
                    value: argument.span,
                })
            }
            Some(_) if written == "Str" => call.and_then(|call| self.converted_to_text(call)),
            Some(argument) if matches!(argument.kind, s::ExprKind::String(_)) => has("from_str")
                .then_some(Foreign::Parse {
                    ty: written,
                    text: Some(argument.span),
                }),
            None if is_plain && has("empty") => Some(Foreign::Empty { owner: written }),
            _ => None,
        };
        let Some(foreign) = foreign else {
            return error;
        };
        written_otherwise(error, foreign)
    }

    /// Returns the error for `owner.member` if the type's module keeps that
    /// constructor private.
    pub(super) fn private_constructor(
        &self,
        owner: s::Name,
        member: s::Name,
        binding: &TypeBinding,
    ) -> Option<PassError> {
        let constructor = member.text(self.source);
        let (sealed, found) = self.sealed(owner.text(self.source), binding)?;
        found
            .constructors
            .contains_key(&self.symbols.find(constructor)?)
            .then(|| constructors::private(constructor, sealed).at(self.module, member.0))
    }

    fn sealed<'s>(
        &'s self,
        owner: &'s str,
        binding: &TypeBinding,
    ) -> Option<(Sealed<'s>, SealedType<'s>)> {
        let reader = &self.modules[self.module.index()];
        let spelling = self.symbols.find(owner)?;
        let found = sealed_type(spelling, binding.canonical, reader, self.modules)?;
        let source = found.source;
        let is_own = [source.module, self.module]
            .iter()
            .all(|module| self.package.contains(module));
        let sealed = Sealed {
            owner,
            module: Some(&source.path),
            is_own,
            // A program can't create the host's types. It is only passed them.
            has_methods: !binding.methods.is_empty() && source.path != "faun.host",
        };
        Some((sealed, found))
    }

    /// Returns the error for a constructor `member` that `owner` doesn't have,
    /// private or not.
    pub(super) fn missing_constructor(
        &self,
        owner: s::Name,
        member: s::Name,
        binding: &TypeBinding,
    ) -> PassError {
        let [owner, written] = [owner, member].map(|name| name.text(self.source));
        let missing = Message::from(NameError::MissingMember {
            owner: owner.to_owned(),
            member: written.to_owned(),
            kind: MemberKind::Constructor,
            similar: similar(written, binding.constructors.keys(), self.symbols),
        });
        let error = match self.sealed(owner, binding) {
            Some((sealed, _)) => constructors::name_no_constructor(missing, sealed),
            None => missing,
        };
        error.at(self.module, member.0)
    }

    pub(super) fn missing_method(
        &self,
        owner: s::Name,
        member: s::Name,
        binding: &TypeBinding,
    ) -> PassError {
        let [ty, written] = [owner, member].map(|name| name.text(self.source));
        let foreign = self.foreign_method(ty, member, binding);
        let similar = match foreign {
            None => similar_member(ty, written, binding, self.scope, self.symbols),
            Some(_) => None,
        };
        let problem = NameError::MissingMember {
            owner: ty.to_owned(),
            member: written.to_owned(),
            kind: MemberKind::Method,
            similar,
        };
        let error = error(self.module, member.0, problem);
        match (self.converted_by_method(owner, member), foreign) {
            (Some(method), _) => error.rewritten(method),
            (None, Some(foreign)) => written_otherwise(error, foreign),
            (None, None) => error,
        }
    }

    /// Returns the Faun way to write `Map.new()` or `Int.parse("42")`.
    fn foreign_method<'n>(
        &self,
        owner: &'n str,
        member: s::Name,
        binding: &TypeBinding,
    ) -> Option<Foreign<'n>> {
        let methods = binding.methods.keys();
        let methods = methods.map(|&method| self.symbols.text(method));
        match spelling::familiar(member.text(self.source), &methods)? {
            "empty" => Some(Foreign::Empty { owner }),
            "from_str" => {
                let call = self.named_call.filter(|call| call.name == member.0)?;
                let text = &self.tree[call.only_argument()?];
                matches!(text.kind, s::ExprKind::String(_)).then_some(Foreign::Parse {
                    ty: owner,
                    text: Some(text.span),
                })
            }
            _ => None,
        }
    }

    /// Returns the error for `Dict.new()` or `Dict.size` if nothing in scope is
    /// named `Dict`.
    ///
    /// Without this error, `Dict` would be read as a tag, which has no fields
    /// or methods of its own.
    pub(super) fn unknown_owner(
        &self,
        head: s::ExprId,
        method: Option<s::Name>,
    ) -> Option<PassError> {
        let s::ExprKind::Name(owner) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let written = owner.text(self.source);
        let spelling = self.symbols.find(written);
        let names = &self.scope.names;
        let is_known = spelling.is_some_and(|spelling| {
            names.types.contains_key(&spelling) || names.constructors.contains_key(&spelling)
        });
        if !capitalised(written) || is_known {
            return None;
        }
        let is_type = spelling.is_some_and(|name| self.scope.importable_types.contains_key(&name))
            || familiar_type(written, self.scope, self.symbols).is_some();
        let is_derived = method.is_some_and(|method| {
            matches!(
                method.text(self.source),
                "equals" | "compare" | "inspect" | "hash_into"
            )
        });
        (is_type && !is_derived)
            .then(|| unknown_type(self.module, owner, 0, self.source, self.scope, self.symbols))
    }

    fn foreign(&self, written: &str, call: Option<NamedCall>) -> Option<Foreign<'static>> {
        let purpose = spelling::foreign_purpose(written)?;
        let argument = call.and_then(NamedCall::only_argument);
        let span = argument.map(|argument| self.tree[argument].span);
        Some(match purpose {
            Purpose::Null if call.is_none() => Foreign::Null,
            Purpose::Panic => Foreign::Panic,
            Purpose::Assert => Foreign::Assert,
            Purpose::Bind if call.is_none() => Foreign::Bind,
            Purpose::Await => Foreign::Await,
            Purpose::Range => Foreign::Range { count: span },
            Purpose::Parse(ty) => Foreign::Parse {
                ty,
                text: span.filter(|_| {
                    let written = argument.map(|argument| &self.tree[argument].kind);
                    matches!(written, Some(s::ExprKind::String(_)))
                }),
            },
            Purpose::Text => return self.converted_to_text(call?),
            Purpose::Open if self.host_has("Files", "open!") => Foreign::Open {
                path: span.filter(|_| self.has_host()),
            },
            Purpose::Input if self.host_has("Stdin", "read_line!") => Foreign::Input,
            Purpose::Null | Purpose::Open | Purpose::Input | Purpose::Bind => return None,
        })
    }

    fn is_list_of_numbers(&self, expression: &s::Expr) -> bool {
        let s::ExprKind::List(elements, None) = expression.kind else {
            return false;
        };
        let elements = &self.tree[elements];
        let is_number =
            |&element: &s::ExprId| matches!(self.tree[element].kind, s::ExprKind::Number(_));
        !elements.is_empty() && elements.iter().all(is_number)
    }

    /// Suggests `"${x}"` for `str(x)`. There is no suggestion if the call is
    /// only a part of what a `${…}` contains.
    fn converted_to_text(&self, call: NamedCall) -> Option<Foreign<'static>> {
        let value = self.tree[call.only_argument()?].span;
        match self.interpolation {
            None => Some(Foreign::Text { value }),
            Some(interpolation) if interpolation == call.whole => {
                Some(Foreign::InterpolatedText { value })
            }
            Some(_) => None,
        }
    }

    fn has_host(&self) -> bool {
        let host = self.symbols.find("host");
        host.is_some_and(|host| self.locals.contains_key(&host))
    }

    fn host_has(&self, ty: &str, method: &str) -> bool {
        let binding = self.host_type(ty);
        binding.is_some_and(|binding| has_method(binding, method, self.symbols))
    }

    fn host_type(&self, ty: &str) -> Option<&TypeBinding> {
        let sources = &self.modules[self.module.index()].import_sources;
        let source = sources.iter().find(|source| source.path == "faun.host")?;
        let ty = self.symbols.find(ty)?;
        source.interface(self.modules).types.get(&ty)
    }

    /// Rewrites `Int.from_u8(c)` as `c.to_int()`, if `U8` has that method.
    pub(super) fn converted_by_method(&self, owner: s::Name, member: s::Name) -> Option<Rewrite> {
        let call = self.named_call.filter(|call| call.name == member.0)?;
        let [owner, member] = [owner, member].map(|name| name.text(self.source));
        let method = converting_method(owner, member, self.scope, self.symbols)?;
        Some(conversion_method(self.tree[call.first].span, &method))
    }

    fn familiar_constructor(&self, written: &str) -> Option<String> {
        let familiar = match written {
            "true" => "True",
            "false" => "False",
            "ok" | "some" => "Ok",
            "error" | "err" => "Error",
            _ => return None,
        };
        let constructor = self.symbols.find(familiar)?;
        let is_visible = self.scope.names.constructors.contains_key(&constructor);
        is_visible.then(|| familiar.to_owned())
    }

    /// Rewrites `size(xs)` as `xs.size()` if a type in scope has the method,
    /// and a call such as `print(x)` as a call of the host's effect.
    fn called_as_method(&self, written: &str, call: NamedCall) -> Option<Rewrite> {
        if let Some(effect) = self.host_effect(written) {
            let arguments = s::Span {
                start: call.name.end,
                end: call.whole.end,
            };
            return Some(host_effect(effect, arguments, self.has_host()));
        }
        let methods = self
            .scope
            .names
            .types
            .values()
            .flat_map(|binding| binding.methods.keys())
            .map(|&method| self.symbols.text(method));
        let method = methods
            .clone()
            .find(|method| *method == written)
            .or_else(|| spelling::familiar(written, &methods))
            .filter(|method| !spelling::is_type_function(method))?;
        let first = self.tree[call.first].span;
        let rest = s::Span {
            start: first.end,
            end: call.whole.end,
        };
        let rest = rest.text(self.source).trim_start_matches([',', ' ']);
        Some(method_call(first, method, rest))
    }

    /// Returns the host's effect called `written`. The name may be one from
    /// another language, such as `echo` for `println!`.
    fn host_effect(&self, written: &str) -> Option<&str> {
        let methods = &self.host_type("Host")?.methods;
        let mut methods = methods.keys().map(|&method| self.symbols.text(method));
        let effect = match written {
            "print" | "println" | "printf" | "puts" | "echo" => "println!",
            _ => written,
        };
        methods.find(|method| *method == effect && method.ends_with('!'))
    }
}
