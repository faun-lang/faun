//! What a name that is not in scope was probably meant to be.

use super::{
    ClauseResolver, HashMap, MemberUse, ModuleId, NameError, NameKind, PassError, Scope, Symbol,
    Symbols, TypeBinding, error, s, similar,
};
use crate::diagnostic::Rewrite;
use crate::modules::{LoadedModule, is_module_of};
use crate::spelling::{self, Purpose};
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

/// The types that `module` could import, with where each is.
pub(super) fn importable_types(
    module: &LoadedModule,
    modules: &[LoadedModule],
) -> HashMap<Symbol, String> {
    let mut importable = HashMap::default();
    for source in &module.import_sources {
        for &name in source.interface(modules).types.keys() {
            importable
                .entry(name)
                .or_insert_with(|| source.path.clone());
        }
    }
    importable
}

pub(super) fn unknown_type(
    module: ModuleId,
    name: s::Name,
    source: &str,
    scope: &Scope,
    symbols: &Symbols,
) -> PassError {
    let written = name.text(source).to_owned();
    let import = symbols
        .find(&written)
        .and_then(|name| scope.importable_types.get(&name));
    let problem = match import {
        Some(from) => NameError::UnimportedType {
            import: format!("import {from} {{{written}}}"),
            name: written,
        },
        None => NameError::Unknown {
            kind: NameKind::Type,
            similar: familiar_type(&written, scope, symbols)
                .or_else(|| similar(&written, scope.names.types.keys(), symbols)),
            name: written,
        },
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

/// `to_int`, for `Int.from_u8` where a `U8` has that method.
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

/// The member of a type that `member`, which it lacks, was meant to be.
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
    similar(member, binding.methods.keys(), symbols)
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
        match self.foreign(written, call) {
            Some(foreign) => written_otherwise(unknown(None), foreign),
            None => unknown(similar),
        }
    }

    /// `module.member`, where `module` names nothing in scope.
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

    /// How to import the module `name`: a file of this package, or a module
    /// of `std` that exports `member`.
    fn module_path(&self, name: &str, member: &str) -> Option<String> {
        if is_module_of(self.package, self.modules, self.module, name) {
            return Some(name.to_owned());
        }
        let written = name;
        let [name, member] = [name, member].map(|name| self.symbols.find(name));
        let sources = &self.modules[self.module.index()].import_sources;
        let standard = sources.iter().find(|source| source.path == "std")?;
        let module = *standard.interface(self.modules).modules.get(&name?)?;
        let exported = &self.modules[module.index()].public.values;
        exported
            .contains_key(&member?)
            .then(|| format!("std.{written}"))
    }

    /// The import of a value that `std` or a module already imported exports.
    fn import_from_source(&self, written: &str) -> Option<String> {
        let name = self.symbols.find(written)?;
        let sources = &self.modules[self.module.index()].import_sources;
        let source = sources
            .iter()
            .find(|source| source.interface(self.modules).values.contains_key(&name))?;
        Some(format!("import {} {{{written}}}", source.path))
    }

    /// `greet!`, where this module defines `greet` and its body calls an
    /// effect.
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

    /// A name with a `!` in `expression`, which a call of it needs.
    pub(super) fn effect_in(&self, expression: s::ExprId) -> Option<s::Name> {
        let tree = self.tree;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if let s::ExprKind::Name(name) | s::ExprKind::Method { name, .. } =
                tree[expression].kind
                && name.text(self.source).ends_with('!')
            {
                return Some(name);
            }
            let _ = tree.try_for_each_child(expression, |child| {
                pending.push(child);
                Ok::<(), ()>(())
            });
        }
        None
    }

    fn foreign(&self, written: &str, call: Option<NamedCall>) -> Option<Foreign> {
        let purpose = spelling::foreign_purpose(written)?;
        let argument = call.and_then(NamedCall::only_argument);
        let span = argument.map(|argument| self.tree[argument].span);
        Some(match purpose {
            Purpose::Null if call.is_none() => Foreign::Null,
            Purpose::Panic => Foreign::Panic,
            Purpose::Assert => Foreign::Assert,
            Purpose::Range => Foreign::Range { count: span },
            Purpose::Parse(ty) => Foreign::Parse {
                ty,
                text: span.filter(|_| {
                    let written = argument.map(|argument| &self.tree[argument].kind);
                    matches!(written, Some(s::ExprKind::String(_)))
                }),
            },
            Purpose::Text => match self.splice {
                None => Foreign::Text { value: span? },
                Some(splice) if Some(splice) == call.map(|call| call.whole) => {
                    Foreign::SplicedText { value: span? }
                }
                Some(_) => return None,
            },
            Purpose::Open if self.host_has("Files", "open!") => Foreign::Open {
                path: span.filter(|_| self.has_host()),
            },
            Purpose::Input if self.host_has("Stdin", "read_text!") => Foreign::Input,
            Purpose::Null | Purpose::Open | Purpose::Input => return None,
        })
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
        let source = sources.iter().find(|source| source.path == "std.host")?;
        let ty = self.symbols.find(ty)?;
        source.interface(self.modules).types.get(&ty)
    }

    /// `Int.from_u8(c)` as `c.to_int()`, where that is the conversion.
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
            _ => return None,
        };
        let constructor = self.symbols.find(familiar)?;
        let is_visible = self.scope.names.constructors.contains_key(&constructor);
        is_visible.then(|| familiar.to_owned())
    }

    /// `size(xs)` as `xs.size()`, where a type in scope has the method.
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

    /// The effect of the host that `written` names, or that it names in
    /// other languages.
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
