//! What a name that is not in scope was probably meant to be.

use super::{
    ClauseResolver, HashMap, ModuleId, NameKind, PassError, ResolveError, Scope, Symbol, Symbols,
    TypeBinding, error, s, similar,
};
use crate::diagnostic::{Piece, Rewrite};
use crate::modules::LoadedModule;
use crate::spelling;

/// A function called by name, with its first argument.
#[derive(Clone, Copy)]
pub(super) struct NamedCall {
    pub(super) name: s::Span,
    pub(super) whole: s::Span,
    pub(super) first: s::Span,
}

impl NamedCall {
    pub(super) fn of(
        tree: &s::Tree,
        call: &s::Expr,
        name: s::Span,
        arguments: s::Run<s::ExprId>,
    ) -> Option<Self> {
        let first = *tree[arguments].first()?;
        Some(Self {
            name,
            whole: call.span,
            first: tree[first].span,
        })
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
        Some(from) => ResolveError::UnimportedType {
            import: format!("import {from} {{{written}}}"),
            name: written,
        },
        None => ResolveError::Unknown {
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
        if written == "not" {
            return error(self.module, name.0, ResolveError::Not);
        }
        let call = self.named_call.filter(|call| call.name == name.0);
        let method = call.and_then(|call| self.called_as_method(written, call));
        let similar = match method {
            Some(_) => None,
            None => self
                .familiar_constructor(written)
                .or_else(|| similar(written, self.values_in_scope(), self.symbols)),
        };
        let problem = ResolveError::Unknown {
            kind: NameKind::Name,
            similar,
            name: written.to_owned(),
        };
        let error = error(self.module, name.0, problem);
        match method {
            Some(method) => error.rewritten(method),
            None => error,
        }
    }

    /// `Int.from_u8(c)` as `c.to_int()`, where that is the conversion.
    pub(super) fn converted_by_method(&self, owner: s::Name, member: s::Name) -> Option<Rewrite> {
        let call = self.named_call.filter(|call| call.name == member.0)?;
        let [owner, member] = [owner, member].map(|name| name.text(self.source));
        let method = converting_method(owner, member, self.scope, self.symbols)?;
        Some(Rewrite {
            help: "convert it".to_owned(),
            code: vec![
                Piece::Receiver(call.first),
                Piece::Text(format!(".{method}()")),
            ],
        })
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
            return Some(Rewrite {
                help: "call it on the host".to_owned(),
                code: vec![
                    Piece::Text(format!("host.{effect}")),
                    Piece::Source(arguments),
                ],
            });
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
        let rest = s::Span {
            start: call.first.end,
            end: call.whole.end,
        };
        let rest = rest.text(self.source).trim_start_matches([',', ' ']);
        Some(Rewrite {
            help: "call it as a method".to_owned(),
            code: vec![
                Piece::Receiver(call.first),
                Piece::Text(format!(".{method}({rest}")),
            ],
        })
    }

    /// The effect of the host that `written` names, or that it names in
    /// other languages.
    fn host_effect(&self, written: &str) -> Option<&str> {
        let sources = &self.modules[self.module.index()].import_sources;
        let source = sources.iter().find(|source| source.path == "std.host")?;
        let host = self.symbols.find("Host")?;
        let methods = &source.interface(self.modules).types.get(&host)?.methods;
        let mut methods = methods.keys().map(|&method| self.symbols.text(method));
        let effect = match written {
            "print" | "println" | "printf" | "puts" | "echo" => "println!",
            _ => written,
        };
        methods.find(|method| *method == effect && method.ends_with('!'))
    }
}
