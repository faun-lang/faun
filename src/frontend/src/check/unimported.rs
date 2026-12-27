//! Report a tag or a word that was meant as a constructor the module has not
//! imported.

use super::{Checker, Mismatch, ModuleId, ModuleSite, PassError, Symbol, Ty, View, show};
use crate::ast::Span;
use crate::diagnostic::Message;
use crate::unimported::{Access, UnimportedConstructor};
use faun_diagnostics::constructors::{self, OwnedWord};
use faun_diagnostics::types::Conflict;
use rustc_hash::FxHashMap as HashMap;

/// A tag with the spelling of a constructor that its module could import.
#[derive(Clone, Copy, Debug)]
pub(super) struct SuspectTag {
    at: ModuleSite,
    tag: Symbol,
    ty: Ty,
}

/// A constructor in scope, written without its type. The module could import
/// another constructor with the same name but hasn't.
#[derive(Clone, Copy, Debug)]
pub(super) struct SuspectWord {
    at: ModuleSite,
    constructor: Symbol,
    spelling: Symbol,
}

impl Checker<'_> {
    /// The constructors that `module` could import but hasn't. Finding them
    /// reads what every imported package exports, so it waits for a word that
    /// could be one of them.
    pub(super) fn unimported(&self, module: ModuleId) -> &[UnimportedConstructor] {
        self.unimported[module.index()].get_or_init(|| {
            let modules = &self.cx.modules;
            let visible = &self.program.visible_constructors[&module];
            UnimportedConstructor::all(&modules[module.index()], visible, modules, self.symbols)
        })
    }

    /// The number of constructors in the whole program with this spelling.
    fn constructors_spelled(&self, word: &str) -> usize {
        let count = self.spelled_constructors.get_or_init(|| {
            let mut count = HashMap::default();
            for name in self.env.constructors.names() {
                *count.entry(self.symbols.spelling(*name)).or_default() += 1;
            }
            count
        });
        count.get(word).copied().unwrap_or_default()
    }

    pub(super) fn record_word(&mut self, at: ModuleSite, constructor: Symbol) {
        let written = self.symbols.spelling(constructor);
        if self.constructors_spelled(written) < 2 {
            return;
        }
        let unimported = (self.unimported(at.module).iter())
            .find(|found| self.symbols.text(found.spelling) == written);
        if let Some(unimported) = unimported {
            let spelling = unimported.spelling;
            self.work.suspect_words.push(SuspectWord {
                at,
                constructor,
                spelling,
            });
        }
    }

    /// Returns the error for a word in `span` that builds a value of one of
    /// `types`, if the other type has a constructor of the same name that the
    /// module hasn't imported.
    pub(super) fn unimported_word(
        &self,
        module: ModuleId,
        span: Span,
        [a, b]: [Ty; 2],
    ) -> Option<PassError> {
        let (View::Named(a, _), View::Named(b, _)) = (a.view(), b.view()) else {
            return None;
        };
        self.work
            .suspect_words
            .iter()
            .filter(|word| {
                word.at.module == module
                    && span.start <= word.at.span.start
                    && word.at.span.end <= span.end
            })
            .find_map(|word| {
                let owner = self.constructor_owner(word.constructor)?;
                let expected = match owner {
                    owner if owner == a => b,
                    owner if owner == b => a,
                    _ => return None,
                };
                let unimported = self.unimported_constructor(module, expected, word.spelling)?;
                let constructor = format!(
                    "{}.{}",
                    self.symbols.spelling(expected),
                    self.symbols.text(word.spelling)
                );
                let error = self.out_of_scope(&constructor, unimported, module);
                Some(error.at(word.at.module, word.at.span))
            })
    }

    pub(super) fn record_tag(&mut self, at: ModuleSite, tag: Symbol, ty: Ty) {
        if self.constructors_spelled(self.symbols.text(tag)) == 0 {
            return;
        }
        let mut unimported = self.unimported(at.module).iter();
        if unimported.any(|found| found.spelling == tag) {
            self.work.suspect_tags.push(SuspectTag { at, tag, ty });
        }
    }

    /// The constructor of `owner` that `tag` spells, if `module` does not have
    /// it in scope.
    pub(super) fn unimported_constructor(
        &self,
        module: ModuleId,
        owner: Symbol,
        tag: Symbol,
    ) -> Option<&UnimportedConstructor> {
        self.unimported(module).iter().find(|found| {
            found.spelling == tag && self.constructor_owner(found.constructor) == Some(owner)
        })
    }

    pub(super) fn not_imported(
        &self,
        at: ModuleSite,
        unimported: &UnimportedConstructor,
    ) -> PassError {
        let constructor = self.symbols.text(unimported.spelling);
        self.out_of_scope(constructor, unimported, at.module)
            .at(at.module, at.span)
    }

    fn out_of_scope(
        &self,
        constructor: &str,
        unimported: &UnimportedConstructor,
        reader: ModuleId,
    ) -> Message {
        match &unimported.access {
            Access::Import(missing) => constructors::not_imported(constructor, missing),
            Access::Sealed { .. } => {
                let owner = self.constructor_owner(unimported.constructor);
                let data = owner.and_then(|owner| self.declaration(owner));
                let data = data.expect("a sealed constructor has a declared type");
                constructors::private(constructor, self.sealed(data, reader))
            }
        }
    }

    /// Adds the names of the constructors of `owner` to `error`, or says that
    /// they are private if the module can't name them.
    pub(super) fn name_constructors(
        &self,
        error: Message,
        module: ModuleId,
        owner: Symbol,
    ) -> Message {
        let Some(data) = self.declaration(owner) else {
            return error;
        };
        let visible = &self.program.visible_constructors[&module];
        let declared: Vec<Symbol> = data.constructor_names().collect();
        if declared.iter().all(|name| visible.contains(name)) {
            let names: Vec<_> = declared
                .iter()
                .map(|name| self.symbols.spelling(*name))
                .collect();
            return constructors::name_constructors(error, &names);
        }
        let sealed = self.sealed(data, module);
        if sealed.module.is_some() {
            constructors::name_no_constructor(error, sealed)
        } else {
            error
        }
    }

    pub(super) fn unimported_in_mismatch(
        &self,
        error: &PassError,
        module: ModuleId,
        types: [Ty; 2],
        reason: &Mismatch,
    ) -> Option<PassError> {
        if matches!(reason, Mismatch::Conflict(Conflict::ContainsItself)) {
            return self.unimported_recursive(types);
        }
        let TagsForType { owner, row } = TagsForType::find(types)?;
        self.unimported_in_row(error, module, owner, row)
    }

    /// Explains a declared type found where a tag row is expected, or the
    /// reverse, if the row has the name of one of the type's constructors.
    ///
    /// The module can name that constructor, so the word was never a tag.
    ///
    /// `types` has the type of the marked code, then the expected one.
    pub(super) fn owned_in_mismatch(
        &self,
        error: PassError,
        module: ModuleId,
        types: [Ty; 2],
    ) -> PassError {
        let Some(TagsForType { owner, row }) = TagsForType::find(types) else {
            return error;
        };
        let (Some(data), View::Variants(tags, _)) =
            (self.declaration(owner), self.env.infer.resolve(row).view())
        else {
            return error;
        };
        let visible = &self.program.visible_constructors[&module];
        let owned = tags.iter().find_map(|(tag, _)| {
            data.constructor_names()
                .any(|found| {
                    self.symbols.spelling(found) == self.symbols.text(*tag)
                        && visible.contains(&found)
                })
                .then_some(*tag)
        });
        let Some(tag) = owned else {
            return error;
        };
        let owned = OwnedWord {
            word: self.symbols.text(tag),
            owner: self.symbols.spelling(owner),
            ownership: self.ownership(module, owner),
            row: &show(row, &self.names),
            found: &show(types[0], &self.names),
        };
        constructors::owned_word(owned).at(error.at.module, error.at.span)
    }

    /// Returns the error for an unimported constructor in code such as
    /// `f(Succ(n)) -> f(n)`. As a tag, `Succ` would contain its own type, which
    /// only a constructor of a declared type can do.
    fn unimported_recursive(&self, types: [Ty; 2]) -> Option<PassError> {
        self.work.suspect_tags.iter().find_map(|suspect| {
            let row = self.env.infer.resolve(suspect.ty);
            if !types.iter().any(|ty| contains(*ty, row)) {
                return None;
            }
            let unimported = self
                .unimported(suspect.at.module)
                .iter()
                .filter(|found| found.spelling == suspect.tag)
                .find(|found| {
                    self.constructor_owner(found.constructor)
                        .is_some_and(|owner| self.is_recursive(owner) && self.spells(owner, row))
                })?;
            Some(self.not_imported(suspect.at, unimported))
        })
    }

    fn is_recursive(&self, owner: Symbol) -> bool {
        let declared = self.declaration(owner).into_iter();
        declared.flat_map(|data| &data.constructors).any(|found| {
            let scheme = self.env.constructors.get(&found.name);
            scheme.is_some_and(|scheme| match scheme.ty.view() {
                View::Function(fields, built) => fields.iter().any(|field| contains(*field, built)),
                _ => false,
            })
        })
    }

    /// Returns whether every tag in `row` has the name of a constructor of
    /// `owner`.
    fn spells(&self, owner: Symbol, row: Ty) -> bool {
        let (Some(data), View::Variants(tags, _)) = (self.declaration(owner), row.view()) else {
            return false;
        };
        tags.iter().all(|(tag, _)| {
            let spelled = self.symbols.text(*tag);
            data.constructor_names()
                .any(|found| self.symbols.spelling(found) == spelled)
        })
    }

    /// Explains a value of type `owner` used as the type `row`, if tags that
    /// spell `owner`'s constructors gave it that type.
    pub(super) fn unimported_in_row(
        &self,
        error: &PassError,
        module: ModuleId,
        owner: Symbol,
        row: Ty,
    ) -> Option<PassError> {
        let row = self.env.infer.resolve(row);
        let View::Variants(tags, _) = row.view() else {
            return None;
        };
        if !self.spells(owner, row) {
            return None;
        }
        let suspects = || {
            self.work
                .suspect_tags
                .iter()
                .filter(|suspect| tags.iter().any(|(tag, _)| *tag == suspect.tag))
                .filter_map(|suspect| {
                    let module = suspect.at.module;
                    let unimported = self.unimported_constructor(module, owner, suspect.tag)?;
                    Some((suspect, unimported))
                })
        };
        let is_row = |suspect: &SuspectTag| {
            let built = match self.env.infer.resolve(suspect.ty).view() {
                // A constructor passed as a function builds the row.
                View::Function(_, built) => built,
                _ => self.env.infer.resolve(suspect.ty),
            };
            is_same(built, row) || is_closed_alike(built, row)
        };
        if let Some((suspect, unimported)) = suspects().find(|(suspect, _)| is_row(suspect)) {
            return Some(self.not_imported(suspect.at, unimported));
        }
        // Each use of a generalized definition has its own copy of the row, so
        // it can differ from the row of the suspect tag.
        suspects()
            .filter(|(suspect, _)| suspect.at.module == module)
            .find_map(|(_, unimported)| match &unimported.access {
                Access::Import(missing) => Some(constructors::because_not_imported(
                    error.clone(),
                    self.symbols.text(unimported.spelling),
                    missing,
                )),
                Access::Sealed { .. } => None,
            })
    }
}

/// Returns whether two closed rows have the same tags. This also finds rows
/// that are separate copies, since each use of a generalized definition copies
/// its row.
fn is_closed_alike(a: Ty, b: Ty) -> bool {
    match (a.view(), b.view()) {
        (View::Variants(xs, None), View::Variants(ys, None)) => {
            xs.len() == ys.len() && xs.iter().all(|(tag, _)| ys.iter().any(|(it, _)| it == tag))
        }
        _ => false,
    }
}

/// Two references to one row may list its tags in different orders.
fn is_same(a: Ty, b: Ty) -> bool {
    match (a.view(), b.view()) {
        (View::Variants(xs, x), View::Variants(ys, y)) => {
            x == y && xs.len() == ys.len() && xs.iter().all(|tag| ys.contains(tag))
        }
        _ => a == b,
    }
}

fn contains(ty: Ty, part: Ty) -> bool {
    is_same(ty, part) || ty.any_part(|inner| contains(inner, part))
}

/// A place where two types differ, with a tag row on one side and a declared
/// type on the other.
struct TagsForType {
    owner: Symbol,
    row: Ty,
}

impl TagsForType {
    fn find([a, b]: [Ty; 2]) -> Option<Self> {
        let within = |xs: &[Ty], ys: &[Ty]| {
            let mut pairs = xs.iter().zip(ys);
            pairs.find_map(|(x, y)| Self::find([*x, *y]))
        };
        match (a.view(), b.view()) {
            (View::Named(owner, _), View::Variants(..)) => Some(Self { owner, row: b }),
            (View::Variants(..), View::Named(owner, _)) => Some(Self { owner, row: a }),
            // A constructor without its arguments is a function that builds its
            // type.
            (View::Function(_, built), View::Variants(..)) => Self::find([built, b]),
            (View::Variants(..), View::Function(_, built)) => Self::find([a, built]),
            (View::Named(x, xs), View::Named(y, ys)) if x == y => within(xs, ys),
            (View::Tuple(xs), View::Tuple(ys)) => within(xs, ys),
            _ => None,
        }
    }
}
