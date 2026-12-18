//! Report a tag that was meant as a constructor the module has not imported.

use super::unify::CONTAINS_ITSELF;
use super::{Advised, Checker, Mismatch, ModuleId, ModuleSite, PassError, Symbol, Ty, View};
use crate::unimported::UnimportedConstructor;

/// A tag with the spelling of a constructor that its module could import.
#[derive(Clone, Copy, Debug)]
pub(super) struct SuspectTag {
    at: ModuleSite,
    tag: Symbol,
    ty: Ty,
}

impl Checker<'_> {
    pub(super) fn record_tag(&mut self, at: ModuleSite, tag: Symbol, ty: Ty) {
        let unimported = &self.program.unimported_constructors[&at.module];
        if unimported.iter().any(|found| found.spelling == tag) {
            self.work.suspect_tags.push(SuspectTag { at, tag, ty });
        }
    }

    /// The constructor of `owner` that `tag` spells, if `module` could import
    /// it but has not.
    pub(super) fn unimported_constructor(
        &self,
        module: ModuleId,
        owner: Symbol,
        tag: Symbol,
    ) -> Option<&UnimportedConstructor> {
        self.program.unimported_constructors[&module]
            .iter()
            .find(|found| {
                found.spelling == tag && self.constructor_owner(found.constructor) == Some(owner)
            })
    }

    pub(super) fn not_imported(
        &self,
        at: ModuleSite,
        unimported: &UnimportedConstructor,
    ) -> PassError {
        let message = self.not_imported_message(unimported);
        unimported.advise(PassError::at(at.module, at.span, message))
    }

    pub(super) fn unimported_in_mismatch(
        &self,
        error: &PassError,
        module: ModuleId,
        types: [Ty; 2],
        reason: &Mismatch,
    ) -> Option<PassError> {
        if matches!(reason, Mismatch::Reason(CONTAINS_ITSELF)) {
            return self.unimported_recursive(types);
        }
        let TagsForType { owner, row } = TagsForType::find(types)?;
        self.unimported_in_row(error, module, owner, row)
    }

    /// Two types that each own a word, where one was expected and the other
    /// found: a word written once, its owner chosen by one use and needed
    /// as the other by another.
    pub(super) fn owners_in_mismatch(
        &self,
        error: PassError,
        module: ModuleId,
        [a, b]: [Ty; 2],
    ) -> PassError {
        let (View::Named(first, _), View::Named(second, _)) = (a.view(), b.view()) else {
            return error;
        };
        let shared = self.work.pending_tags.iter().find(|pending| {
            let owners: Vec<_> = pending
                .dual
                .candidates
                .iter()
                .filter_map(|candidate| self.constructor_owner(*candidate))
                .collect();
            let built = self.env.infer.resolve(pending.result);
            pending.module == module
                && pending.dual.home.is_none()
                && (built == a || built == b)
                && owners.contains(&first)
                && owners.contains(&second)
        });
        let Some(pending) = shared else {
            return error;
        };
        let word = self.symbols.text(pending.dual.spelling);
        let [first, second] = [first, second].map(|owner| self.symbols.spelling(owner));
        error
            .note(format!(
                "`{word}` could be `{first}.{word}` or `{second}.{word}`, and its uses need both"
            ))
            .help(format!(
                "write `{first}.{word}` or `{second}.{word}` where each is meant"
            ))
    }

    /// A value of a type whose constructors the module owns, where a row
    /// holding one of their words is expected: the word was never a tag.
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
            data.constructors
                .iter()
                .find(|found| {
                    self.symbols.spelling(found.name) == self.symbols.text(*tag)
                        && visible.contains(&found.name)
                })
                .map(|_| *tag)
        });
        let Some(tag) = owned else {
            return error;
        };
        let word = self.symbols.text(tag);
        let owner_name = self.symbols.spelling(owner);
        error
            .note(format!(
                "`{word}` is `{owner_name}.{word}` throughout this module, never a tag"
            ))
            .note(super::pending::OWNED_WORDS_NOTE)
            .help(self.owned_word_help(module, tag, &[owner]))
    }

    /// `f(Succ(n)) -> f(n)` makes a tag contain its own type, which only a
    /// constructor can.
    fn unimported_recursive(&self, types: [Ty; 2]) -> Option<PassError> {
        self.work.suspect_tags.iter().find_map(|suspect| {
            let row = self.env.infer.resolve(suspect.ty);
            if !types.iter().any(|ty| contains(*ty, row)) {
                return None;
            }
            let unimported = self.program.unimported_constructors[&suspect.at.module]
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

    /// Whether `row` has only tags that spell `owner`'s constructors.
    fn spells(&self, owner: Symbol, row: Ty) -> bool {
        let (Some(data), View::Variants(tags, _)) = (self.declaration(owner), row.view()) else {
            return false;
        };
        tags.iter().all(|(tag, _)| {
            let spelled = self.symbols.text(*tag);
            data.constructors
                .iter()
                .any(|found| self.symbols.spelling(found.name) == spelled)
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
        if let Some((suspect, unimported)) =
            suspects().find(|(suspect, _)| is_same(self.env.infer.resolve(suspect.ty), row))
        {
            return Some(self.not_imported(suspect.at, unimported));
        }
        // A use of a generalized definition has a row of its own.
        let (_, unimported) = suspects().find(|(suspect, _)| suspect.at.module == module)?;
        let note = self.not_imported_message(unimported);
        Some(unimported.advise(error.clone().note(note)))
    }

    fn not_imported_message(&self, unimported: &UnimportedConstructor) -> String {
        let spelled = self.symbols.text(unimported.spelling);
        format!("constructor `{spelled}` is not imported")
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
    is_same(ty, part) || ty.parts().into_iter().any(|inner| contains(inner, part))
}

/// Where two types differ, one contains tags and the other a declared type.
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
            // A constructor passed bare builds its type.
            (View::Function(_, built), View::Variants(..)) => Self::find([built, b]),
            (View::Variants(..), View::Function(_, built)) => Self::find([a, built]),
            (View::Named(x, xs), View::Named(y, ys)) if x == y => within(xs, ys),
            (View::Tuple(xs), View::Tuple(ys)) => within(xs, ys),
            _ => None,
        }
    }
}
