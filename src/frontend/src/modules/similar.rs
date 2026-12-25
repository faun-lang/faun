//! Finds the name a misspelled import or export was probably meant to be,
//! among those that could stand in its place.

use std::path::Path;

use super::{Interface, Loader, Root, existing_folder, module_path};
use crate::ast::Exposure;
use crate::lex::{Kind, lex};
use crate::spelling::{closest, familiar_type};
use crate::{Symbol, Symbols};

/// The path to write in place of `parts`, which `importer` imports and which
/// names no module. Other languages have made `std` a habit, so it suggests
/// `faun`.
pub(super) fn module(
    loader: &Loader,
    root: &Root,
    parts: &[String],
    importer: &Path,
) -> Option<String> {
    let standard = [&["faun".to_owned()], parts].concat();
    if loader.can_import_package(root, &standard) {
        return Some(standard.join("."));
    }
    let is_abbreviated = parts[0] == "std";
    if is_abbreviated {
        let whole = [&["faun".to_owned()], &parts[1..]].concat();
        if loader.can_import_package(root, &whole) {
            return Some(whole.join("."));
        }
    }
    let mut directory = root.directory.clone();
    let mut wrong = 0;
    while wrong + 1 < parts.len() && directory.join(&parts[wrong]).is_dir() {
        directory.push(&parts[wrong]);
        wrong += 1;
    }
    if is_abbreviated && wrong == 0 {
        return Some("faun".to_owned());
    }
    let mut names = names_in(&directory);
    if wrong == 0 {
        names.extend(root.dependencies.keys().cloned());
        names.push("faun".to_owned());
    }
    let replaced = |name: &str| {
        let mut path = parts.to_vec();
        name.clone_into(&mut path[wrong]);
        path
    };
    names.retain(|name| {
        let path = replaced(name);
        loader.can_import_package(root, &path)
            || module_path(&root.directory, &path)
                .is_ok_and(|module| module.canonicalize().is_ok_and(|module| module != importer))
    });
    let similar = closest(&parts[wrong], names.iter().map(String::as_str))?;
    Some(replaced(similar).join("."))
}

/// The names of the files and directories that an import could write.
fn names_in(directory: &Path) -> Vec<String> {
    let is_name = |text: &str| {
        lex(text).is_ok_and(|tokens| matches!(&tokens[..], [name, _] if name.kind == Kind::Ident))
    };
    std::fs::read_dir(existing_folder(directory))
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| Some(entry.path().file_stem()?.to_str()?.to_owned()))
        .filter(|name| is_name(name))
        .collect()
}

/// The export of `face` to write in place of the one `exposure` names.
pub(super) fn imported_name(
    exposure: &Exposure,
    face: &Interface,
    source: &str,
    symbols: &Symbols,
) -> Option<String> {
    let is_renamed = exposure.exported != exposure.local;
    let local = exposure.local.text(source);
    let keeps_kind = |name: &&str| {
        let is_upper = |name: &str| name.starts_with(char::is_uppercase);
        !is_renamed
            || is_upper(name) == is_upper(local) && name.ends_with('!') == local.ends_with('!')
    };
    let others = face
        .values
        .keys()
        .chain(face.constructors.keys())
        .filter(|_| !exposure.constructors);
    let exported = exposure.exported.text(source);
    let familiar = familiar_type(exported)
        .and_then(|familiar| symbols.find(familiar))
        .filter(|familiar| face.types.contains_key(familiar));
    if let Some(familiar) = familiar {
        return Some(symbols.text(familiar).to_owned());
    }
    let names = face.types.keys().chain(others);
    closest(
        exported,
        names.map(|&name| symbols.text(name)).filter(keeps_kind),
    )
    .map(str::to_owned)
}

/// The name of `scope` that an `export` could write in place of `name`. The
/// prelude's names are left out, since a module exports its own.
pub(super) fn exported_name(
    name: &str,
    scope: &Interface,
    prelude: Option<&Interface>,
    symbols: &Symbols,
) -> Option<String> {
    let is_own = |name: &&Symbol| {
        prelude.is_none_or(|prelude| {
            !prelude.values.contains_key(*name) && !prelude.types.contains_key(*name)
        })
    };
    let names = scope
        .values
        .keys()
        .chain(scope.types.keys())
        .chain(scope.modules.keys());
    closest(name, names.filter(is_own).map(|&name| symbols.text(name))).map(str::to_owned)
}
