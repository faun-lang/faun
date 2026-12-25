//! Finds what each name in a package means and the types of its expressions,
//! for an editor. The package may not compile.
//!
//! A compile stops at the first stage with an error. [`survey`] continues, with
//! a hole in place of each wrong expression. It reports only the errors that
//! keep the package from loading. [`crate::check_package_using`] reports the
//! others.

use rustc_hash::FxHashMap as HashMap;
use std::borrow::Cow;
use std::path::Path;

use crate::ast::{DataDecl, Imported, Item, MethodItem, Module, Name, Span};
use crate::check::{self, Selected, Surveyed, Ty, View};
use crate::context::Context;
use crate::host::Main;
use crate::library::LoadedWithLibrary;
use crate::modules::{ImportSource, Interface, LoadedModule};
use crate::packages::Packages;
use crate::resolve::uses::{Meaning, Recorder, Recording, Unknown, Use};
use crate::{
    Diagnostic, ModuleId, Platform, ResolvedProgram, Source, Symbol, Symbols, declarations, derive,
    host,
};

mod labels;
pub use labels::{Label, LabelSurvey, Place, survey_labels};

#[derive(Debug)]
pub struct Survey {
    pub context: Context,
    pub types: Surveyed,
    pub prelude: ModuleId,
    modules: Vec<LoadedModule>,
    names: HashMap<ModuleId, Names>,
}

/// The names and types in a module's code, in the order written.
#[derive(Debug, Default)]
pub struct Names {
    pub uses: Vec<Use>,
    pub expressions: Vec<Typed>,
    /// The type of each local, by the first place that binds it.
    pub locals: HashMap<Span, Ty>,
    pub unknown: Vec<Unknown>,
}

#[derive(Clone, Copy, Debug)]
pub struct Typed {
    pub span: Span,
    pub ty: Ty,
}

/// The declaration of a name. A definition is declared by its signature and by
/// each clause.
#[derive(Clone, Copy, Debug)]
pub struct Declared {
    pub name: Span,
    pub item: Span,
    pub meaning: Meaning,
    pub kind: DeclaredKind,
    /// The type whose block the declaration is in.
    pub owner: Option<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclaredKind {
    Type,
    Constructor,
    Signature,
    Function,
    /// A definition without parameters.
    Value,
}

/// Checks as much of the package at `source` as possible.
///
/// # Errors
/// Reports what keeps the package's modules from loading: their syntax, their
/// imports, or names declared twice.
pub fn survey(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<Survey, Diagnostic> {
    let Checked {
        context,
        types,
        prelude,
        modules,
        recorders,
    } = check_recorded(source, platform, packages, Recording::default())?;
    let first = modules.len() - recorders.len();
    let names = (modules[first..].iter().zip(recorders))
        .map(|(module, recorder)| {
            (
                module.id,
                names_in(recorder, module, &modules, &context, &types),
            )
        })
        .collect();
    Ok(Survey {
        context,
        types,
        prelude,
        modules,
        names,
    })
}

struct Checked {
    context: Context,
    types: Surveyed,
    prelude: ModuleId,
    modules: Vec<LoadedModule>,
    /// One for each of the last modules in `modules`. The modules before those
    /// belong to the library.
    recorders: Vec<Recorder>,
}

fn check_recorded(
    source: &Path,
    platform: &Platform,
    packages: Packages,
    mut recording: Recording,
) -> Result<Checked, Diagnostic> {
    let LoadedWithLibrary {
        loaded,
        names,
        types: library,
    } = crate::library::load_package(source, platform.name(), packages)?;
    let modules = loaded.modules.clone();
    let prelude = loaded.prelude;
    let main = Main::find_in(&loaded).ok().flatten();
    let ResolvedProgram {
        program,
        mut context,
    } = crate::resolve_after(loaded, names, platform.debug(), Some(&mut recording))?;
    let program = host::sign_main(program, &context, main.as_ref());
    let declared = declarations::normalize(program);
    let derived = derive::requested(declared.clone(), &mut context).unwrap_or(declared);
    let mut environment = library.environment;
    let recorders = recording.recorders;
    if recording.is_labelled {
        let labels = recorders.iter().filter_map(|it| it.labels.as_ref());
        environment.identify(labels::written(labels), &mut context.symbols);
    }
    let types = check::survey(&derived, &context, environment, &library.typed.data);
    Ok(Checked {
        context,
        types,
        prelude,
        modules,
        recorders,
    })
}

fn names_in(
    recorder: Recorder,
    module: &LoadedModule,
    modules: &[LoadedModule],
    cx: &Context,
    types: &Surveyed,
) -> Names {
    let written = Written {
        module,
        modules,
        syntax: &module.syntax,
        source: cx.source(module.id).text(),
        symbols: &cx.symbols,
    };
    let locals = local_types(&recorder, types);
    let mut expressions: Vec<_> = (recorder.expressions.iter())
        .filter_map(|written| {
            let ty = types.expression(written.site)?;
            let span = written.span;
            Some(Typed { span, ty })
        })
        .collect();
    expressions.sort_by_key(|typed| typed.span);
    let members = recorder.members.iter().filter_map(|member| {
        let meaning = match types.selected(member.site)? {
            Selected::Method(method) => Meaning::Value(method),
            Selected::Field => Meaning::Field(member.name),
        };
        let span = member.span;
        Some(Use { span, meaning })
    });
    let declared = written.declared().into_iter().map(|declared| Use {
        span: declared.name,
        meaning: declared.meaning,
    });
    let mut uses = recorder.uses;
    uses.extend(members.chain(declared).chain(written.interface_uses()));
    uses.sort_unstable();
    uses.dedup();
    Names {
        uses,
        expressions,
        locals,
        unknown: recorder.unknown,
    }
}

/// Returns the type of each local, by the place that binds it. Several clauses
/// can have the same local, and after an error only some of them may know its
/// type.
fn local_types(recorder: &Recorder, types: &Surveyed) -> HashMap<Span, Ty> {
    let mut locals = HashMap::default();
    for (&clause, spans) in &recorder.clauses {
        for (&local, &span) in spans {
            let Some(ty) = types.local(clause, local) else {
                continue;
            };
            let known: &mut Ty = locals.entry(span).or_insert(ty);
            if matches!(known.view(), View::Var(_)) {
                *known = ty;
            }
        }
    }
    locals
}

/// A module's syntax, and what is needed to find the meaning of the names it
/// declares, imports and exports.
struct Written<'a> {
    module: &'a LoadedModule,
    modules: &'a [LoadedModule],
    /// Kept apart from `module`, because a module that was checked when the
    /// compiler was built has no syntax stored.
    syntax: &'a Module,
    source: &'a str,
    symbols: &'a Symbols,
}

impl Written<'_> {
    fn find(&self, name: Name) -> Option<Symbol> {
        self.symbols.find(name.text(self.source))
    }

    /// Returns the uses of names in the module's imports and exports.
    fn interface_uses(&self) -> Vec<Use> {
        let tree = &self.syntax.tree;
        let mut uses = Vec::new();
        let mut add = |written: Name, meaning: Option<Meaning>| {
            uses.extend(meaning.map(|meaning| Use {
                span: written.0,
                meaning,
            }));
        };
        for item in &self.syntax.items {
            match item {
                Item::Import(import) => {
                    let path = &tree[import.path];
                    let Some(source) = self.import_source(path) else {
                        continue;
                    };
                    if let Imported::Names(exposures) = import.imported {
                        let public = source.interface(self.modules);
                        for exposure in &tree[exposures] {
                            let meaning = self.meaning(public, exposure.exported);
                            add(exposure.exported, meaning);
                            add(exposure.local, meaning);
                        }
                    }
                    if let Some(&name) = path.last() {
                        add(name, Some(Meaning::Module(source.module)));
                    }
                }
                Item::Exports(exports) => {
                    for export in &tree[exports.exports] {
                        add(export.name, self.meaning(&self.module.scope, export.name));
                    }
                }
                _ => {}
            }
        }
        uses
    }

    fn import_source(&self, path: &[Name]) -> Option<&ImportSource> {
        let written: Vec<&str> = path.iter().map(|name| name.text(self.source)).collect();
        let written = written.join(".");
        let mut sources = self.module.import_sources.iter();
        sources.find(|found| found.path == written)
    }

    /// Returns what `written` means in an import or an export, where `names`
    /// has the names it can refer to.
    ///
    /// A definition can't have the name of a type, because only one of them
    /// starts with a capital. A type can have a constructor of the same name,
    /// and then `written` means the type.
    fn meaning(&self, names: &Interface, written: Name) -> Option<Meaning> {
        let name = self.find(written)?;
        let value = names.values.get(&name).copied().map(Meaning::Value);
        value
            .or_else(|| Some(Meaning::Type(names.types.get(&name)?.canonical)))
            .or_else(|| Some(Meaning::Module(*names.modules.get(&name)?)))
            .or_else(|| match names.constructors.get(&name)?[..] {
                [only] => Some(Meaning::Constructor(only)),
                _ => None,
            })
    }

    fn declared(&self) -> Vec<Declared> {
        let mut found = Vec::new();
        let value = |name| self.module.scope.values.get(&self.find(name)?).copied();
        for item in &self.syntax.items {
            match item {
                Item::Alias(alias) => found.extend(self.declared_type(alias.name, alias.span)),
                Item::Constraints(alias) => {
                    found.extend(self.declared_type(alias.name, alias.span));
                }
                Item::Data(data) => {
                    found.extend(self.declared_type(data.name, data.span));
                    found.extend(self.declared_members(data));
                }
                Item::Signature(signature) => {
                    found.extend(definition(&MethodItem::Signature(*signature), None, value));
                }
                Item::Clause(clause) => {
                    found.extend(definition(&MethodItem::Clause(*clause), None, value));
                }
                Item::Header(_)
                | Item::Import(_)
                | Item::Exports(_)
                | Item::Expect(_)
                | Item::Error(_) => {}
            }
        }
        found
    }

    fn declared_type(&self, name: Name, item: Span) -> Option<Declared> {
        let binding = self.module.scope.types.get(&self.find(name)?)?;
        Some(Declared {
            name: name.0,
            item,
            meaning: Meaning::Type(binding.canonical),
            kind: DeclaredKind::Type,
            owner: None,
        })
    }

    fn declared_members(&self, data: &DataDecl) -> Vec<Declared> {
        let types = &self.module.scope.types;
        let Some(binding) = self.find(data.name).and_then(|name| types.get(&name)) else {
            return Vec::new();
        };
        let owner = Some(binding.canonical);
        let tree = &self.syntax.tree;
        let constructors = tree[data.constructors()].iter().filter_map(|constructor| {
            let name = binding.constructors.get(&self.find(constructor.name)?)?;
            Some(Declared {
                name: constructor.name.0,
                item: data.span,
                meaning: Meaning::Constructor(*name),
                kind: DeclaredKind::Constructor,
                owner,
            })
        });
        let method = |name| binding.methods.get(&self.find(name)?).copied();
        let methods = tree[data.methods].iter();
        let methods = methods.filter_map(|item| definition(item, owner, method));
        constructors.chain(methods).collect()
    }
}

fn definition(
    method: &MethodItem,
    owner: Option<Symbol>,
    canonical: impl Fn(Name) -> Option<Symbol>,
) -> Option<Declared> {
    let (name, item, kind) = match method {
        MethodItem::Signature(signature) => {
            (signature.name, signature.span, DeclaredKind::Signature)
        }
        MethodItem::Clause(clause) if clause.patterns.is_empty() => {
            (clause.name, clause.span, DeclaredKind::Value)
        }
        MethodItem::Clause(clause) => (clause.name, clause.span, DeclaredKind::Function),
        MethodItem::Expect(_) | MethodItem::Error(_) => return None,
    };
    Some(Declared {
        name: name.0,
        item,
        meaning: Meaning::Value(canonical(name)?),
        kind,
        owner,
    })
}

impl Survey {
    #[must_use]
    pub fn modules(&self) -> &[LoadedModule] {
        &self.modules
    }

    /// # Panics
    /// Panics if `id` is of another survey.
    #[must_use]
    pub fn module(&self, id: ModuleId) -> &LoadedModule {
        &self.modules[id.index()]
    }

    /// # Panics
    /// Panics if `id` is of another survey.
    #[must_use]
    pub fn source(&self, id: ModuleId) -> &Source {
        self.context.source(id)
    }

    /// Returns `None` for a module of the standard library or the host. Those
    /// are checked before the package, and their names aren't recorded.
    #[must_use]
    pub fn names(&self, id: ModuleId) -> Option<&Names> {
        self.names.get(&id)
    }

    /// Returns the syntax of a module. The standard library and the host are
    /// stored without syntax, so this parses their source again.
    #[must_use]
    pub fn syntax(&self, id: ModuleId) -> Cow<'_, Module> {
        let syntax = &self.module(id).syntax;
        if !syntax.items.is_empty() {
            return Cow::Borrowed(syntax);
        }
        crate::parse(self.source(id).text()).map_or(Cow::Borrowed(syntax), Cow::Owned)
    }

    #[must_use]
    pub fn declared(&self, id: ModuleId) -> Vec<Declared> {
        let written = Written {
            module: self.module(id),
            modules: &self.modules,
            syntax: &self.syntax(id),
            source: self.source(id).text(),
            symbols: &self.context.symbols,
        };
        written.declared()
    }

    /// Returns the module that declares a definition, a type or a constructor.
    /// Returns `None` for a method that a type has without a declaration.
    #[must_use]
    pub fn home(&self, name: Symbol) -> Option<ModuleId> {
        let symbols = &self.context.symbols;
        let (namespace, _) = symbols.text(name).split_once("$$")?;
        let mut modules = self.modules.iter();
        let home = modules.find(|module| symbols.text(module.namespace) == namespace)?;
        Some(home.id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packages::{Fetch, OpenFiles, PackageUrl, resolve_open};
    use crate::scratch::Scratch;
    use faun_diagnostics::commands::not_downloaded;
    use std::path::PathBuf;

    struct Offline;

    impl Fetch for Offline {
        fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic> {
            Err(not_downloaded(&url.written))
        }
    }

    struct Surveyor {
        survey: Survey,
        module: ModuleId,
        text: String,
    }

    impl Surveyor {
        fn of(text: &str) -> Self {
            Self::beside(&[], text)
        }

        fn beside(others: &[(&str, &str)], text: &str) -> Self {
            let files = Scratch::new("survey");
            for (name, text) in others {
                files.write(name, text);
            }
            let entry = files.write("lib.fn", text);
            let survey = survey(&entry, &crate::test_platform(), Packages::default()).unwrap();
            let mut modules = survey.modules().iter();
            let module = modules.find(|module| module.path == entry).unwrap().id;
            let text = text.to_owned();
            Self {
                survey,
                module,
                text,
            }
        }

        fn names(&self) -> &Names {
            self.survey.names(self.module).unwrap()
        }

        /// The type of the last expression written as `code`.
        fn ty(&self, code: &str) -> String {
            let typed = self.names().expressions.iter().rev();
            let typed = typed
                .clone()
                .find(|typed| typed.span.text(&self.text) == code);
            let ty = typed.unwrap_or_else(|| panic!("no `{code}`")).ty;
            self.survey.types.written(ty, &self.survey.context.symbols)
        }

        fn uses(&self, code: &str) -> Vec<Meaning> {
            let uses = self.names().uses.iter();
            uses.filter(|found| found.span.text(&self.text) == code)
                .map(|found| found.meaning)
                .collect()
        }
    }

    #[test]
    fn an_error_leaves_what_is_around_it_typed() {
        let surveyed = Surveyor::of(
            "bad : List(Str) -> Nat
bad(words) -> (
  count = words.size()
  wrong = count.missing(words)
  wronger = unknown(count)
  {a, b} = count
  mapped = words.map(|word| word.trim() + 1)
  shown = \"${count}\"
  count + shown.size()
)
",
        );
        assert_eq!(surveyed.ty("words"), "List(Str)");
        assert_eq!(surveyed.ty("word"), "Str");
        assert_eq!(surveyed.ty("count"), "Nat");
        assert_eq!(surveyed.ty("shown"), "Str");
    }

    #[test]
    fn an_open_file_is_read_in_place_of_the_saved_one() {
        let files = Scratch::new("open");
        let entry = files.write("lib.fn", "import other {two}\nfour = two + two\n");
        let other = files.write("other.fn", "not Faun");
        let open = OpenFiles::from_iter([(other, "export {two}\ntwo : Nat\ntwo = 2\n".to_owned())]);
        let packages = resolve_open(&entry, &mut Offline, open).unwrap();
        crate::analyze_package(&entry, &crate::test_platform(), packages).unwrap();
    }

    #[test]
    fn a_name_s_next_value_is_another_local() {
        let surveyed = Surveyor::of("f(x) -> (\n  x = x + 1\n  x\n)\n");
        let [first, second, read, last] = surveyed.uses("x")[..] else {
            panic!("four uses: {:?}", surveyed.uses("x"));
        };
        assert_eq!(first, read);
        assert_eq!(second, last);
        assert_ne!(first, second);
    }

    #[test]
    fn a_constructor_can_be_imported_by_itself() {
        let shapes = "export {Shape.*}\nShape : [Square(Nat), Round(Nat)]\n";
        let surveyed = Surveyor::beside(
            &[("shapes.fn", shapes)],
            "import shapes {Shape, Square, Round: Disc}\nshape : Shape\nshape = Square(1)\nround : Shape\nround = Disc(2)\n",
        );
        let [imported, read] = surveyed.uses("Square")[..] else {
            panic!("two uses: {:?}", surveyed.uses("Square"));
        };
        assert!(matches!(imported, Meaning::Constructor(_)));
        assert_eq!(imported, read);
        assert_eq!(surveyed.uses("Round"), surveyed.uses("Disc")[..1]);
        assert_eq!(surveyed.uses("Disc").len(), 2);
    }

    #[test]
    fn a_tag_is_no_use_of_the_alias_with_its_name() {
        let surveyed = Surveyor::of(
            "Bad = [Bad(Nat)]\nbad : Nat -> Bad\nbad(at) -> Bad(at)\nalone : Bad\nalone = bad(0)\n",
        );
        let [declared, given, made] = surveyed.uses("Bad")[..] else {
            panic!("three uses: {:?}", surveyed.uses("Bad"));
        };
        assert!(matches!(declared, Meaning::Type(_)));
        assert_eq!(declared, given);
        assert_eq!(given, made);
    }

    #[test]
    fn an_import_means_what_its_module_exports() {
        let shapes = "export {Tile.*, Shape.*, Card.*}
Tile : Nat
Shape : [Square, Round]
Card : [Square, Heart]
";
        let surveyed = Surveyor::beside(
            &[("shapes.fn", shapes)],
            "import shapes {Tile, Square, Heart}\nHeart : [Small, Large]\ntile : Tile\ntile = Tile(1)\n",
        );
        let [imported, written, made] = surveyed.uses("Tile")[..] else {
            panic!("three uses: {:?}", surveyed.uses("Tile"));
        };
        assert!(matches!(imported, Meaning::Type(_)));
        assert_eq!(imported, written);
        assert!(matches!(made, Meaning::Constructor(_)));
        // Two types have a constructor with this name.
        assert_eq!(surveyed.uses("Square"), []);
        let [imported, declared] = surveyed.uses("Heart")[..] else {
            panic!("two uses: {:?}", surveyed.uses("Heart"));
        };
        assert!(matches!(imported, Meaning::Constructor(_)));
        assert!(matches!(declared, Meaning::Type(_)));
    }
}
