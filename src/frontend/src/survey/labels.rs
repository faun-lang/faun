//! Finds which names of record fields and tags in a package are the same label,
//! so that an editor can go between them or rename them all.
//!
//! Two names are the same label if the program's types make them so. If two
//! unrelated records both have an `x`, those are two labels.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::path::Path;

use super::{Checked, check_recorded};
use crate::ast::Span;
use crate::check;
use crate::context::Context;
use crate::modules::LoadedModule;
use crate::packages::Packages;
use crate::resolve::labels::{Labels, UNWRITTEN};
use crate::resolve::uses::Recording;
use crate::{Diagnostic, ModuleId, Platform, Source, Symbol};

/// The labels written in a package and in the modules it uses.
#[derive(Debug)]
pub struct LabelSurvey {
    pub labels: Vec<Label>,
    /// False if an error may hide that two labels are the same.
    pub is_certain: bool,
    context: Context,
    modules: Vec<LoadedModule>,
}

/// A record field or a tag, with every place that writes it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Label {
    /// Sorted by module, then by span.
    pub places: Vec<Place>,
    /// Whether the checked standard library has this label too. Its places
    /// there aren't known.
    pub is_library: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place {
    pub module: ModuleId,
    pub span: Span,
}

impl LabelSurvey {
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
}

/// Finds the labels of the package at `source`. This checks the package again,
/// because the types of other surveys don't identify labels.
///
/// # Errors
/// Reports what keeps the package's modules from loading.
pub fn survey_labels(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<LabelSurvey, Diagnostic> {
    let recording = Recording {
        is_labelled: true,
        ..Recording::default()
    };
    let Checked {
        context,
        types,
        modules,
        recorders,
        ..
    } = check_recorded(source, platform, packages, recording)?;
    let mut joined = Joined {
        unwritten: context.symbols.find(UNWRITTEN),
        ..Joined::default()
    };
    for &(left, right) in types.merged_labels() {
        joined.join(left, right);
    }
    let first = modules.len() - recorders.len();
    let mut labels: HashMap<Symbol, Label> = HashMap::default();
    for (module, recorder) in modules[first..].iter().zip(&recorders) {
        for (&span, written) in recorder.labels.iter().flat_map(|labels| &labels.places) {
            let one = joined.first(written.identity);
            let label = labels.entry(one).or_default();
            label.is_library |= joined.library.contains(&one);
            let module = module.id;
            label.places.push(Place { module, span });
        }
    }
    let mut labels: Vec<_> = labels.into_values().collect();
    for label in &mut labels {
        label.places.sort_unstable();
    }
    labels.sort_unstable_by(|a, b| a.places.cmp(&b.places));
    Ok(LabelSurvey {
        labels,
        is_certain: types.has_all_labels(),
        context,
        modules,
    })
}

pub(super) fn written<'a>(labels: impl Iterator<Item = &'a Labels>) -> check::Labels {
    let mut identities = Vec::new();
    let mut sites = HashMap::default();
    for labels in labels {
        identities.extend(labels.places.values().map(|label| label.identity));
        sites.extend(&labels.sites);
    }
    check::Labels::new(identities, sites)
}

/// Disjoint sets of identities. One member of each set represents it.
#[derive(Default)]
struct Joined {
    next: HashMap<Symbol, Symbol>,
    /// The identity shared by all labels of the checked library. A label that
    /// meets it is marked as the library's and isn't joined with it, because
    /// that would join all such labels with each other.
    unwritten: Option<Symbol>,
    library: HashSet<Symbol>,
}

impl Joined {
    fn first(&mut self, identity: Symbol) -> Symbol {
        let mut first = identity;
        while let Some(&next) = self.next.get(&first) {
            first = next;
        }
        if first != identity {
            self.next.insert(identity, first);
        }
        first
    }

    fn join(&mut self, left: Symbol, right: Symbol) {
        let (left, right) = (self.first(left), self.first(right));
        if Some(left) == self.unwritten || Some(right) == self.unwritten {
            self.library.extend([left, right]);
        } else if left != right {
            self.next.insert(left, right);
            if self.library.contains(&left) {
                self.library.insert(right);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    struct Written {
        survey: LabelSurvey,
        module: ModuleId,
        text: String,
    }

    impl Written {
        fn of(text: &str) -> Self {
            let files = Scratch::new("labels");
            let entry = files.write("lib.fn", text);
            let survey = survey_labels(&entry, &crate::test_platform(), Packages::default());
            let survey = survey.unwrap();
            let mut modules = survey.modules().iter();
            let module = modules.find(|module| module.path == entry).unwrap().id;
            Self {
                survey,
                module,
                text: text.to_owned(),
            }
        }

        /// Returns the labels spelled `name`, each as the lines that write it.
        /// The program must have no errors.
        fn lines(&self, name: &str) -> Vec<Vec<usize>> {
            assert!(self.survey.is_certain, "an error hides a label");
            let line = |place: &Place| {
                let start = usize::try_from(place.span.start).unwrap();
                self.text[..start].lines().count().max(1)
            };
            (self.labels(name))
                .map(|label| label.places.iter().map(line).collect())
                .collect()
        }

        fn labels(&self, name: &str) -> impl Iterator<Item = &Label> {
            self.survey.labels.iter().filter(move |label| {
                let mut places = label.places.iter();
                places
                    .any(|place| place.module == self.module && place.span.text(&self.text) == name)
            })
        }
    }

    #[test]
    fn records_that_never_meet_have_their_own_fields() {
        let written = Written::of(
            "Point = {x: Nat, y: Nat}
Size = {x: Nat}
moved : Point -> Point
moved(point) -> {x: point.x + 1, *point}
grown : Size -> Size
grown({x}) -> {x: x + 1}
",
        );
        assert_eq!(written.lines("x"), [vec![1, 4, 4], vec![2, 6, 6]]);
        assert_eq!(written.lines("y"), [[1]]);
    }

    #[test]
    fn a_field_is_followed_through_every_way_to_write_it() {
        let written = Written::of(
            "Turtle : {at: {x: Nat, y: Nat}, name: Str}
renamed : Turtle -> Turtle
renamed(turtle) -> Turtle({name: \"a\", *turtle})
moved : Turtle -> Turtle
moved(turtle) -> Turtle({at.x: 1, at.y: turtle.at.y, *turtle})
at : Turtle -> Nat
at(Turtle({at: {x, *}, *})) -> x
start : Turtle
start = Turtle({at: {x: 0, y: 0}, name: \"b\"})
pushed : Turtle -> Turtle
pushed(turtle) -> Turtle({at.x: .add(1), at.y: .add(1), *turtle})
",
        );
        assert_eq!(written.lines("at"), [[1, 5, 5, 5, 7, 9, 11, 11]]);
        assert_eq!(written.lines("x"), [[1, 5, 7, 9, 11]]);
        assert_eq!(written.lines("y"), [[1, 5, 5, 9, 11]]);
        assert_eq!(written.lines("name"), [[1, 3, 9]]);
    }

    #[test]
    fn what_a_program_makes_one_type_has_one_label() {
        let written = Written::of(
            "first : {x: a, *} -> a
first(record) -> record.x
second(record) -> record.y
firsts : Nat
firsts = first({x: 1, z: 2}) + first({x: 2})
seconds = second({y: 1, z: 2}) + second({y: 2})
chosen(is_left) -> if is_left then {w: 1} else {w: 2}
same : Bool
same = {v: 1} == {v: 2}
",
        );
        assert_eq!(written.lines("x"), [[1, 2, 5, 5]]);
        assert_eq!(written.lines("y"), [[3, 6, 6]]);
        assert_eq!(written.lines("z"), [[5], [6]]);
        assert_eq!(written.lines("w"), [[7, 7]]);
        assert_eq!(written.lines("v"), [[9, 9]]);
    }

    #[test]
    fn a_tag_is_followed_as_a_field_is() {
        let written = Written::of(
            "Problem = [Unbalanced, At(Nat)]
other : [Unbalanced] -> Nat
other(Unbalanced) -> 0
shown : Problem -> Nat
shown(problem) -> problem is (
  Unbalanced then 0
  At(n) then n
)
all : List(Nat) -> List(Problem)
all(places) -> [Unbalanced, *places.map(At)]
wider : Problem -> [Unbalanced, At(Nat), Worse]
wider(problem) -> problem
",
        );
        assert_eq!(
            written.lines("Unbalanced"),
            [vec![1, 6, 10, 11], vec![2, 3]]
        );
        assert_eq!(written.lines("At"), [[1, 7, 10, 11]]);
        assert_eq!(written.lines("Worse"), [[11]]);
    }

    #[test]
    fn a_builders_fields_are_the_records() {
        let written = Written::of(
            "Pair = {left: Nat, right: Nat, last: Nat}
pair : (Result(Nat, e), Result(Nat, e)) -> Result(Pair, e)
pair(a, b) -> Result.map2.{left: a, right: b, last: a}
",
        );
        for name in ["left", "right", "last"] {
            assert_eq!(written.lines(name), [[1, 3]]);
        }
    }

    #[test]
    fn a_label_that_the_checked_library_has_too_is_marked() {
        let written = Written::of(
            "read : List(U8) -> Result(Str, [NotUtf8])
read(bytes) -> Str.from_utf8(bytes)
own : [Mine] -> Nat
own(Mine) -> 0
",
        );
        let is_library = |name| {
            let labels = written.labels(name).map(|label| label.is_library);
            labels.collect::<Vec<_>>()
        };
        assert_eq!(is_library("NotUtf8"), [true]);
        assert_eq!(is_library("Mine"), [false]);
    }

    #[test]
    fn an_error_leaves_labels_uncertain() {
        let written = Written::of("f : {x: Nat} -> Nat\nf(it) -> it.x + it.missing\n");
        assert!(!written.survey.is_certain);
        assert_eq!(written.labels("x").count(), 1);
    }
}
