//! Reports what a program does with memory, for each definition in its source.
//!
//! `faun emit storage` prints the report, and an editor can show it where the
//! pointer hovers over a name.
//!
//! The compiler makes several copies of some definitions, inlines some and
//! removes others. The report says what the costliest copy of each does with
//! storage. Storage that a library function uses is reported at the expression
//! that calls the function.

mod doubts;
mod tags;
mod uses;

use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

use barb::places::{
    DefinitionId, Frame, Place as Placed, PlaceId, Places, Text, TextSpan, Written, WrittenType,
};
use faun_diagnostics::Diagnostic;
use faun_frontend::packages::Packages;
use faun_frontend::{Package, Reporting, check_package_using, lower_tests_to_barb_using};
use faun_machine::ir::{Action, ActionKind, FunctionReport, Held, Kept, Report, StorageSite};
use faun_machine::targets::Target;

use doubts::Doubts;
pub use tags::{Tag, Tone};
use uses::{Storage, Use, Uses};

/// Every definition and type of a program, including those of its dependencies
/// and the standard library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Memory {
    pub functions: Vec<Function>,
    pub types: Vec<Type>,
}

/// A position in the source.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The path of the file, as the frontend read it. The standard library's
    /// files are in `library/`.
    pub file: Rc<str>,
    /// The position of the name, such as the `append` of `list.append(x)`.
    /// Lines and columns count from one.
    pub line: u32,
    pub column: u32,
    /// The byte at which the name starts. `span` covers the whole expression.
    pub offset: u32,
    pub span: TextSpan,
}

/// A definition in the source, even if the compiled program has no function for
/// it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// The name that callers write: `total`, or `List.fold` for a method.
    pub name: Box<str>,
    pub at: Place,
    /// The type that the signature gives it.
    pub signature: Box<str>,
    /// True if the package being compiled defines it, rather than a dependency.
    pub in_package: bool,
    /// The number of functions in the compiled program that are copies of it.
    pub copies: usize,
    pub tags: Vec<Tag>,
    pub parameters: Vec<Parameter>,
    pub result: Vec<Tag>,
    /// The operations in it that use storage, in source order.
    pub operations: Vec<Operation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    /// The name in the source, or `None` if the source has a pattern there.
    pub name: Option<Box<str>>,
    pub ty: Box<str>,
    /// Empty if the definition has no function of its own.
    pub tags: Vec<Tag>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation {
    /// `None` if a pass lost the place of the expression.
    pub at: Option<Place>,
    /// The first line of the expression, starting at the name: `append(x)`. An
    /// operation without an expression has a description in parentheses, such
    /// as `(on entry)`.
    pub text: Box<str>,
    pub tags: Vec<Tag>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    /// With its arguments: `Stack(U8)`.
    pub name: Box<str>,
    pub at: Place,
    pub in_package: bool,
    pub tags: Vec<Tag>,
}

/// Compiles the package whose root module is `source` for `target` and reports
/// what it does with memory.
///
/// A library has no `main!`, so the program that runs its expectations is
/// compiled instead.
///
/// # Errors
/// Reports a frontend error, or what the target cannot represent.
pub fn of_package(
    source: &Path,
    packages: Packages,
    target: &dyn Target,
) -> Result<Memory, Diagnostic> {
    let platform = crate::platform(target).with_source_locations();
    let checked = check_package_using(source, &platform, packages.clone())?;
    let barb = match checked.output {
        Package::Application(barb) => *barb,
        Package::Library => {
            let reporting = Reporting::Failures;
            lower_tests_to_barb_using(source, &platform, packages, None, reporting)?
                .output
                .barb
        }
    };
    of_program(barb, target)
}

/// Like [`of_package`], for a program that the frontend has already lowered.
/// Its platform must have source locations.
///
/// # Errors
/// Reports what the machine tier or the target cannot represent.
pub fn of_program(barb: barb::Program, target: &dyn Target) -> Result<Memory, Diagnostic> {
    let mut report = Report::default();
    crate::report(barb, target, &mut report)?;
    Ok(Memory::of(&report))
}

impl Memory {
    fn of(report: &Report) -> Self {
        let places = report.places();
        let found = Found::of(report);
        let mut functions: Vec<_> = places
            .definitions()
            .into_iter()
            .map(|id| (id, places.definition(id)))
            .filter(|(_, written)| !is_generated(written))
            .map(|(id, written)| found.function(id, &written))
            .collect();
        functions.sort_by(|a, b| a.at.cmp(&b.at));
        let written = places.types().into_iter();
        let mut types: Vec<_> = written.filter_map(|written| ty(report, &written)).collect();
        types.sort_by(|a, b| a.at.cmp(&b.at));
        Self { functions, types }
    }
}

/// Returns whether the compiler generated the definition, as it does the host's
/// start and the runner of expectations. The names of these contain a space,
/// which no name in source does.
fn is_generated(written: &Written) -> bool {
    written.name.contains(' ')
}

fn ty(report: &Report, written: &WrittenType) -> Option<Type> {
    let layout = report.layout(&written.name)?;
    let kept = match layout.kept {
        Kept::Value => Tag::ByValue,
        Kept::Cell => Tag::Cell,
        Kept::Buffer => Tag::SharedBuffer,
    };
    let mut tags = vec![kept];
    tags.extend(layout.bytes.map(Tag::Bytes));
    Some(Type {
        name: applied(&written.name),
        at: place(report.places(), &written.at),
        in_package: written.in_package,
        tags,
    })
}

/// Writes a type as source does. For example, Barb's `Stack<U8>` becomes
/// `Stack(U8)`.
fn applied(name: &str) -> Box<str> {
    let mut shown = String::with_capacity(name.len());
    for character in name.chars() {
        shown.push(match character {
            '<' => '(',
            '>' if !shown.ends_with('-') => ')',
            other => other,
        });
    }
    shown.into()
}

fn place(places: &Places, text: &Text) -> Place {
    Place {
        file: places.path(text.file),
        line: text.word.line,
        column: text.word.column,
        offset: text.word.offset,
        span: text.span,
    }
}

/// Returns the first line of the expression at `at`, starting at the word that
/// names it. An operator starts at its left operand instead. An ellipsis
/// replaces any further lines.
fn quoted(places: &Places, at: &Place) -> Box<str> {
    let index = |offset| usize::try_from(offset).expect("a file in memory");
    let source = places.source(places.file(&at.file)).unwrap_or_default();
    let text = |start| {
        source
            .get(index(start)..index(at.span.end))
            .unwrap_or_default()
    };
    let mut shown = text(at.offset);
    if !shown.starts_with(|first: char| first.is_alphabetic()) {
        shown = text(at.span.start);
    }
    match shown.split_once('\n') {
        Some((line, _)) => format!("{}...", line.trim_end()).into(),
        None => shown.into(),
    }
}

/// One place where a definition's code is in the compiled program. The number
/// is the index of a function. The call is where the definition was inlined in
/// that function, or `None` if it wasn't inlined.
type Body = (usize, Option<PlaceId>);

#[derive(Default)]
struct Definition {
    /// The use of storage by each body, including everything it calls.
    bodies: BTreeMap<Body, Use>,
    /// The functions compiled from the whole definition, without those compiled
    /// from a lambda inside it.
    copies: Vec<usize>,
    /// The use of storage by each part, without code of the package that it
    /// calls.
    rows: BTreeMap<Part, Use>,
}

/// A part of a definition. The report lists parts in this order.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// The work that a definition compiled to a loop does once, before the
    /// loop.
    Entry,
    At(Place),
    /// An expression whose place a pass lost.
    Unknown,
}

impl Part {
    fn of(places: &Places, frame: Frame, kind: ActionKind) -> Self {
        use StorageSite::{LoopCopy, LoopReserve};
        match (frame.text, kind) {
            (Some(text), _) => Self::At(place(places, &text)),
            (None, ActionKind::Site(LoopCopy | LoopReserve)) => Self::Entry,
            (None, _) => Self::Unknown,
        }
    }
}

/// The storage that the compiled program uses, by definition.
struct Found<'a> {
    report: &'a Report,
    uses: Uses,
    definitions: BTreeMap<DefinitionId, Definition>,
    doubts: Doubts,
}

impl<'a> Found<'a> {
    fn of(report: &'a Report) -> Self {
        let mut found = Self {
            report,
            uses: Uses::of(report),
            definitions: BTreeMap::new(),
            doubts: Doubts::default(),
        };
        for (at, function) in report.functions().iter().enumerate() {
            found.bodies(at, function);
            for action in function.actions() {
                found.act(at, action);
            }
            found.doubts.note(report, at, &found.uses);
        }
        found
    }

    fn definition(&mut self, id: DefinitionId) -> &mut Definition {
        self.definitions.entry(id).or_default()
    }

    /// Records each definition that has code in the function numbered `at`.
    fn bodies(&mut self, at: usize, function: &FunctionReport) {
        let places = self.report.places();
        if let Some(written) = function.written() {
            let frame = places.innermost(written);
            let definition = self.definition(frame.definition);
            definition.bodies.entry((at, None)).or_default();
            let whole = places.definition(frame.definition).at.span;
            if frame.text.is_some_and(|text| text.span == whole) {
                definition.copies.push(at);
            }
        }
        let acting = function.actions().filter_map(|action| action.at);
        for placed in function.places().chain(acting) {
            for place in places.outward(placed) {
                let body = (at, place.within);
                let definition = self.definition(place.frame.definition);
                definition.bodies.entry(body).or_default();
            }
        }
    }

    /// Adds `action`, in the function numbered `at`, to every definition that
    /// contains it. It also gets a row in the innermost of these that belongs
    /// to the package, and in any library definitions inlined inside that one.
    fn act(&mut self, at: usize, action: &Action) {
        let places = self.report.places();
        let mut is_inside = true;
        for place in action.at.map_or_else(Vec::new, |id| places.outward(id)) {
            let Placed { frame, within } = place;
            let used = self.uses.whole(action, |begun| {
                let around = begun.map_or_else(Vec::new, |begun| places.outward(begun));
                let mut around = around.into_iter();
                let is_of = |begun: Placed| begun.frame.definition == frame.definition;
                within.is_none() || around.any(|begun| begun.within == within && is_of(begun))
            });
            let by_itself = self.uses.outside(action, |begun| {
                begun.is_some_and(|begun| places.outward(begun).contains(&place))
            });
            let definition = self.definitions.entry(frame.definition).or_default();
            let body = definition.bodies.entry((at, within)).or_default();
            *body = body.and(used);
            if is_inside {
                let part = Part::of(places, frame, action.kind);
                let row = definition.rows.entry(part).or_default();
                *row = row.and(by_itself);
            }
            is_inside &= !places.definition(frame.definition).in_package;
        }
    }

    fn function(&self, id: DefinitionId, written: &Written) -> Function {
        let places = self.report.places();
        let nothing = Definition::default();
        let found = self.definitions.get(&id).unwrap_or(&nothing);
        let copies = || found.copies.iter().map(|&at| &self.report.functions()[at]);
        let parameters = written.parameters.iter().enumerate();
        Function {
            name: written.name.clone(),
            at: place(places, &written.at),
            signature: written.signature.clone(),
            in_package: written.in_package,
            copies: found.copies.len(),
            tags: self.tags(written, found),
            parameters: parameters
                .map(|(at, parameter)| Parameter {
                    name: parameter.name.clone(),
                    ty: parameter.ty.clone(),
                    tags: passed(copies(), at),
                })
                .collect(),
            result: returned(written, &copies().collect::<Vec<_>>()),
            operations: found.operations(places, &place(places, &written.at)),
        }
    }

    fn tags(&self, written: &Written, found: &Definition) -> Vec<Tag> {
        if found.bodies.is_empty() {
            return vec![Tag::NoCode];
        }
        let places = self.report.places();
        let used = found.bodies.values().copied();
        let used = used.fold(Use::default(), Use::and);
        let doubtful = found
            .bodies
            .keys()
            .map(|&body| self.doubts.of(places, body));
        let doubtful = doubtful.fold(Use::default(), Use::and);
        let mut tags = used.tags();
        if used.storage < Storage::New && used.storage < doubtful.storage {
            tags.retain(|tag| *tag == Tag::CallsHost);
            tags.insert(0, Tag::AllocationUnknown);
        }
        // Only the host calls `main!`, so no function in the source contains
        // its body.
        let is_own = |&(_, within): &Body| within.is_none() || &*written.name == "main!";
        if !found.bodies.keys().any(is_own) {
            tags.push(Tag::Inlined);
        }
        tags
    }
}

impl Definition {
    /// Returns the parts that use storage. `whole` is the place of the
    /// definition itself, which is shown for the work it does on entry.
    fn operations(&self, places: &Places, whole: &Place) -> Vec<Operation> {
        let rows = self.rows.iter();
        let rows = rows.filter(|(_, used)| used.storage != Storage::Nowhere);
        rows.map(|(part, used)| {
            let (at, text) = match part {
                Part::Entry => (Some(whole.clone()), "(on entry)".into()),
                Part::At(at) => (Some(at.clone()), quoted(places, at)),
                Part::Unknown => (None, "(line unknown)".into()),
            };
            Operation {
                at,
                text,
                tags: used.tags(),
            }
        })
        .collect()
    }
}

/// Returns the tags of the result. A tag must be true of every copy.
fn returned(written: &Written, copies: &[&FunctionReport]) -> Vec<Tag> {
    let held = copies
        .iter()
        .filter_map(|copy| parts(copy.returned().iter().copied()));
    let mut tags = agreed(held);
    // The caller always owns a result that has storage, so no tag says so.
    tags.retain(|tag| matches!(tag, Tag::ByValue | Tag::Unshared));
    for (at, parameter) in written.parameters.iter().enumerate() {
        let shares = !copies.is_empty()
            && copies
                .iter()
                .all(|copy| copy.returns_part_of().contains(&at));
        if let (true, Some(name)) = (shares, &parameter.name) {
            tags.push(Tag::Shares(name.clone()));
        }
    }
    tags.sort();
    tags
}

/// Returns the tags of the parameter numbered `at`. A tag must be true of every
/// copy.
fn passed<'a>(copies: impl Iterator<Item = &'a FunctionReport> + Clone, at: usize) -> Vec<Tag> {
    let taken = copies.clone().filter_map(|copy| {
        let passed = copy.passed().iter().filter(|part| part.parameter == at);
        parts(passed.map(|part| part.held))
    });
    let tags = agreed(taken);
    if tags.is_empty() && copies.count() > 0 {
        return vec![Tag::NotPassed];
    }
    tags
}

/// Returns the tags of a value that is passed as `parts`, or `None` if there
/// are no parts. If any part has storage, the parts without storage are
/// ignored.
fn parts(parts: impl Iterator<Item = Held>) -> Option<Vec<Tag>> {
    let (values, holds): (Vec<_>, Vec<_>) = parts.partition(|part| *part == Held::Value);
    if holds.is_empty() {
        return (!values.is_empty()).then(|| vec![Tag::ByValue]);
    }
    Some(agreed(holds.into_iter().map(|part| match part {
        Held::Value => vec![Tag::ByValue],
        Held::Borrowed => vec![Tag::Borrowed],
        Held::Owned { unshared: false } => vec![Tag::Owned],
        Held::Owned { unshared: true } => vec![Tag::Owned, Tag::Unshared],
    })))
}

/// Returns the tags that all of `sets` contain, or `unknown` if they have none
/// in common.
fn agreed(mut sets: impl Iterator<Item = Vec<Tag>>) -> Vec<Tag> {
    let Some(first) = sets.next() else {
        return Vec::new();
    };
    let common = sets.fold(first, |mut common, set| {
        common.retain(|tag| set.contains(tag));
        common
    });
    if common.is_empty() {
        vec![Tag::Unknown]
    } else {
        common
    }
}
