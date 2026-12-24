//! What a program does with memory, by the definitions its source has.
//!
//! For tools: `faun emit storage` prints it, and an editor can show it where
//! a name is hovered. The compiler makes several copies of a definition,
//! inlines some and drops others, so a definition gets the costliest that
//! any of them does with storage. What a library function does is told of the
//! expression that calls it.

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

/// Every definition and type of a program, those of its dependencies and of
/// the standard library included.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Memory {
    pub functions: Vec<Function>,
    pub types: Vec<Type>,
}

/// Where source has something.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The file, as the frontend read it. The standard library's are in
    /// `library/`.
    pub file: Rc<str>,
    /// Where it is named: the `append` of `list.append(x)`. Lines and
    /// columns count from one.
    pub line: u32,
    pub column: u32,
    /// The bytes of that name's start and of the whole expression.
    pub offset: u32,
    pub span: TextSpan,
}

/// A definition, whether or not a function of the program is still one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// As its callers spell it: `total`, or `List.fold` for a method.
    pub name: Box<str>,
    pub at: Place,
    /// Its type, as its signature writes it.
    pub signature: Box<str>,
    /// Whether the package being compiled has it.
    pub in_package: bool,
    /// How many functions of the compiled program are copies of it.
    pub copies: usize,
    pub tags: Vec<Tag>,
    pub parameters: Vec<Parameter>,
    pub result: Vec<Tag>,
    /// What in it uses storage, in the order written.
    pub operations: Vec<Operation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    /// The name source gives it, if only a name is written there.
    pub name: Option<Box<str>>,
    /// Its type, as the signature writes it.
    pub ty: Box<str>,
    /// None for a definition with no function of its own.
    pub tags: Vec<Tag>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation {
    /// None where a pass lost it, though not the definition it is in.
    pub at: Option<Place>,
    /// The first line of its text, from what it is named by: `append(x)`.
    /// In brackets, what it is where it is no expression.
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

/// Compiles the package whose root module is `source` for `target` and says
/// what it does with memory. A library is compiled as its expectations use
/// it.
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

/// [`of_package`], for what the frontend made of a program for a platform
/// with source locations.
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

/// The host's start and the runner of expectations, which no source wrote.
/// No name in source has a space.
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

/// A type as source applies it, which Barb writes `Stack<U8>`.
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

/// The first line of what `at` spans, from the word that names it, with an
/// ellipsis for the rest. An operator is quoted from its left operand.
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

/// Where a definition's body is in the compiled program: the function, by
/// its number, and the call it was inlined at there.
type Body = (usize, Option<PlaceId>);

#[derive(Default)]
struct Definition {
    /// What each does, with all that it calls.
    bodies: BTreeMap<Body, Use>,
    /// The functions that are copies of the whole of it, not of a lambda.
    copies: Vec<usize>,
    /// What each part of it does by itself.
    rows: BTreeMap<Part, Use>,
}

/// A part of a definition, in the order listed.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// What a definition that runs as a loop does once, before the loop.
    Entry,
    At(Place),
    /// A pass lost which.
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

/// Everything the compiled program does, by definition.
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

    /// Find the bodies in the function numbered `at`.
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

    /// Count `action` of the function numbered `at` as part of every
    /// definition it is in, and as what the innermost expression of the
    /// package does. A library definition has it by its own expression too.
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
        // Only the host calls `main!`, and no caller of the program's has it.
        let is_own = |&(_, within): &Body| within.is_none() || &*written.name == "main!";
        if !found.bodies.keys().any(is_own) {
            tags.push(Tag::Inlined);
        }
        tags
    }
}

impl Definition {
    /// What each part does that uses storage, for a definition at `whole`.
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

/// How each of `copies` returns its result.
fn returned(written: &Written, copies: &[&FunctionReport]) -> Vec<Tag> {
    let held = copies
        .iter()
        .filter_map(|copy| parts(copy.returned().iter().copied()));
    let mut tags = agreed(held);
    // Every result with storage is its caller's.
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

/// How the parameter numbered `at` is passed to each of `copies`.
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

/// The tags of a value held in these parts, unless it has none. The scalar
/// parts say nothing where another has storage.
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

/// The tags in all of `sets`, or `unknown` where they have none in common.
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
