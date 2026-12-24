//! Where source wrote what a program computes.
//!
//! A place names the definition an expression came from, the text of the
//! expression, and the call its definition was inlined at, so that what a
//! library function does is still known to be done for its caller. Reports
//! and debuggers read places. No pass decides anything by one, and a program
//! lowered without them has none.

use std::cell::RefCell;
use std::hash::Hash;
use std::rc::Rc;

use rustc_hash::FxHashMap as HashMap;

use crate::index::Pool;

crate::index::index!(pub DefinitionId, PlaceId, FileId);

/// A definition as source wrote it, whatever copies of it a program holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Written {
    /// As its callers spell it: `total`, or `List.fold` for a method.
    pub name: Box<str>,
    pub at: Text,
    /// Whether the package being compiled has it, rather than a dependency
    /// or the standard library.
    pub in_package: bool,
    /// Its type, as its signature writes it.
    pub signature: Box<str>,
    pub parameters: Box<[WrittenParameter]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WrittenParameter {
    /// The name it is given, where it is given only a name.
    pub name: Option<Box<str>>,
    /// As the signature writes it.
    pub ty: Box<str>,
}

/// Bytes of a file, from `start` up to `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TextSpan {
    pub start: u32,
    pub end: u32,
}

/// The text of an expression or a definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Text {
    pub file: FileId,
    pub span: TextSpan,
    /// The line it starts on, from one, which a debugger steps by.
    pub line: u32,
    /// Where what it does is named: the start, or for `list.append(x)` the
    /// `append`.
    pub word: Position,
}

/// Lines and columns count from one, and columns count characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Position {
    pub offset: u32,
    pub line: u32,
    pub column: u32,
}

/// One definition's part in where something was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    pub definition: DefinitionId,
    /// None for what no expression of the definition is known to have
    /// written, only the definition.
    pub text: Option<Text>,
}

/// A type as source declares it, with the arguments a program gives it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrittenType {
    /// As the program names it: `List<U8>`.
    pub name: Box<str>,
    pub at: Text,
    pub in_package: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub frame: Frame,
    /// The call that the frame's definition was inlined at.
    pub within: Option<PlaceId>,
}

/// The line a debugger shows. Lines count from one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SourceLine {
    pub file: FileId,
    pub line: u32,
}

/// Every place of a program and of the programs made from it, which share
/// one table that only grows.
#[derive(Clone, Debug, Default)]
pub struct Places(Rc<RefCell<Table>>);

#[derive(Debug, Default)]
struct Table {
    files: Interned<FileId, Rc<str>>,
    texts: HashMap<FileId, Rc<str>>,
    definitions: Interned<DefinitionId, Written>,
    types: Vec<WrittenType>,
    places: Interned<PlaceId, Place>,
    joined: HashMap<(PlaceId, PlaceId), PlaceId>,
}

impl Places {
    /// The file at `path`, as the frontend read it.
    #[must_use]
    pub fn file(&self, path: &str) -> FileId {
        self.0.borrow_mut().files.intern(path.into())
    }

    #[must_use]
    pub fn path(&self, file: FileId) -> Rc<str> {
        self.0.borrow().files.get(file).clone()
    }

    /// Keep what the file has, for a report to quote.
    pub fn note_source(&self, file: FileId, source: &str) {
        self.0.borrow_mut().texts.insert(file, source.into());
    }

    /// What `file` has, if the frontend kept it.
    #[must_use]
    pub fn source(&self, file: FileId) -> Option<Rc<str>> {
        self.0.borrow().texts.get(&file).cloned()
    }

    #[must_use]
    pub fn define(&self, written: Written) -> DefinitionId {
        self.0.borrow_mut().definitions.intern(written)
    }

    #[must_use]
    pub fn definition(&self, id: DefinitionId) -> Written {
        self.0.borrow().definitions.get(id).clone()
    }

    /// Every definition, in the order the frontend named them.
    #[must_use]
    pub fn definitions(&self) -> Vec<DefinitionId> {
        self.0.borrow().definitions.all.ids().collect()
    }

    pub fn declare_type(&self, written: WrittenType) {
        self.0.borrow_mut().types.push(written);
    }

    #[must_use]
    pub fn types(&self) -> Vec<WrittenType> {
        self.0.borrow().types.clone()
    }

    #[must_use]
    pub fn at(&self, definition: DefinitionId, text: Option<Text>) -> PlaceId {
        let frame = Frame { definition, text };
        let place = Place {
            frame,
            within: None,
        };
        self.0.borrow_mut().places.intern(place)
    }

    /// The definition that `place` is in, with nothing more known.
    #[must_use]
    pub fn somewhere(&self, place: PlaceId) -> PlaceId {
        self.at(self.innermost(place).definition, None)
    }

    /// The frame of the expression itself.
    #[must_use]
    pub fn innermost(&self, place: PlaceId) -> Frame {
        self.0.borrow().places.get(place).frame
    }

    /// A place and those it was inlined at, from the expression itself
    /// outward. No definition has a frame in two of them.
    #[must_use]
    pub fn outward(&self, id: PlaceId) -> Vec<Place> {
        self.0.borrow().outward(id)
    }

    /// The line of the innermost expression known.
    #[must_use]
    pub fn line(&self, id: PlaceId) -> Option<SourceLine> {
        let table = self.0.borrow();
        let mut next = Some(id);
        while let Some(id) = next {
            let place = table.places.get(id);
            if let Some(text) = place.frame.text {
                return Some(SourceLine {
                    file: text.file,
                    line: text.line,
                });
            }
            next = place.within;
        }
        None
    }

    /// A line as a report shows it, its file without the directory:
    /// `main.fn:3`.
    #[must_use]
    pub fn shown(&self, at: SourceLine) -> String {
        let path = self.path(at.file);
        let file = path.rsplit('/').next().unwrap_or(&path);
        format!("{file}:{}", at.line)
    }

    /// Where `inner` is, written while writing what is at `outer`.
    ///
    /// An expression of a definition that `outer` is not in was inlined
    /// there, and one of a definition `outer` is in is beside it. A
    /// definition inlined into itself is in the chain once, so no chain is
    /// longer than the program has definitions.
    #[must_use]
    pub fn join(&self, inner: Option<PlaceId>, outer: Option<PlaceId>) -> Option<PlaceId> {
        let (Some(inner), Some(outer)) = (inner, outer) else {
            return inner.or(outer);
        };
        if inner == outer {
            return Some(outer);
        }
        let mut table = self.0.borrow_mut();
        if let Some(&joined) = table.joined.get(&(inner, outer)) {
            return Some(joined);
        }
        let joined = table.join(inner, outer);
        table.joined.insert((inner, outer), joined);
        Some(joined)
    }
}

impl Table {
    fn outward(&self, id: PlaceId) -> Vec<Place> {
        let mut found = Vec::new();
        let mut next = Some(id);
        while let Some(id) = next {
            let place = *self.places.get(id);
            found.push(place);
            next = place.within;
        }
        found
    }

    fn join(&mut self, inner: PlaceId, outer: PlaceId) -> PlaceId {
        let mut joined = Some(outer);
        for Place { frame, .. } in self.outward(inner).into_iter().rev() {
            joined = Some(self.enter(frame, joined));
        }
        joined.expect("a place has a frame")
    }

    /// `frame` within the calls that `around` is within, or within `around`
    /// itself where the frame's definition has no part in it.
    fn enter(&mut self, frame: Frame, around: Option<PlaceId>) -> PlaceId {
        let mut within = around;
        let mut next = around;
        while let Some(id) = next {
            let place = *self.places.get(id);
            if place.frame.definition == frame.definition {
                if let (None, Some(around)) = (frame.text, around) {
                    return around;
                }
                within = place.within;
                break;
            }
            next = place.within;
        }
        self.places.intern(Place { frame, within })
    }
}

/// Equal values have one identity.
#[derive(Debug)]
struct Interned<Id, T> {
    all: Pool<Id, T>,
    known: HashMap<T, Id>,
}

impl<Id, T> Default for Interned<Id, T> {
    fn default() -> Self {
        Self {
            all: Pool::default(),
            known: HashMap::default(),
        }
    }
}

impl<Id: crate::index::Id, T: Clone + Eq + Hash> Interned<Id, T> {
    fn intern(&mut self, value: T) -> Id {
        if let Some(&id) = self.known.get(&value) {
            return id;
        }
        let id = self.all.push(value.clone());
        self.known.insert(value, id);
        id
    }

    fn get(&self, id: Id) -> &T {
        &self.all[id]
    }
}

impl Places {
    /// The start of `line` of the file at `path`, in a definition named for
    /// the file, for a program that no frontend wrote.
    #[must_use]
    pub fn on_line(&self, path: &str, line: u32) -> PlaceId {
        let at = |line| Text {
            file: self.file(path),
            span: TextSpan { start: 0, end: 0 },
            line,
            word: Position {
                offset: 0,
                line,
                column: 1,
            },
        };
        let definition = self.define(Written {
            name: path.into(),
            at: at(1),
            in_package: true,
            signature: Box::default(),
            parameters: Box::default(),
        });
        self.at(definition, Some(at(line)))
    }
}

#[cfg(test)]
mod tests {
    use super::{Place, PlaceId, Places, Position, Text, TextSpan, Written};

    struct Source {
        places: Places,
    }

    impl Source {
        fn definition(&self, name: &str) -> super::DefinitionId {
            self.places.define(Written {
                name: name.into(),
                at: self.text(1),
                in_package: true,
                signature: Box::default(),
                parameters: Box::default(),
            })
        }

        fn text(&self, line: u32) -> Text {
            Text {
                file: self.places.file("main.fn"),
                span: TextSpan {
                    start: line,
                    end: line + 1,
                },
                line,
                word: Position {
                    offset: line,
                    line,
                    column: 1,
                },
            }
        }

        fn at(&self, name: &str, line: u32) -> PlaceId {
            let text = self.text(line);
            self.places.at(self.definition(name), Some(text))
        }

        fn somewhere(&self, name: &str) -> PlaceId {
            self.places.at(self.definition(name), None)
        }

        fn join(&self, inner: PlaceId, outer: PlaceId) -> PlaceId {
            self.places.join(Some(inner), Some(outer)).unwrap()
        }

        fn read(&self, id: PlaceId) -> String {
            let frames = self
                .places
                .outward(id)
                .into_iter()
                .map(|Place { frame, .. }| {
                    let name = self.places.definition(frame.definition).name;
                    frame
                        .text
                        .map_or_else(|| name.to_string(), |text| format!("{name}:{}", text.line))
                });
            frames.collect::<Vec<_>>().join(" < ")
        }
    }

    fn source() -> Source {
        Source {
            places: Places::default(),
        }
    }

    #[test]
    fn an_inlined_expression_is_within_the_call_and_beside_its_own_definition() {
        let source = source();
        let call = source.at("main", 9);
        let body = source.join(source.at("helper", 3), call);
        assert_eq!(source.read(body), "helper:3 < main:9");
        let nested = source.join(source.at("helper", 4), body);
        assert_eq!(source.read(nested), "helper:4 < main:9");
        let beside = source.join(source.at("main", 10), nested);
        assert_eq!(source.read(beside), "main:10");
        let deeper = source.join(source.at("list", 7), nested);
        assert_eq!(source.read(deeper), "list:7 < helper:4 < main:9");
        assert_eq!(source.join(deeper, call), deeper);
    }

    #[test]
    fn a_definition_inlined_into_itself_is_in_a_chain_once() {
        let source = source();
        let mut place = source.at("even", 1);
        for _ in 0..5 {
            place = source.join(source.at("odd", 2), place);
            place = source.join(source.at("even", 1), place);
        }
        assert_eq!(source.read(place), "even:1");
    }

    #[test]
    fn what_only_its_definition_is_known_of_keeps_the_nearest_expression() {
        let source = source();
        let call = source.at("main", 9);
        let inlined = source.join(source.somewhere("helper"), call);
        assert_eq!(source.read(inlined), "helper < main:9");
        assert_eq!(source.places.line(inlined).unwrap().line, 9);
        let helper = source.join(source.at("helper", 3), call);
        assert_eq!(source.join(source.somewhere("helper"), helper), helper);
        assert_eq!(source.places.line(source.somewhere("main")), None);
    }
}
