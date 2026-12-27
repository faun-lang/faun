//! Source locations for the expressions of a program.
//!
//! A place contains the definition that an expression came from and the
//! location of its text. If the definition was inlined, the place also refers
//! to the call. The work of a library function can then be attributed to its
//! caller. Reports and debuggers use places. They never affect a pass, and a
//! program can be lowered without them.

use std::cell::RefCell;
use std::hash::Hash;
use std::rc::Rc;

use rustc_hash::FxHashMap as HashMap;

use crate::index::Pool;

crate::index::index!(pub DefinitionId, PlaceId, FileId);

/// A definition as written in the source. A program can contain several copies
/// of it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Written {
    /// The name that callers use, such as `total`, or `List.fold` for a method.
    pub name: Box<str>,
    pub at: Text,
    /// Whether the definition is in the package being compiled, as opposed to a
    /// dependency or the standard library.
    pub in_package: bool,
    /// The type, as written in the signature if there is one.
    pub signature: Box<str>,
    pub parameters: Box<[WrittenParameter]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WrittenParameter {
    /// The parameter's name, or `None` if it isn't written as a plain name.
    pub name: Option<Box<str>>,
    /// The type, as written in the signature if there is one.
    pub ty: Box<str>,
}

/// A range of bytes in a file. `end` is exclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TextSpan {
    pub start: u32,
    pub end: u32,
}

/// The location of an expression or a definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Text {
    pub file: FileId,
    pub span: TextSpan,
    /// The line of the first byte, counted from one. Debuggers step by this
    /// line.
    pub line: u32,
    /// The position of the name of the operation. For `list.append(x)` this is
    /// `append`. If there is no such name, it is the start.
    pub word: Position,
}

/// Lines and columns count from one, and columns count characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Position {
    pub offset: u32,
    pub line: u32,
    pub column: u32,
}

/// The part of a place that belongs to one definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    pub definition: DefinitionId,
    /// `None` if only the definition is known, and not the expression in it.
    pub text: Option<Text>,
}

/// A type as declared in the source, with its type arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrittenType {
    /// The name with its arguments, such as `List<U8>`.
    pub name: Box<str>,
    pub at: Text,
    pub in_package: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub frame: Frame,
    /// The call that the definition was inlined at.
    pub within: Option<PlaceId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SourceLine {
    pub file: FileId,
    pub line: u32,
}

/// The places of a program. Programs made from it share the same table, and
/// entries are never removed.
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
    /// Returns the ID for `path`, which is the path that the frontend read.
    #[must_use]
    pub fn file(&self, path: &str) -> FileId {
        self.0.borrow_mut().files.intern(path.into())
    }

    #[must_use]
    pub fn path(&self, file: FileId) -> Rc<str> {
        self.0.borrow().files.get(file).clone()
    }

    /// Stores the text of a file for reports to quote.
    pub fn note_source(&self, file: FileId, source: &str) {
        self.0.borrow_mut().texts.insert(file, source.into());
    }

    /// Returns the text of `file`, if the frontend stored it.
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

    /// Returns every definition, in the order the frontend added them.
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

    /// Returns a place with the same definition as `place` but no expression.
    #[must_use]
    pub fn somewhere(&self, place: PlaceId) -> PlaceId {
        self.at(self.innermost(place).definition, None)
    }

    /// Returns the frame of the expression itself, without the calls it was
    /// inlined at.
    #[must_use]
    pub fn innermost(&self, place: PlaceId) -> Frame {
        self.0.borrow().places.get(place).frame
    }

    /// Returns `id` and the places it was inlined at, innermost first. Each
    /// definition occurs at most once.
    #[must_use]
    pub fn outward(&self, id: PlaceId) -> Vec<Place> {
        self.0.borrow().outward(id)
    }

    /// Returns the line of the innermost frame whose expression is known.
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

    /// Formats a line for a report without the file's directory, such as
    /// `main.fn:3`.
    #[must_use]
    pub fn shown(&self, at: SourceLine) -> String {
        let path = self.path(at.file);
        let file = path.rsplit('/').next().unwrap_or(&path);
        format!("{file}:{}", at.line)
    }

    /// Returns the place of an expression from `inner` that is copied into the
    /// code at `outer`.
    ///
    /// If the definition of `inner` isn't in `outer`, it was inlined there. If
    /// it is, the new place replaces that part of `outer`. A definition inlined
    /// into itself therefore occurs only once, and a chain is never longer than
    /// the number of definitions.
    #[must_use]
    pub fn join(&self, inner: Option<PlaceId>, outer: Option<PlaceId>) -> Option<PlaceId> {
        let (Some(inner), Some(outer)) = (inner, outer) else {
            return inner.or(outer);
        };
        if inner == outer {
            return Some(outer);
        }
        let mut table = self.0.borrow_mut();
        let first = *table.places.get(inner);
        if first.within.is_none() {
            let last = table.places.get(outer);
            if last.frame.definition == first.frame.definition {
                if first.frame.text.is_none() {
                    return Some(outer);
                }
                if last.within.is_none() {
                    return Some(inner);
                }
            }
        }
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
        let first = *self.places.get(inner);
        if first.within.is_none() {
            return self.enter(first.frame, Some(outer));
        }
        let mut joined = Some(outer);
        for Place { frame, .. } in self.outward(inner).into_iter().rev() {
            joined = Some(self.enter(frame, joined));
        }
        joined.expect("a place has a frame")
    }

    /// Adds `frame` inside `around`. If the frame's definition already occurs
    /// in `around`, the frame replaces it and everything inside it.
    ///
    /// A frame without an expression returns `around` unchanged in that case.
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

/// Values stored once each, so equal values have the same ID.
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
    /// Returns a place at the start of `line` in the file at `path`, for a
    /// program that no frontend wrote. The file's path is used as the
    /// definition's name.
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
