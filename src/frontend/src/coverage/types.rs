//! Divides the values of a type into the groups that patterns tell apart.
//!
//! The patterns `[]` and `[1, *_]` divide lists into the empty list and the
//! longer ones. The first element is a part of the longer ones, and the
//! search matches it next.
//!
//! A number or a string compiles to an equality test that can fail. A column
//! of them therefore always has values outside the groups, even where the
//! patterns match every value of the type: `0..255` does not cover `U8`.

use rustc_hash::FxHashMap as HashMap;

use super::numbers::{Numbers, Pieces, Spelling};
use super::pattern::{Pattern, match_everything};
use crate::blessed::PreludeIds;
use crate::check::{Environment, Ty, View};
use crate::context::Context;
use crate::declarations::Data;
use crate::{Symbol, Symbols};

/// The types that a program declares.
pub(super) struct Types<'a> {
    pub(super) data: &'a HashMap<Symbol, Data>,
    environment: &'a Environment,
    pub(super) prelude: &'a PreludeIds,
    pub(super) symbols: &'a Symbols,
}

/// The pattern of one row in one column.
#[derive(Clone, Debug)]
pub(super) enum Cell<'p> {
    Written(&'p Pattern),
    /// The field of a constructor that a numeral was matched against. `3`
    /// matched against `Succ(n)` leaves `2` for `n`.
    Numbers(Numbers),
}

impl<'p> Cell<'p> {
    pub(super) const WILD: Self = Self::Written(&Pattern::Wild);

    pub(super) const fn is_wild(&self) -> bool {
        matches!(self, Self::Written(Pattern::Wild))
    }

    const fn is_variant(&self) -> bool {
        matches!(self, Self::Written(Pattern::Variant(..)))
    }

    const fn numbers(&self) -> Option<&Numbers> {
        match self {
            Self::Numbers(numbers) | Self::Written(Pattern::Numbers(numbers)) => Some(numbers),
            Self::Written(_) => None,
        }
    }

    const fn pattern(&self) -> Option<&'p Pattern> {
        match self {
            Self::Written(pattern) => Some(pattern),
            Self::Numbers(_) => None,
        }
    }
}

/// The outermost part of a value.
#[derive(Clone, Debug)]
pub(super) enum Shape {
    /// A tag, or a constructor and how it spells numbers, if it does.
    Variant(Symbol, Option<Spelling>),
    Tuple,
    /// The names of the parts.
    Record(Vec<Symbol>),
    /// The parts are all the elements.
    List,
    /// The parts are this many elements at the start of the list, then the
    /// elements at its end.
    Open(usize),
}

/// Values of one shape, with the types of their parts.
#[derive(Clone, Debug)]
pub(super) struct Group {
    pub(super) shape: Shape,
    pub(super) parts: Vec<Ty>,
}

impl Group {
    /// Returns the pattern inside `pattern` for each part.
    fn inside<'p>(&self, pattern: &'p Pattern) -> Vec<Cell<'p>> {
        match (pattern, &self.shape) {
            (Pattern::Variant(_, parts) | Pattern::Tuple(parts) | Pattern::List(parts), _) => {
                parts.iter().map(Cell::Written).collect()
            }
            (Pattern::Record(fields), Shape::Record(names)) => names
                .iter()
                .map(|name| {
                    let field = fields.iter().find(|(found, _)| found == name);
                    field.map_or(Cell::WILD, |(_, field)| Cell::Written(field))
                })
                .collect(),
            (Pattern::Open(first, last), _) => {
                let between = self.parts.len() - first.len() - last.len();
                let first = first.iter().map(Cell::Written);
                first
                    .chain(std::iter::repeat_n(Cell::WILD, between))
                    .chain(last.iter().map(Cell::Written))
                    .collect()
            }
            _ => unreachable!("a pattern of this kind has no parts here"),
        }
    }

    /// Returns the pattern of this shape with `parts` inside it.
    pub(super) fn pattern(&self, mut parts: Vec<Pattern>) -> Pattern {
        match &self.shape {
            Shape::Variant(name, _) => Pattern::Variant(*name, parts),
            Shape::Tuple => Pattern::tuple(parts),
            Shape::Record(names) => Pattern::record(names.iter().copied().zip(parts).collect()),
            Shape::List => Pattern::List(parts),
            Shape::Open(first) => {
                let last = if match_everything(&parts[*first..]) {
                    Vec::new()
                } else {
                    parts.split_off(*first)
                };
                Pattern::Open(parts, last)
            }
        }
    }
}

/// The values of one column, divided into groups. Groups are numbered from
/// zero.
pub(super) enum Division<'p> {
    /// Every pattern is a wildcard.
    Undivided,
    Numbers(Pieces),
    Texts(HashMap<&'p [u8], usize>),
    /// The one shape of a tuple or a record.
    Whole(Group),
    /// The lists of each length from zero, then all the longer ones.
    Lengths(Vec<Group>),
    Variants {
        groups: Vec<Group>,
        index: HashMap<Symbol, usize>,
    },
}

/// The groups that a pattern can match.
pub(super) enum Place<'p> {
    Everywhere,
    /// These groups, each with the patterns for its parts.
    Groups(Vec<(usize, Vec<Cell<'p>>)>),
    /// The standard library matches the constructor of `U8` beside a numeral
    /// such as `5`, and nothing relates the two. The row then stops no value,
    /// so a second `5` is not reported.
    Unknown,
}

/// Values that an error lists as one case.
pub(super) struct Listed {
    pub(super) values: Group,
    /// Their group, or `None` if no pattern names them.
    pub(super) group: Option<usize>,
}

impl<'p> Division<'p> {
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Numbers(pieces) => pieces.len(),
            Self::Texts(index) => index.len(),
            _ => self.groups().len(),
        }
    }

    /// The types of the parts of a group's values.
    pub(super) fn parts(&self, group: usize) -> &[Ty] {
        self.groups().get(group).map_or(&[], |group| &group.parts)
    }

    /// The groups whose values have parts, or none for numbers and strings.
    fn groups(&self) -> &[Group] {
        match self {
            Self::Undivided | Self::Numbers(_) | Self::Texts(_) => &[],
            Self::Whole(group) => std::slice::from_ref(group),
            Self::Lengths(groups) | Self::Variants { groups, .. } => groups,
        }
    }

    /// Whether there are values outside the groups whatever the type is.
    pub(super) const fn always_has_others(&self) -> bool {
        matches!(self, Self::Undivided | Self::Numbers(_) | Self::Texts(_))
    }

    pub(super) const fn has_lengths(&self) -> bool {
        matches!(self, Self::Lengths(_))
    }

    pub(super) fn place(&self, cell: &Cell<'p>) -> Place<'p> {
        match cell {
            Cell::Numbers(numbers) | Cell::Written(Pattern::Numbers(numbers)) => {
                self.place_numbers(numbers)
            }
            Cell::Written(pattern) => self.place_pattern(pattern),
        }
    }

    fn place_numbers(&self, numbers: &Numbers) -> Place<'p> {
        if let Self::Numbers(pieces) = self {
            let pieces = pieces.within(numbers);
            return Place::Groups(pieces.map(|at| (at, Vec::new())).collect());
        }
        let mut matched = Vec::new();
        for (at, group) in self.groups().iter().enumerate() {
            let Shape::Variant(_, Some(spelling)) = group.shape else {
                return Place::Unknown;
            };
            if let Some(fields) = spelling.fields(numbers) {
                matched.push((at, fields.into_iter().map(Cell::Numbers).collect()));
            }
        }
        Place::Groups(matched)
    }

    fn place_pattern(&self, pattern: &'p Pattern) -> Place<'p> {
        let matched = match (self, pattern) {
            (_, Pattern::Wild) => return Place::Everywhere,
            (Self::Variants { .. }, Pattern::Text(_)) => return Place::Unknown,
            (Self::Texts(index), Pattern::Text(text)) => {
                return Place::Groups(vec![(index[text.as_slice()], Vec::new())]);
            }
            (Self::Variants { index, .. }, Pattern::Variant(name, _)) => {
                index[name]..index[name] + 1
            }
            (Self::Whole(_), _) => 0..1,
            (Self::Lengths(_), Pattern::List(elements)) => elements.len()..elements.len() + 1,
            (Self::Lengths(groups), Pattern::Open(first, last)) => {
                first.len() + last.len()..groups.len()
            }
            _ => unreachable!("checking matched each pattern to its type"),
        };
        let groups = &self.groups()[matched.clone()];
        let inside = groups.iter().map(|group| group.inside(pattern));
        Place::Groups(matched.zip(inside).collect())
    }
}

impl<'a> Types<'a> {
    pub(super) const fn new(
        data: &'a HashMap<Symbol, Data>,
        environment: &'a Environment,
        cx: &'a Context,
    ) -> Self {
        Self {
            data,
            environment,
            prelude: &cx.prelude,
            symbols: &cx.symbols,
        }
    }

    pub(super) fn divide<'p>(&self, column: Ty, cells: &[Cell<'p>]) -> Division<'p> {
        if cells.iter().any(Cell::is_variant) {
            return self.by_variant(column, cells);
        }
        let Some(cell) = cells.iter().find(|cell| !cell.is_wild()) else {
            return Division::Undivided;
        };
        match (cell.pattern(), column.view()) {
            (None | Some(Pattern::Numbers(_)), _) => {
                Division::Numbers(Pieces::cut_by(cells.iter().filter_map(Cell::numbers)))
            }
            (Some(Pattern::Text(_)), _) => by_text(cells),
            (_, View::Tuple(members)) => Division::Whole(Group {
                shape: Shape::Tuple,
                parts: members.to_vec(),
            }),
            (_, View::Record(fields, _)) => Division::Whole(self.record(fields)),
            (_, View::Named(_, &[element])) => {
                Division::Lengths(lengths(element, cells.iter().filter_map(Cell::pattern)))
            }
            _ => unreachable!("checking matched each pattern to its type"),
        }
    }

    fn by_variant<'p>(&self, column: Ty, cells: &[Cell<'p>]) -> Division<'p> {
        let mut names: Vec<_> = cells
            .iter()
            .filter_map(|cell| match cell.pattern()? {
                Pattern::Variant(name, _) => Some(*name),
                _ => None,
            })
            .collect();
        if names.iter().any(|name| self.spelling(*name).is_some()) {
            // Another row can have a numeral, which can match any of them.
            names = self.variant_names(column);
        }
        let mut index = HashMap::default();
        let mut groups = Vec::new();
        for name in names {
            index.entry(name).or_insert_with(|| {
                groups.push(self.variant(column, name));
                groups.len() - 1
            });
        }
        Division::Variants { groups, index }
    }

    fn record(&self, fields: &[(Symbol, Ty)]) -> Group {
        let mut fields = fields.to_vec();
        self.symbols.sort_named(&mut fields);
        let (names, parts) = fields.into_iter().unzip();
        Group {
            shape: Shape::Record(names),
            parts,
        }
    }

    /// Whether some values of `column` are outside the groups. A variant counts
    /// even if a field of it has no values.
    pub(super) fn has_others(&self, column: Ty, division: &Division<'_>) -> bool {
        if let Division::Variants { groups, .. } = division {
            return is_open(column) || self.variant_names(column).len() > groups.len();
        }
        division.always_has_others()
    }

    /// Returns the values of a column in the order that an error lists them.
    /// Every variant of the type is listed, including those in no group.
    pub(super) fn listed(&self, column: Ty, division: &Division<'_>) -> Vec<Listed> {
        let Division::Variants { index, .. } = division else {
            let listed = division.groups().iter().cloned().enumerate();
            return listed
                .map(|(at, values)| Listed {
                    values,
                    group: Some(at),
                })
                .collect();
        };
        let mut names = self.variant_names(column);
        if matches!(column.view(), View::Variants(..)) {
            names.sort_by(|a, b| self.symbols.order(*a, *b));
        }
        names
            .into_iter()
            .map(|name| Listed {
                values: self.variant(column, name),
                group: index.get(&name).copied(),
            })
            .collect()
    }

    fn variant_names(&self, column: Ty) -> Vec<Symbol> {
        match column.view() {
            View::Named(name, _) => {
                let data = &self.data[&name];
                let constructors = data.constructors.iter().map(|declared| declared.name);
                let wrapper = data.wrapper.as_ref().map(|wrapper| wrapper.constructor);
                constructors.chain(wrapper).collect()
            }
            View::Variants(tags, _) => tags.iter().map(|(label, _)| *label).collect(),
            _ => Vec::new(),
        }
    }

    fn variant(&self, column: Ty, name: Symbol) -> Group {
        let parts = match column.view() {
            View::Named(_, arguments) => self.environment.field_types(name, arguments),
            View::Variants(tags, _) => {
                let tag = tags.iter().find(|(label, _)| *label == name);
                tag.expect("a row holds each tag matched").1.to_vec()
            }
            _ => unreachable!("only a declared type or a row has variants"),
        };
        Group {
            shape: Shape::Variant(name, self.spelling(name)),
            parts,
        }
    }

    pub(super) fn has_values(&self, ty: Ty) -> bool {
        self.all_have_values(&[ty])
    }

    pub(super) fn all_have_values(&self, types: &[Ty]) -> bool {
        let mut tested = HashMap::default();
        types
            .iter()
            .all(|ty| self.has_values_within(*ty, &mut tested))
    }

    /// `tested` maps a type to true if it has values, and to false while its
    /// parts are being tested. A type that contains itself has values only if it
    /// has one without a second value of the type inside.
    fn has_values_within(&self, ty: Ty, tested: &mut HashMap<Ty, bool>) -> bool {
        if let Some(has_values) = tested.get(&ty) {
            return *has_values;
        }
        tested.insert(ty, false);
        let mut all = |parts: &[Ty]| {
            let mut parts = parts.iter();
            parts.all(|part| self.has_values_within(*part, tested))
        };
        let has_values = match ty.view() {
            View::Var(_) | View::Rigid(_) | View::Function(..) | View::Variants(_, Some(_)) => true,
            View::Named(name, _) if self.data[&name].is_opaque() => true,
            View::Named(..) | View::Variants(_, None) => {
                let mut names = self.variant_names(ty).into_iter();
                names.any(|name| all(&self.variant(ty, name).parts))
            }
            View::Record(fields, _) => fields.iter().all(|(_, field)| all(&[*field])),
            View::Tuple(members) => all(members),
        };
        if has_values {
            tested.insert(ty, true);
        } else {
            tested.remove(&ty);
        }
        has_values
    }

    /// Returns which constructor of `Nat` or `Int` this is, if it is one.
    pub(super) fn spelling(&self, constructor: Symbol) -> Option<Spelling> {
        let prelude = self.prelude;
        let spellings = [
            (prelude.nat_zero, Spelling::Zero),
            (prelude.nat_succ, Spelling::Succ),
            (prelude.int_pos, Spelling::Pos),
            (prelude.int_neg_succ, Spelling::NegSucc),
        ];
        let mut spellings = spellings.into_iter();
        spellings.find_map(|(name, spelling)| (name == constructor).then_some(spelling))
    }
}

fn by_text<'p>(cells: &[Cell<'p>]) -> Division<'p> {
    let mut texts = HashMap::default();
    for cell in cells {
        if let Some(Pattern::Text(text)) = cell.pattern() {
            let next = texts.len();
            texts.entry(text.as_slice()).or_insert(next);
        }
    }
    Division::Texts(texts)
}

/// Returns a group for each length that some pattern tells apart, then an open
/// group for the longer lists. In the open group, the elements that patterns
/// match at the start and at the end are different ones.
fn lengths<'p>(element: Ty, patterns: impl Iterator<Item = &'p Pattern>) -> Vec<Group> {
    let (mut exact, mut first, mut last) = (0, 0, 0);
    for pattern in patterns {
        match pattern {
            Pattern::List(elements) => exact = exact.max(elements.len() + 1),
            Pattern::Open(start, end) => {
                first = first.max(start.len());
                last = last.max(end.len());
            }
            _ => {}
        }
    }
    let longest = exact.max(first + last);
    let of = |shape, length| Group {
        shape,
        parts: vec![element; length],
    };
    (0..longest)
        .map(|length| of(Shape::List, length))
        .chain([of(Shape::Open(longest - last), longest)])
        .collect()
}

/// Whether a tag row can have more tags than it lists.
pub(super) fn is_open(ty: Ty) -> bool {
    matches!(ty.view(), View::Variants(_, Some(_)))
}
