//! Scalar and recursive type constraints for a compilation.

use super::ssa::{Bin, narrow, wide};

pub(crate) type Ty = u32;

// Give each family contiguous tags. NUM and NUMS follow all the
// integer types in their family, so the larger tag identifies a numeral.
macro_rules! tags {
    ($first:expr;) => {};
    ($first:expr; $name:ident $(, $rest:ident)*) => {
        pub(super) const $name: Ty = $first;
        tags!($name + 1; $($rest),*);
    };
}
tags!(1; RANGE, EMPTY, TEXT, TEXTS, STATUS, FAILED);

// Each layer, starting at the element itself, has one slot per
// scalar type and record layout. Wrapping a type adds one stride.
tags!(FAILED + 1; INT, NAT, U8, U16, U32, U64, NUM, F64, BOOL, RECORD);
pub(super) const END_RECORD: Ty = RECORD + 2047;
pub(super) const STRIDE: Ty = END_RECORD + 1 - INT;
pub(super) const INTS: Ty = INT + STRIDE;
pub(super) const NATS: Ty = NAT + STRIDE;
pub(super) const BYTES: Ty = U8 + STRIDE;
pub(super) const SHORTS: Ty = U16 + STRIDE;
pub(super) const HALVES: Ty = U32 + STRIDE;
pub(super) const LONGS: Ty = U64 + STRIDE;
pub(super) const NUMS: Ty = NUM + STRIDE;
pub(super) const FLAGS: Ty = BOOL + STRIDE;
pub(super) const RECORDS: Ty = RECORD + STRIDE;
pub(super) const END_RECORDS: Ty = END_RECORD + STRIDE;
pub(super) const END_LIST: Ty = INTS + 4 * STRIDE - 1;
pub(super) const ROWS: Ty = END_LIST + 1;
/// A result has the tag of its value plus this. -1 stands for an error.
pub(super) const TRY: Ty = ROWS + 1;
pub(super) const TRY_NAT: Ty = TRY + NAT;
/// The last record types are for tuples with 0 to 8 members, records with
/// no declaration and a result whose value isn't known yet.
pub(super) const TUPLES: Ty = NAMED - 9;
pub(super) const NAMED: Ty = END_RECORD - narrow(UNDECLARED);
/// How many kinds of records without a declaration a program can have.
pub(super) const UNDECLARED: usize = 38;
pub(super) const RESULT: Ty = END_RECORD;
pub(super) const LAST: Ty = TRY + END_LIST;
/// In a finished function, a list of records that have `PACKED` less than this
/// many words, side by side.
pub(super) const PACKED: Ty = 0x7f00;
pub(super) const END_PACKED: Ty = PACKED + 14;
const _: () = assert!(LAST < PACKED);

/// The generic type of tuples with `n` members.
pub(super) fn tuple(n: usize) -> Option<Ty> {
    (n <= 8).then(|| TUPLES + narrow(n))
}

/// How many members a tuple type has.
pub(super) fn members(t: Ty) -> Option<usize> {
    (TUPLES..NAMED).contains(&t).then(|| wide(t - TUPLES))
}

/// The first type of a record whose uses can still decide its numerals.
pub(super) const OPEN: Ty = 1 << 30;
/// The first type of a list whose items can still get a type.
pub(super) const LISTS: Ty = 3 << 30;
/// The generic type of lists. Once the items have a type, `apply` gives the
/// number of that type plus a stride.
pub(super) const LIST: Ty = Ty::MAX;

/// Where an open type is in the table of them.
fn entry(t: Ty) -> usize {
    wide(t & (OPEN - 1))
}

/// The type of the items of a list.
pub(super) const fn item(t: Ty) -> Option<Ty> {
    Some(match t {
        ROWS => EMPTY,
        RANGE => NAT,
        TEXTS => TEXT,
        INTS..=END_LIST => t - STRIDE,
        _ => return None,
    })
}

pub(super) const fn list_of(t: Ty) -> Option<Ty> {
    Some(match t {
        EMPTY => ROWS,
        TEXT => TEXTS,
        INT..=END_LIST if t + STRIDE <= END_LIST => t + STRIDE,
        _ => return None,
    })
}

// Concrete types never need a union-find entry.
const FIRST: Ty = LAST + 1;
pub(super) const fn variable(t: Ty) -> bool {
    t >= FIRST && t < OPEN
}
fn slot(t: Ty) -> usize {
    wide(t - FIRST)
}

/// Numerals of at least this size, and other numbers outside
/// `-SMALL..SMALL`, are pointers.
pub(super) const SMALL: i64 = 1 << 61;

pub(super) const fn integer(t: Ty) -> bool {
    matches!(t, INT..=NUM)
}

/// The smallest word for an integer, or NUM if it needs an unbounded type.
pub(super) const fn minimum(bits: u64) -> Ty {
    match bits {
        0..=8 => U8,
        9..=16 => U16,
        17..=32 => U32,
        33..=64 => U64,
        _ => NUM,
    }
}

/// A value that isn't a pointer to a list or a record.
pub(super) const fn scalar(t: Ty) -> bool {
    integer(t) || matches!(t, BOOL | F64)
}

/// A list without its outer layers, and how many it had.
pub(super) const fn inner(t: Ty) -> Option<(Ty, Ty)> {
    match t {
        INTS..=END_LIST => Some((INTS + (t - INTS) % STRIDE, (t - INTS) / STRIDE)),
        _ => None,
    }
}

/// Whether a list, or the lists in it, hold numerals.
pub(super) const fn numerals(t: Ty) -> bool {
    matches!(inner(t), Some((NUMS, _)))
}

pub(super) const fn word_equality(t: Ty) -> bool {
    matches!(t, TEXT | BYTES..=LONGS | FLAGS)
}

pub(super) const fn result(t: Ty) -> Option<Ty> {
    Some(match t {
        NUM => TRY_NAT,
        NAT | U8 | U16 | U32 | BOOL | TEXT | TEXTS | RECORD..=END_LIST => TRY + t,
        _ => return None,
    })
}

pub(super) const fn payload(t: Ty) -> Option<Ty> {
    Some(match t {
        TRY..=LAST => t - TRY,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Var {
    parent: Ty,
    /// Smallest word that can hold this numeral. NUM needs a Nat or Int.
    /// Zero means that no numeral has been seen.
    minimum: u16,
    /// Only arithmetic on literal operands can be evaluated before we know
    /// whether subtraction saturates, wraps or returns a negative number.
    exact: bool,
}

// A record with numerals takes the only layout that has its field names, but
// its fields don't need the declared types unless something else asks for them.
struct Open {
    parent: Ty,
    layout: Ty,
    /// The type of each field, and the declared one.
    /// For a generic type, the arguments.
    fields: Vec<(Ty, Ty)>,
}

enum Need {
    Declared,
    Unsigned,
    Signed,
    Field(bool),  // allow pointers
    Number(bool), // allow doubles
}

/// `Tree(Nat)` has a type of its own once its arguments are known. Before that
/// it is an open record with the layout of `Tree`.
#[derive(Default)]
struct Generics {
    /// Each generic type, and how many parameters it has.
    declared: Vec<(Ty, usize)>,
    /// Declarations grow upwards and applications downwards. A library
    /// module can declare more types after the first application.
    first: Ty,
    applied: Vec<(Ty, Vec<Ty>)>,
}

#[derive(Default)]
pub(super) struct Types {
    generics: Generics,
    records: Vec<Open>,
    vars: Vec<Var>,
    /// Taken while matching one signature, so nested callbacks get their own bindings.
    pub(super) substitutions: Vec<Option<Ty>>,
    pending: Vec<(Ty, Need)>,
    pub(super) error: Option<String>,
    /// How many words an item takes in a list of each declared record, or 0
    /// for a pointer. Empty if every record is behind one.
    pub(super) widths: Vec<u8>,
}
impl Types {
    /// How many fields the items of a list have, if it has no pointers to them.
    pub(super) fn width(&self, item: Ty) -> Option<u8> {
        let width = self.widths.get(wide(item.checked_sub(RECORD)?));
        width.copied().filter(|&n| n != 0)
    }
    pub(super) fn fresh(&mut self) -> Ty {
        self.var(0)
    }
    fn var(&mut self, minimum: Ty) -> Ty {
        let parent = FIRST + narrow(self.vars.len());
        assert!(parent < OPEN, "too many type variables");
        self.vars.push(Var {
            parent,
            minimum: minimum.try_into().unwrap(),
            exact: minimum > U8,
        });
        parent
    }
    /// The type of an integer that isn't a numeral, but was computed from some.
    pub(super) fn numeral(&mut self) -> Ty {
        self.var(U8)
    }
    /// A negative difference of numerals needs an Int context. Left to
    /// itself, the expression would default to Nat.
    pub(super) fn difference(&mut self) -> Ty {
        let t = self.var(NUM);
        self.pending.push((t, Need::Signed));
        t
    }
    pub(super) fn literal(&mut self, bits: u64) -> Ty {
        match minimum(bits) {
            U8 => NUM,
            t => self.var(t),
        }
    }
    /// Give a value that varies its own type if it starts as a numeral.
    pub(super) fn open(&mut self, t: Ty) -> Ty {
        if t == NUM {
            return self.numeral();
        }
        if variable(t) {
            self.vars[slot(t)].exact = false;
        }
        t
    }
    /// The type of a parameter for an argument. The argument stays a numeral.
    pub(super) fn parameter(&mut self, t: Ty) -> Ty {
        if t == NUM { self.numeral() } else { t }
    }
    pub(super) fn exact(&self, t: Ty) -> bool {
        t == NUM || variable(t) && self.vars[slot(t)].exact
    }
    /// A variable that started as a numeral. On a root its type is still open.
    pub(super) fn undecided(&self, t: Ty) -> bool {
        variable(t) && self.vars[slot(t)].minimum != 0
    }
    pub(super) fn empty_list(&mut self) -> Ty {
        let t = self.fresh();
        self.open_record(LIST, vec![(t, t)])
    }
    /// The type of a list with these items, which later ones can still decide.
    pub(super) fn list(&mut self, item: Ty) -> Option<Ty> {
        let item = self.open(item);
        self.apply(LIST, vec![item])
    }
    /// The type of the items of a list.
    pub(super) fn item(&mut self, t: Ty) -> Option<Ty> {
        let root = self.root(t);
        if root < LISTS {
            return item(root);
        }
        let item = self.open_field(root, 0);
        Some(self.root(item))
    }
    /// Whether this is a list and nothing says yet what it holds.
    pub(super) fn empty(&mut self, t: Ty) -> bool {
        let root = self.root(t);
        if root < LISTS {
            return false;
        }
        let item = self.root(self.open_field(root, 0));
        variable(item) && !self.undecided(item)
    }
    /// Another type for a literal, whose numerals other uses decide.
    pub(super) fn again(&mut self, t: Ty) -> Ty {
        let t = self.root(t);
        if self.undecided(t) {
            return self.var(self.vars[slot(t)].minimum.into());
        }
        if t < LISTS {
            return t;
        }
        let item = self.open_field(t, 0);
        let item = self.again(item);
        self.open_record(LIST, vec![(item, item)])
    }
    #[inline]
    pub(super) fn root(&mut self, t: Ty) -> Ty {
        if t <= LAST { t } else { self.find(t) }
    }
    fn find(&mut self, mut t: Ty) -> Ty {
        while variable(t) {
            let parent = self.vars[slot(t)].parent;
            if parent == t {
                return t;
            }
            if variable(parent) {
                self.vars[slot(t)].parent = self.vars[slot(parent)].parent;
            }
            t = parent;
        }
        // The parent of a record is another record or a declared type.
        while t >= OPEN {
            let parent = self.records[entry(t)].parent;
            if parent == t {
                return t;
            }
            t = parent;
        }
        t
    }

    /// Fields pair inferred types with declared ones.
    pub(super) fn open_record(&mut self, layout: Ty, fields: Vec<(Ty, Ty)>) -> Ty {
        let first = if layout == LIST { LISTS } else { OPEN };
        let parent = first + narrow(self.records.len());
        self.records.push(Open {
            parent,
            layout,
            fields,
        });
        parent
    }
    pub(super) const fn is_open(root: Ty) -> bool {
        root >= OPEN && root < LISTS
    }
    /// The type that decides how a value is stored.
    #[inline]
    pub(super) fn layout(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if root < OPEN {
            root
        } else {
            self.record_layout(root)
        }
    }

    fn record_layout(&mut self, root: Ty) -> Ty {
        let i = entry(root);
        let layout = self.records[i].layout;
        if layout == LIST {
            return self.list_layout(root);
        }
        if self.is_generic(layout)
            && let Some(t) = self.applied(root)
        {
            self.records[i].parent = t;
            return t;
        }
        layout
    }

    /// How a list is stored, as far as its items have a type.
    fn list_layout(&mut self, root: Ty) -> Ty {
        let i = entry(root);
        let item = self.records[i].fields[0].0;
        let layout = self.layout(item);
        let item = self.root(item);
        let known = item <= LAST && !self.is_generic(item);
        let layout = match layout {
            _ if self.undecided(item) => NUM,
            t if variable(t) => EMPTY,
            t => t,
        };
        let Some(list) = list_of(layout) else {
            return ROWS; // Every list is a pointer.
        };
        if known {
            self.records[i].parent = list;
        }
        list
    }

    pub(super) fn with_generics(declared: Vec<(Ty, usize)>, first: Ty) -> Self {
        let applied = vec![];
        Self {
            generics: Generics {
                declared,
                first,
                applied,
            },
            ..Self::default()
        }
    }
    pub(super) fn declare(&mut self, layout: Ty, fields: usize) {
        self.generics.declared.push((layout, fields));
    }
    pub(super) fn is_generic(&self, layout: Ty) -> bool {
        self.parameters(layout) > 0
    }
    pub(super) fn parameters(&self, layout: Ty) -> usize {
        match layout {
            RESULT | LIST => 1,
            TUPLES..NAMED => wide(layout - TUPLES),
            _ => {
                let mut declared = self.generics.declared.iter();
                declared.find(|g| g.0 == layout).map_or(0, |g| g.1)
            }
        }
    }
    pub(super) fn has_arguments(&self, t: Ty) -> bool {
        let made = self.generics.first..TUPLES;
        made.contains(&t) || t >= OPEN && self.is_generic(self.records[entry(t)].layout)
    }
    /// The declared type that has the constructors and methods of `t`.
    pub(super) fn template(&mut self, t: Ty) -> Ty {
        let t = self.root(t);
        if t >= OPEN {
            return self.records[entry(t)].layout;
        }
        if payload(t).is_some() {
            return RESULT;
        }
        let i = wide((TUPLES - 1).wrapping_sub(t));
        self.generics.applied.get(i).map_or(t, |a| a.0)
    }
    // The type for a generic one whose arguments are known.
    fn applied(&mut self, root: Ty) -> Option<Ty> {
        let i = entry(root);
        let mut args = Vec::with_capacity(self.records[i].fields.len());
        for j in 0..self.records[i].fields.len() {
            let t = self.layout(self.records[i].fields[j].0);
            let open = self.root(self.records[i].fields[j].0) >= LISTS;
            (t <= LAST && !open && !self.is_generic(t)).then_some(())?;
            args.push(t);
        }
        self.closed(self.records[i].layout, args)
    }
    fn closed(&mut self, layout: Ty, args: Vec<Ty>) -> Option<Ty> {
        if layout == LIST {
            return list_of(args[0]);
        }
        if layout != RESULT {
            return self.instance((layout, args));
        }
        // A number that can have any bits needs a place of its own.
        result(args[0]).or_else(|| result(self.instance((TUPLES + 1, args))?))
    }
    fn instance(&mut self, key: (Ty, Vec<Ty>)) -> Option<Ty> {
        let all = &mut self.generics.applied;
        let at = all.iter().position(|a| *a == key).unwrap_or_else(|| {
            all.push(key);
            all.len() - 1
        });
        let t = (TUPLES - 1).checked_sub(narrow(at))?;
        (t >= self.generics.first).then_some(t)
    }
    pub(super) fn reserve_records(&mut self, end: Ty) -> Option<()> {
        (end + narrow(self.generics.applied.len()) <= TUPLES).then_some(())?;
        self.generics.first = end;
        Some(())
    }
    pub(super) fn apply(&mut self, template: Ty, args: Vec<Ty>) -> Option<Ty> {
        if args.iter().all(|&t| t <= LAST && !self.is_generic(t)) {
            return self.closed(template, args);
        }
        let t = self.open_record(template, args.into_iter().map(|a| (a, a)).collect());
        self.layout(t);
        Some(self.root(t))
    }
    /// Whether an argument of a type is a number of any type, or isn't known.
    pub(super) fn unsettled(&mut self, t: Ty) -> bool {
        let root = self.root(t);
        root >= OPEN
            && self.has_arguments(root)
            && (0..self.records[entry(root)].fields.len()).any(|i| {
                let t = self.root(self.open_field(root, i));
                variable(t) || self.unsettled(t)
            })
    }
    /// The type of another value from a function whose arguments leave some of it
    /// open, such as `empty : Map(k, v)`.
    pub(super) fn varied(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if variable(root) {
            // The function's body holds the numeral.
            return if self.undecided(root) {
                root
            } else {
                self.fresh()
            };
        }
        if !self.has_arguments(root) || root < OPEN {
            return root;
        }
        let record = &self.records[entry(root)];
        let layout = record.layout;
        let fields = (0..record.fields.len()).map(|i| {
            let t = self.varied(self.open_field(root, i));
            (t, t)
        });
        let fields = fields.collect();
        self.open_record(layout, fields)
    }
    /// Match a type like Tree(a), opening an unknown type just once.
    pub(super) fn expect(&mut self, t: Ty, template: Ty) -> Option<Ty> {
        let root = self.root(t);
        if variable(root) {
            let fields = (0..self.parameters(template))
                .map(|_| {
                    let t = self.fresh();
                    (t, t)
                })
                .collect();
            let t = self.open_record(template, fields);
            self.unify(root, t)?;
            Some(t)
        } else if self.template(root) == template {
            Some(root)
        } else {
            self.fail("expected another type")
        }
    }
    /// Read one argument of a known generic type without copying the others.
    pub(super) fn given(&self, root: Ty, at: usize) -> Option<Ty> {
        if root >= OPEN {
            return Some(self.records[entry(root)].fields.get(at)?.0);
        }
        let value = payload(root);
        let i = wide((TUPLES - 1).wrapping_sub(value.unwrap_or(root)));
        match self.generics.applied.get(i) {
            Some((template, args)) if value.is_none() || *template == TUPLES + 1 => {
                args.get(at).copied()
            }
            _ => value.filter(|_| at == 0),
        }
    }
    /// Numerals that decide an argument of a generic type are naturals.
    pub(super) fn fix(&mut self, t: Ty) -> Option<Ty> {
        let root = self.root(t);
        if root < OPEN || !self.has_arguments(root) {
            return Some(root);
        }
        for i in 0..self.records[entry(root)].fields.len() {
            let t = self.root(self.open_field(root, i));
            if self.undecided(t) {
                self.unify(t, NAT)?;
            } else {
                self.fix(t)?;
            }
            if root >= LISTS && Self::is_open(t) && !self.has_arguments(t) {
                self.declared(t);
                let layout = self.layout(t);
                self.records[entry(root)].parent = list_of(layout)?;
                return Some(self.root(root));
            }
        }
        self.record_layout(root);
        Some(self.root(root))
    }
    /// A later use can choose the width of a word passed to `to_nat`.
    pub(super) fn unsigned(&mut self, t: Ty) {
        if self.undecided(t) {
            self.pending.push((t, Need::Unsigned));
        }
    }
    /// Other uses may still constrain a record's numerals before defaulting.
    pub(super) fn declared(&mut self, t: Ty) {
        self.pending.push((t, Need::Declared));
    }
    pub(super) fn open_field(&self, root: Ty, i: usize) -> Ty {
        self.records[entry(root)].fields[i].0
    }

    fn unify_record(&mut self, low: Ty, high: Ty) -> Option<Ty> {
        let i = entry(high);
        let layout = self.records[i].layout;
        let generic = self.is_generic(layout);
        if layout == LIST {
            let Some(item) = self.item(low) else {
                return self.fail(match low {
                    TRY..=LAST | FAILED => "incompatible result",
                    _ => "incompatible list types",
                });
            };
            let own = self.records[i].fields[0].0;
            self.records[i].parent = low;
            self.unify(item, own)?;
            return Some(self.root(low));
        }
        if generic {
            if self.template(low) != layout || low == layout {
                return self.fail("expected another type");
            }
        } else if self.layout(low) != layout {
            return self.fail("expected a record");
        }
        self.records[i].parent = low;
        let fields = std::mem::take(&mut self.records[i].fields);
        for (j, (t, declared)) in fields.into_iter().enumerate() {
            let field = if generic || low >= OPEN {
                self.given(low, j)?
            } else {
                declared
            };
            self.unify(t, field)?;
        }
        Some(self.root(low))
    }

    fn fields_agree(&mut self, record: Ty) -> bool {
        let i = entry(record);
        if self.is_generic(self.records[i].layout) {
            return true;
        }
        let fields = std::mem::take(&mut self.records[i].fields);
        let mut fields = fields.into_iter();
        fields.all(|(t, declared)| self.agrees(t, declared))
    }

    fn agrees(&mut self, t: Ty, declared: Ty) -> bool {
        let t = self.root(t);
        if t >= LISTS {
            let own = self.open_field(t, 0);
            return item(declared).is_some_and(|declared| self.agrees(own, declared));
        }
        t == declared
            || declared == NAT && self.undecided(t)
            || Self::is_open(t) && self.fields_agree(t)
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    // A variable bound to a list may later receive more than just numerals.
    fn bind(&mut self, t: Ty, var: Ty) -> Option<Ty> {
        let i = slot(var);
        let v = self.vars[i];
        if t == NUM {
            if v.minimum == 0 {
                self.vars[i].minimum = U8.try_into().unwrap();
            }
            return Some(var);
        }
        if variable(t) {
            let root = &mut self.vars[slot(t)];
            root.minimum = root.minimum.max(v.minimum);
            root.exact &= v.exact;
        } else if matches!(t, U8..=U64) && t < Ty::from(v.minimum) {
            return self.fail("integer literal too large");
        } else if v.minimum != 0 && !integer(t) {
            return self.fail("expected an integer");
        }
        self.vars[i].parent = t;
        Some(self.vars[i].parent)
    }

    pub(super) fn unify(&mut self, a: Ty, b: Ty) -> Option<()> {
        if a == b {
            return Some(());
        }
        let (a, b) = (self.root(a), self.root(b));
        self.merge(a, b).map(|_| ())
    }

    /// Unify two roots and return their common type.
    fn merge(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (low, high) = (a.min(b), a.max(b));
        self.fail(match high {
            _ if low == high => return Some(low),
            FIRST..OPEN => return self.bind(low, high),
            OPEN.. if variable(low) => return self.bind(high, low),
            OPEN.. => return self.unify_record(low, high),
            NUM if integer(low) => return Some(low),
            TRY..=LAST | FAILED => "incompatible result",
            TEXT..=STATUS => "incompatible text or stream type",
            F64 => "expected F64",
            RECORD..=END_RECORD => "expected a record",
            RANGE | INTS..=ROWS | EMPTY => "incompatible list types",
            U32 => "expected U32",
            U16 => "expected U16",
            U8 => "expected U8",
            U64 => "expected U64",
            INT => "expected Int",
            NAT if low == INT => "cannot mix Nat and Int",
            NAT => "expected Nat",
            NUM => "expected an integer",
            _ => "cannot mix Bool and integer",
        })
    }

    /// Give a function its result type once every clause is known.
    pub(super) fn result(&mut self, var: Ty, ty: Ty) -> Option<()> {
        let root = self.root(var);
        let ty = self.root(ty);
        self.unify(ty, root)
    }

    // A forward call may produce a pointer. Check unresolved uses once
    // all bodies have supplied their result types.
    pub(super) fn scalar(&mut self, ty: Ty) -> Option<()> {
        self.field(ty, false)
    }

    pub(super) fn field(&mut self, ty: Ty, lists: bool) -> Option<()> {
        let root = self.root(ty);
        self.require(root, Need::Field(lists))
    }

    // A constraint on a forward call can be checked once the callee is read.
    fn require(&mut self, t: Ty, need: Need) -> Option<()> {
        let pointer = matches!(t, RECORD..=ROWS | EMPTY | TEXT..=STATUS |
            TRY..=LAST | OPEN..);
        match need {
            Need::Declared if t < OPEN || self.fields_agree(t) => (),
            Need::Declared => return self.fail("a record of numerals needs a type"),
            Need::Signed if t == INT => (),
            Need::Signed => return self.fail("negative result needs Int"),
            Need::Unsigned if matches!(t, NAT..=NUM) => (),
            Need::Unsigned => return self.fail("expected an unsigned number"),
            _ if integer(t) || self.undecided(t) => (),
            _ if variable(t) => self.pending.push((t, need)),
            Need::Number(true) if t == F64 => (),
            Need::Number(_) => return self.fail("expected a number"),
            Need::Field(_) if matches!(t, BOOL | F64) => (),
            Need::Field(true) if pointer => (),
            Need::Field(_) => return self.fail("expected a scalar value"),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some((t, need)) = self.pending.pop() {
            let t = self.root(t);
            if !variable(t) || matches!(need, Need::Signed) {
                self.require(t, need)?;
            }
        }
        Some(())
    }

    /// The type of a value that can be either of two.
    pub(super) fn common(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let ty = self.operand(a, b)?;
        Some(self.open(ty))
    }

    pub(super) fn operand(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (a, b) = (self.root(a), self.root(b));
        self.merge(a, b)
    }

    /// The result type of an operator. Numerals give a numeral.
    pub(super) fn binary(&mut self, op: Bin, a: Ty, b: Ty) -> Option<Ty> {
        if matches!(op, Bin::Shl | Bin::Shr) {
            self.unify(b, NAT)?;
            let a = self.root(a);
            if a == INT {
                return self.fail("an Int has no shifts");
            }
            self.require(a, Need::Number(false))?;
            // Only a numeral amount keeps the result exact at every type.
            let fixed = self.root(b) == NUM;
            return Some(if fixed { a } else { self.open(a) });
        }
        let ty = self.operand(a, b)?;
        if op.compares() {
            self.require(ty, Need::Field(false))?;
            return Some(BOOL);
        }
        let bits = matches!(op, Bin::And | Bin::Or | Bin::Xor);
        if bits && ty == INT {
            return self.fail("an Int has no bitwise operators");
        }
        self.require(ty, Need::Number(!bits && op != Bin::Rem))?;
        Some(ty)
    }
}
