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
tags!(0; INT, BOOL, U64, RANGE, NAT, FOUND, DATA, F64, PAIR, EMPTY);
tags!(EMPTY + 1; TEXT, TEXTS, STATUS, U32, U16, U8, NUM, TUPLE);

// -1 represents a missing index, list or record. Fallible list tags
// have the same order as INTS through BYTES.
tags!(TUPLE + 1; TRY_NAT, TRY_INTS);
tags!(TRY_INTS + (BYTES - INTS); TRY_BYTES, TRY_PAIR);

// Each nesting level has one slot per kind of word or record layout.
pub(super) const RECORD: Ty = 24;
pub(super) const END_RECORD: Ty = RECORD + 2047;
tags!(END_RECORD + 1; INTS, NATS, BYTES, SHORTS, DWORDS, LONGS, NUMS, DOUBLES, FLAGS, RECORDS);
pub(super) const END_RECORDS: Ty = RECORDS + END_RECORD - RECORD;
pub(super) const STRIDE: Ty = END_RECORDS + 1 - INTS;
pub(super) const END_LIST: Ty = INTS + 4 * STRIDE - 1;
pub(super) const ROWS: Ty = END_LIST + 1;
pub(super) const TRY_RECORD: Ty = ROWS + 1;
pub(super) const LAST: Ty = TRY_RECORD + END_RECORD - RECORD;
const _: () = assert!(LAST < 0xfffe);

/// The first type of a record whose uses can still decide its numerals.
const OPEN: Ty = 1 << 30;

// Concrete types never need a union-find entry.
const FIRST: Ty = LAST + 1;
const fn variable(t: Ty) -> bool {
    t >= FIRST && t < OPEN
}
fn slot(t: Ty) -> usize {
    wide(t - FIRST)
}

/// Numerals of at least this size, and other numbers outside
/// `-SMALL..SMALL`, are pointers.
pub(super) const SMALL: i64 = 1 << 61;

pub(super) const fn integer(t: Ty) -> bool {
    matches!(t, INT | NAT | U64 | U32 | U16 | U8 | NUM)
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

// Whether a list of numerals can have type `t`.
pub(super) const fn holds_numerals(list: Ty, t: Ty) -> bool {
    match (inner(list), inner(t)) {
        (Some((NUMS, m)), Some((INTS..=LONGS, n))) => m == n,
        _ => false,
    }
}

/// The type of what a list holds in its innermost layer. Other types are
/// their own.
pub(super) fn leaf(t: Ty) -> Ty {
    inner(t).map_or(t, |(list, _)| crate::front::loops::item(list).unwrap())
}

pub(super) const fn word_equality(t: Ty) -> bool {
    matches!(t, BYTES..=LONGS | FLAGS)
}

pub(super) const fn result(t: Ty) -> Option<Ty> {
    Some(match t {
        NAT | NUM => TRY_NAT,
        INTS..=BYTES => t - INTS + TRY_INTS,
        RECORD..=END_RECORD => t - RECORD + TRY_RECORD,
        _ => return None,
    })
}

pub(super) const fn payload(t: Ty) -> Option<Ty> {
    Some(match t {
        TRY_NAT => NAT,
        TRY_INTS..=TRY_BYTES => t - TRY_INTS + INTS,
        TRY_RECORD..=LAST => t - TRY_RECORD + RECORD,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Var {
    parent: Ty,
    /// An integer that is a `Nat` unless its uses say otherwise.
    numeral: bool,
    /// The last function whose body can still decide the type.
    owner: u32,
}

// A record with numerals takes the only layout that has its field names, but
// its fields don't need the declared types unless something else asks for them.
struct Open {
    parent: Ty,
    layout: Ty,
    /// The type of each field, or of what a list holds, and the declared one.
    /// For a generic type, the arguments.
    fields: Vec<(Ty, Ty)>,
    /// Some value uses the declared types, so the others must agree in the end.
    strict: bool,
}

enum Need {
    List,
    Field(bool),  // allow pointers
    Number(bool), // allow doubles
}

/// `Tree(Nat)` has a type of its own once its arguments are known. Before that
/// it is an open record with the layout of `Tree`.
#[derive(Default)]
struct Generics {
    /// Each generic type, and how many parameters it has.
    declared: Vec<(Ty, usize)>,
    /// The type after those that the program declares.
    first: Ty,
    applied: Vec<(Ty, Vec<Ty>)>,
}

#[derive(Default)]
pub(super) struct Types {
    generics: Generics,
    records: Vec<Open>,
    vars: Vec<Var>,
    pending: Vec<(Ty, Need)>,
    pub(super) error: Option<String>,
}
impl Types {
    /// A type that function `owner` decides.
    pub(super) fn fresh(&mut self, owner: usize) -> Ty {
        self.var(narrow(owner), false)
    }
    fn var(&mut self, owner: u32, numeral: bool) -> Ty {
        let parent = FIRST + narrow(self.vars.len());
        assert!(parent < OPEN, "too many type variables");
        self.vars.push(Var {
            parent,
            numeral,
            owner,
        });
        parent
    }
    /// The type of an integer that isn't a numeral, but was computed from some.
    pub(super) fn numeral(&mut self, owner: usize) -> Ty {
        self.var(narrow(owner), true)
    }
    /// Give a value that varies its own type if it starts as a numeral.
    pub(super) fn open(&mut self, t: Ty) -> Ty {
        if t == NUM { self.numeral(0) } else { t }
    }
    /// A variable that started as a numeral. On a root its type is still open.
    pub(super) fn undecided(&self, t: Ty) -> bool {
        variable(t) && self.vars[slot(t)].numeral
    }
    pub(super) fn owner(&self, root: Ty) -> usize {
        wide(self.vars[slot(root)].owner)
    }
    /// Let a later function decide a type.
    pub(super) fn defer(&mut self, t: Ty, owner: usize) {
        let root = self.root(t);
        if variable(root) {
            let var = &mut self.vars[slot(root)];
            var.owner = var.owner.max(narrow(owner));
        }
    }
    pub(super) fn empty_list(&mut self) -> Ty {
        let t = self.fresh(0);
        self.pending.push((t, Need::List));
        t
    }
    fn parent(&self, t: Ty) -> Ty {
        match t {
            ..=LAST => t,
            FIRST..OPEN => self.vars[slot(t)].parent,
            _ => self.records[wide(t - OPEN)].parent,
        }
    }
    #[inline]
    pub(super) fn root(&mut self, t: Ty) -> Ty {
        if t <= LAST { t } else { self.find(t) }
    }
    fn find(&mut self, mut t: Ty) -> Ty {
        while t > LAST {
            let parent = self.parent(t);
            if parent == t {
                break;
            }
            let next = self.parent(parent);
            if variable(t) {
                self.vars[slot(t)].parent = next;
            }
            t = next;
        }
        t
    }

    /// Fields pair inferred types with declared ones.
    pub(super) fn open_record(&mut self, layout: Ty, fields: Vec<(Ty, Ty)>) -> Ty {
        let parent = OPEN + narrow(self.records.len());
        self.records.push(Open {
            parent,
            layout,
            fields,
            strict: false,
        });
        parent
    }
    pub(super) const fn is_open(root: Ty) -> bool {
        root >= OPEN
    }
    /// The type that decides how a value is stored.
    pub(super) fn layout(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if root < OPEN {
            return root;
        }
        let i = wide(root - OPEN);
        let layout = self.records[i].layout;
        if self.is_generic(layout)
            && let Some(t) = self.applied(root)
        {
            self.records[i].parent = t;
            return t;
        }
        layout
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
    pub(super) fn is_generic(&self, layout: Ty) -> bool {
        self.generics.declared.iter().any(|g| g.0 == layout)
    }
    pub(super) fn has_arguments(&self, t: Ty) -> bool {
        let made = self.generics.first..=END_RECORD;
        made.contains(&t) || t >= OPEN && self.is_generic(self.records[wide(t - OPEN)].layout)
    }
    /// The declared type that has the constructors and methods of `t`.
    pub(super) fn template(&mut self, t: Ty) -> Ty {
        let t = self.layout(t);
        let i = wide(t.wrapping_sub(self.generics.first));
        self.generics.applied.get(i).map_or(t, |a| a.0)
    }
    // The type for a generic one whose arguments are known.
    fn applied(&mut self, root: Ty) -> Option<Ty> {
        let i = wide(root - OPEN);
        let mut args = Vec::with_capacity(self.records[i].fields.len());
        for j in 0..self.records[i].fields.len() {
            let t = self.layout(self.records[i].fields[j].0);
            (t <= LAST && !self.is_generic(t)).then_some(())?;
            args.push(t);
        }
        let key = (self.records[i].layout, args);
        let all = &mut self.generics.applied;
        let at = all.iter().position(|a| *a == key).unwrap_or_else(|| {
            all.push(key);
            all.len() - 1
        });
        let t = self.generics.first + narrow(at);
        (t <= END_RECORD).then_some(t)
    }
    pub(super) fn apply(&mut self, template: Ty, args: &[Ty]) -> Ty {
        let t = self.open_record(template, args.iter().map(|&a| (a, a)).collect());
        self.layout(t);
        self.root(t)
    }
    /// The arguments of a value with a generic type.
    pub(super) fn arguments(&mut self, t: Ty, template: Ty, owner: usize) -> Option<Vec<Ty>> {
        let declared = self.generics.declared.iter().find(|g| g.0 == template)?;
        let count = declared.1;
        let root = self.root(t);
        if variable(root) {
            let args: Vec<_> = (0..count).map(|_| self.fresh(owner)).collect();
            let t = self.open_record(template, args.iter().map(|&a| (a, a)).collect());
            self.unify(root, t)?;
            return Some(args);
        }
        if self.template(root) != template {
            return self.fail("expected another type");
        }
        self.given(root)
    }
    fn given(&self, root: Ty) -> Option<Vec<Ty>> {
        if root >= OPEN {
            let fields = &self.records[wide(root - OPEN)].fields;
            return Some(fields.iter().map(|f| f.0).collect());
        }
        let i = root.checked_sub(self.generics.first)?;
        Some(self.generics.applied.get(wide(i))?.1.clone())
    }
    /// Numerals that decide an argument of a generic type are naturals.
    pub(super) fn fix(&mut self, t: Ty) -> Option<Ty> {
        let root = self.root(t);
        if root >= OPEN && self.is_generic(self.records[wide(root - OPEN)].layout) {
            for t in self.given(root)? {
                let t = self.root(t);
                if self.undecided(t) {
                    self.unify(t, NAT)?;
                } else {
                    self.fix(t)?;
                }
            }
            self.layout(root);
        }
        Some(self.root(t))
    }
    /// Use the declared types from now on.
    pub(super) fn declared(&mut self, t: Ty) {
        let root = self.root(t);
        if root >= OPEN {
            self.records[wide(root - OPEN)].strict = true;
        }
    }
    pub(super) fn open_field(&self, root: Ty, i: usize) -> Ty {
        self.records[wide(root - OPEN)].fields[i].0
    }

    fn unify_record(&mut self, low: Ty, high: Ty) -> Option<()> {
        let i = wide(high - OPEN);
        let layout = self.records[i].layout;
        if self.is_generic(layout) {
            if self.template(low) != layout || low == layout {
                return self.fail("expected another type");
            }
            let pairs = self.given(low)?.into_iter().zip(self.given(high)?);
            self.records[i].parent = low;
            for (a, b) in pairs {
                self.unify(a, b)?;
            }
            return Some(());
        }
        if self.layout(low) != layout {
            return self.fail("expected a record");
        }
        self.records[i].parent = low;
        let fields = std::mem::take(&mut self.records[i].fields);
        for (j, (t, declared)) in fields.into_iter().enumerate() {
            let field = if low >= OPEN {
                self.open_field(low, j)
            } else {
                declared
            };
            self.unify(t, field)?;
        }
        if low >= OPEN {
            let strict = self.records[i].strict;
            self.records[wide(low - OPEN)].strict |= strict;
        }
        Some(())
    }

    fn agrees(&mut self, t: Ty, declared: Ty) -> bool {
        let root = self.root(t);
        if root >= OPEN {
            if self.is_generic(self.records[wide(root - OPEN)].layout) {
                return true;
            }
            let fields = std::mem::take(&mut self.records[wide(root - OPEN)].fields);
            return fields.into_iter().all(|(t, d)| self.agrees(t, d));
        }
        root == declared || declared == NAT && self.undecided(root)
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    pub(super) fn argument(&mut self, actual: Ty, expected: Ty) -> Option<()> {
        match (actual, expected) {
            (EMPTY, INTS..=END_LIST) => Some(()),
            _ => self.unify(actual, expected),
        }
    }

    // A variable bound to a list may later receive more than just numerals.
    fn bind(&mut self, t: Ty, var: Ty) -> Option<()> {
        let i = slot(var);
        let v = self.vars[i];
        if t == NUM {
            self.vars[i].numeral = true;
            return Some(());
        }
        if variable(t) {
            let other = &mut self.vars[slot(t)];
            other.numeral |= v.numeral;
            other.owner = other.owner.max(v.owner);
        } else if v.numeral && !integer(t) {
            return self.fail("expected an integer");
        }
        self.vars[i].parent = if numerals(t) { t - NUMS + NATS } else { t };
        Some(())
    }

    pub(super) fn unify(&mut self, a: Ty, b: Ty) -> Option<()> {
        if a == b {
            return Some(());
        }
        let (a, b) = (self.root(a), self.root(b));
        let (low, high) = (a.min(b), a.max(b));
        self.fail(match high {
            _ if low == high => return Some(()),
            FIRST..OPEN => return self.bind(low, high),
            OPEN.. if variable(low) => return self.bind(high, low),
            OPEN.. => return self.unify_record(low, high),
            NUM if integer(low) => return Some(()),
            _ if holds_numerals(high, low) => return Some(()),
            TRY_NAT..=TRY_PAIR | TRY_RECORD..=LAST => "incompatible result",
            TEXT..=STATUS => "incompatible text or stream type",
            DATA => "incompatible recursive type",
            F64 => "expected F64",
            RECORD..=END_RECORD => "expected a record",
            PAIR => "expected a pair",
            RANGE | FOUND | INTS..=ROWS | EMPTY => "incompatible list types",
            U32 => "expected U32",
            U16 => "expected U16",
            U8 => "expected U8",
            TUPLE => "expected a tuple",
            U64 => "expected U64",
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
        if variable(root) && numerals(ty) {
            self.vars[slot(root)].parent = ty;
            return Some(());
        }
        self.unify(root, ty)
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
        let pointer = matches!(t, DATA | RECORD..=ROWS | EMPTY | TEXT..=STATUS |
            TRY_NAT..=TRY_BYTES | TRY_RECORD..=LAST | OPEN..);
        match need {
            Need::List if matches!(t, INTS..=END_LIST | EMPTY) => (),
            Need::List => return self.fail("expected a list"),
            _ if integer(t) || self.undecided(t) => (),
            _ if variable(t) => self.pending.push((t, need)),
            Need::Number(true) if t == F64 => (),
            Need::Number(_) => return self.fail("expected a number"),
            Need::Field(_) if matches!(t, BOOL | F64 | FOUND) => (),
            Need::Field(true) if pointer => (),
            Need::Field(_) => return self.fail("expected a scalar value"),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some((t, need)) = self.pending.pop() {
            let t = self.root(t);
            if !variable(t) || matches!(need, Need::List) {
                self.require(t, need)?;
            }
        }
        for i in 0..self.records.len() {
            let t = OPEN + narrow(i);
            let record = &self.records[i];
            if record.strict && record.parent == t && !self.agrees(t, record.layout) {
                return self.fail("a record of numerals needs a type");
            }
        }
        Some(())
    }

    /// The type of a value that can be either of two.
    pub(super) fn common(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let ty = self.operand(a, b)?;
        Some(self.open(ty))
    }

    fn operand(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (a, b) = (self.root(a), self.root(b));
        match (a, b) {
            _ if a == b => return Some(a),
            (NUM, t) | (t, NUM) if integer(t) => return Some(t),
            (EMPTY, t @ (TEXTS | INTS..=END_LIST)) | (t @ (TEXTS | INTS..=END_LIST), EMPTY) => {
                return Some(t);
            }
            // An empty row fits any list of lists.
            (ROWS, t) | (t, ROWS) if (END_RECORDS + 1..=END_LIST).contains(&t) => return Some(t),
            _ => self.unify(a, b)?,
        }
        let (a, b) = (self.root(a), self.root(b));
        Some(if a == NUM || numerals(a) { b } else { a })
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
        if matches!(op, Bin::Eq | Bin::Ne) {
            self.scalar(ty)?;
            return Some(BOOL);
        }
        let bits = matches!(op, Bin::And | Bin::Or | Bin::Xor);
        if bits && ty == INT {
            return self.fail("an Int has no bitwise operators");
        }
        self.require(ty, Need::Number(!bits && op != Bin::Rem))?;
        Some(if op.compares() { BOOL } else { ty })
    }
}
