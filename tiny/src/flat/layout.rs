//! Choose which records become plain fields, and where each field goes.
//!
//! A value can have several types on its way through a program, because the
//! checker sometimes learns what a tuple holds after it made one. All record
//! types that one value can have form a class and share a layout.
use super::few::Few;
use crate::check::{
    BOOL, BYTES, EMPTY, END_RECORD, F64, FAILED, INT, INTS, LAST, NAT, NUM, RECORD, RESULT, ROWS,
    STRIDE, TEXT, TEXTS, TRY, Ty, Types, U8, U16, U32, inner, integer, item, packed, payload,
    scalar,
};
use crate::share::managed;
use crate::ssa::{Args, End, Host, Inst, Repr, Ssa, Val, narrow, wide};
use rustc_hash::{FxHashMap, FxHashSet};

/// The most words of a record that becomes plain fields.
pub(super) const WORDS: usize = 7;
/// The most words of a record in memory.
const FIELDS: usize = 56;

const fn is_record(t: Ty) -> bool {
    matches!(t, RECORD..=END_RECORD)
}

/// The record in a result or in the innermost of nested lists.
pub(super) fn leaf(t: Ty) -> Option<Ty> {
    let t = payload(t).unwrap_or(t);
    let t = inner(t).map_or(t, |(list, _)| list - STRIDE);
    is_record(t).then_some(t)
}

/// How many lists are around the innermost items.
fn depth(t: Ty) -> Ty {
    inner(payload(t).unwrap_or(t)).map_or(0, |(_, n)| n + 1)
}

/// A word that can be 0 or -1 in place of a pointer.
fn missing(r: &mut Repr) {
    if managed(r.ty()) && r.ty() <= ROWS {
        *r = Repr::of(r.ty() + TRY);
    }
}

/// The words for one type that a field can have.
#[derive(Clone, Copy, Debug)]
pub(super) struct Choice {
    pub(super) ty: Ty,
    pub(super) at: usize,
    pub(super) len: usize,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum State {
    #[default]
    Unseen,
    /// Its fields come first. One of them can contain it.
    Open,
    Done,
}

#[derive(Default)]
pub(super) struct Layout {
    state: State,
    /// Whether it stays behind a pointer.
    boxed: bool,
    pub(super) slots: Vec<Repr>,
    /// The word that is negative in place of a record if there is an error. If
    /// no word can be, a result has one more in front.
    error: Option<usize>,
    /// What each field can be. Only types that something reads have words.
    pub(super) fields: Vec<Vec<Choice>>,
    /// How many fields every record of the class has.
    least: Option<u32>,
}

/// The types of one field in the records that the program makes, and in those that
/// it reads.
#[derive(Clone, Default)]
struct Field {
    made: Vec<Ty>,
    read: Vec<Ty>,
}

#[derive(Default)]
pub(crate) struct Layouts {
    /// The place of each record type in the lists below.
    numbers: Vec<u16>,
    /// The record types that the program uses.
    used: Vec<Ty>,
    /// For each type, one of the same class or itself.
    classes: Vec<Ty>,
    /// The layout of each class, at its first type.
    all: Vec<Layout>,
}

/// What the program does with fields: the record type, the number of the field,
/// the type of the field, and whether this reads it.
type Uses = FxHashSet<(Ty, u32, Ty, bool)>;

impl Layouts {
    pub(super) fn find(program: &[(usize, Ssa)], types: &mut Types) -> Self {
        let mut layouts = Self {
            numbers: vec![0; wide(END_RECORD - RECORD) + 1],
            ..Self::default()
        };
        // The value of a result can have a type that the checker never learned.
        layouts.add(RESULT);
        layouts.keep(RESULT);
        for t in program.iter().flat_map(|f| &f.1.repr) {
            if let Some(record) = leaf(t.ty()) {
                layouts.add(record);
            }
        }
        let mut uses = Uses::default();
        layouts.flows(program, types, &mut uses);
        let mut uses: Vec<_> = uses.into_iter().collect();
        uses.sort_unstable();
        layouts.families(&uses, types);
        let mut fields: FxHashMap<Ty, Vec<Field>> = FxHashMap::default();
        for (record, i, t, read) in uses {
            let fields = fields.entry(layouts.class(record)).or_default();
            if fields.len() <= wide(i) {
                fields.resize_with(wide(i) + 1, Field::default);
            }
            let t = layouts.normal(t);
            let field = &mut fields[wide(i)];
            let types = if read {
                &mut field.read
            } else {
                &mut field.made
            };
            if !types.contains(&t) {
                types.push(t);
            }
        }
        // A type that the program declares has a smaller number than a tuple. If
        // both contain each other, the pointer goes to the declared one.
        let mut used = layouts.used.clone();
        used.sort_unstable();
        for t in used {
            layouts.build(t, &fields);
        }
        // A list can contain the record that it's in, so its type comes last.
        for i in 0..layouts.all.len() {
            let slots = layouts.all[i].slots.iter().map(|&r| layouts.whole(r));
            layouts.all[i].slots = slots.collect();
        }
        layouts
    }

    fn add(&mut self, t: Ty) {
        if self.used.get(self.number(t)) != Some(&t) {
            self.numbers[wide(t - RECORD)] = self.used.len().try_into().unwrap();
            self.used.push(t);
            self.classes.push(t);
            self.all.push(Layout::default());
        }
    }

    fn number(&self, t: Ty) -> usize {
        self.numbers[wide(t - RECORD)].into()
    }

    pub(super) fn class(&self, mut t: Ty) -> Ty {
        loop {
            let class = self.classes[self.number(t)];
            if class == t {
                return t;
            }
            t = class;
        }
    }

    /// The same type for all types with one layout.
    pub(super) fn normal(&self, t: Ty) -> Ty {
        match leaf(t) {
            Some(record) => t - record + self.class(record),
            None => t,
        }
    }

    fn layout(&mut self, class: Ty) -> &mut Layout {
        let number = self.number(class);
        &mut self.all[number]
    }

    /// A value of one type becomes one of another. Return whether that joined
    /// two classes.
    fn join(&mut self, a: Ty, b: Ty) -> bool {
        let (Some(x), Some(y)) = (leaf(a), leaf(b)) else {
            return false;
        };
        let (x, y) = (self.class(x), self.class(y));
        if x == y || depth(a) != depth(b) {
            return false;
        }
        if x == RESULT || y == RESULT {
            self.keep(x);
            self.keep(y);
            return false;
        }
        let Layout { boxed, least, .. } = *self.layout(x.max(y));
        self.layout(x.min(y)).boxed |= boxed;
        self.has(x.min(y), least);
        let number = self.number(x.max(y));
        self.classes[number] = x.min(y);
        true
    }

    /// A value of one type becomes one of another. If it's a result with a value
    /// that the other can't have, then it's an error.
    fn flow(&mut self, types: &mut Types, a: Ty, b: Ty) {
        if payload(a).is_none() || payload(b).is_none() || !differ(types, a, b) {
            self.join(a, b);
        }
    }

    /// Note how many fields a record has, if the program makes one.
    fn has(&mut self, t: Ty, count: Option<u32>) {
        let class = self.class(t);
        let layout = self.layout(class);
        layout.least = match (layout.least, count) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }

    fn keep(&mut self, t: Ty) {
        if let Some(t) = leaf(t) {
            let t = self.class(t);
            self.layout(t).boxed = true;
        }
    }

    /// Follow every value through the program, and note how it uses fields.
    fn flows(&mut self, program: &[(usize, Ssa)], types: &mut Types, uses: &mut Uses) {
        let functions: FxHashMap<usize, &Ssa> = program.iter().map(|(id, f)| (*id, f)).collect();
        let constants: Vec<&Ssa> = program
            .iter()
            .map(|f| &f.1)
            .filter(|f| f.constant)
            .collect();
        for (_, f) in program {
            let ty = |v: Val| f.repr[v.index()].ty();
            if f.framed {
                // It passes its frame and its result between stacks as words.
                f.blocks[0].params().for_each(|p| self.keep(ty(p)));
                results(f).iter().for_each(|&v| self.keep(ty(v)));
            }
            for block in &f.blocks {
                if let End::Jump(to, args) = block.end {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        self.flow(types, ty(p), ty(x));
                    }
                }
            }
            let mut called = None;
            for &(v, inst) in &f.code {
                match inst {
                    Inst::Record(args) => {
                        let record = leaf(ty(v)).unwrap();
                        self.has(record, Some(narrow(args.len())));
                        for (i, &x) in f.args(args).iter().enumerate() {
                            uses.insert((record, narrow(i), ty(x), false));
                        }
                    }
                    // A constructor without fields has only a tag.
                    Inst::Literal(..) if is_record(ty(v)) => self.has(ty(v), Some(1)),
                    Inst::Field(x, i) => {
                        uses.insert((leaf(ty(x)).unwrap(), i, ty(v), true));
                    }
                    Inst::Read(list, ..) => {
                        self.item(ty(list), ty(v));
                    }
                    Inst::Store(to, _, x, _) => {
                        self.item(ty(to), ty(x));
                    }
                    Inst::Global(i) if i != 0 => {
                        let from = constants[usize::from(i) - 1];
                        self.flow(types, from.repr[results(from)[0].index()].ty(), ty(v));
                    }
                    Inst::Call(to, args) => {
                        let to = functions[&to.index()];
                        for (p, &x) in to.blocks[0].params().zip(f.args(args)) {
                            self.flow(types, to.repr[p.index()].ty(), ty(x));
                        }
                        self.flow(types, to.repr[results(to)[0].index()].ty(), ty(v));
                        called = Some(to);
                    }
                    Inst::Result(i) => {
                        let to = called.unwrap();
                        self.flow(types, to.repr[results(to)[wide(i)].index()].ty(), ty(v));
                    }
                    Inst::Host(op, args) => self.host(op, f, v, args),
                    _ => {}
                }
            }
        }
    }

    fn item(&mut self, list: Ty, x: Ty) {
        if let Some(t) = item(payload(list).unwrap_or(list)) {
            self.join(t, x);
        }
    }

    fn host(&mut self, op: Host, f: &Ssa, v: Val, args: Args) {
        let ty = |v: Val| f.repr[v.index()].ty();
        let args = f.args(args);
        match op {
            Host::Cons
            | Host::Concat
            | Host::Suffix
            | Host::Swap
            | Host::Append
            | Host::Sublist
            | Host::Sort
            | Host::SortNumbers
            | Host::Private => args.iter().for_each(|&x| {
                self.join(ty(x), ty(v));
            }),
            Host::SetWord => {
                self.join(ty(args[0]), ty(v));
                self.item(ty(v), ty(args[2]));
            }
            Host::RepeatWord => self.item(ty(v), ty(args[0])),
            Host::Flatten => self.item(ty(args[0]), ty(v)),
            Host::Array | Host::EqualWords | Host::EqualNumbers => {}
            // The routine reads a word.
            _ => {
                args.iter().for_each(|&x| self.keep(ty(x)));
                if v != Val::NONE {
                    self.keep(ty(v));
                }
            }
        }
    }

    /// Join the types of a field that come from one generic type. The checker
    /// can make a field before it knows the arguments.
    fn families(&mut self, uses: &[(Ty, u32, Ty, bool)], types: &mut Types) {
        let mut joined = true;
        while joined {
            joined = false;
            let mut parts: FxHashMap<_, Vec<Ty>> = FxHashMap::default();
            for &(record, i, t, _) in uses {
                let Some(leaf) = leaf(t) else { continue };
                let key = (self.class(record), i, depth(t), types.template(leaf));
                let others = parts.entry(key).or_default();
                for &other in &*others {
                    joined |= !differ(types, t, other) && self.join(t, other);
                }
                if !others.contains(&t) {
                    others.push(t);
                }
            }
        }
        let unknown = uses.iter().filter(|u| u.2 == RESULT);
        let unknown: FxHashSet<_> = unknown.map(|u| (self.class(u.0), u.1)).collect();
        for &(record, i, t, _) in uses {
            if depth(t) == 0 && unknown.contains(&(self.class(record), i)) {
                self.keep(t);
            }
        }
    }

    fn build(&mut self, t: Ty, fields: &FxHashMap<Ty, Vec<Field>>) {
        let class = self.class(t);
        if self.layout(class).state != State::Unseen {
            return;
        }
        self.layout(class).state = State::Open;
        let none = vec![];
        let types = fields.get(&class).unwrap_or(&none);
        for &t in types.iter().flat_map(|f| &f.read) {
            if let Some(part) = leaf(t).filter(|_| depth(t) == 0) {
                match self.layout(part).state {
                    State::Unseen => self.build(part, fields),
                    // One of them needs a pointer.
                    State::Open => self.layout(part).boxed = true,
                    State::Done => {}
                }
            }
        }
        let boxed = self.layout(class).boxed;
        self.place(class, types, boxed);
        if !boxed && self.layout(class).slots.len() > WORDS {
            self.place(class, types, true);
        }
        let layout = self.layout(class);
        layout.state = State::Done;
        if !layout.boxed && layout.slots.is_empty() {
            // A list needs items of some size.
            layout.slots.push(Repr::BOOL);
        }
        assert!(layout.slots.len() <= FIELDS, "a record has too many fields");
        // Prefer a pointer, which needs no instruction to change its type.
        let find = |test: fn(Ty) -> bool| layout.slots.iter().position(|r| test(r.ty()));
        layout.error = find(|t| managed(t) && payload(t).is_none())
            .or_else(|| find(|t| matches!(t, NAT | U8 | U16 | U32 | BOOL)));
    }

    fn place(&mut self, class: Ty, types: &[Field], boxed: bool) {
        let least = self.layout(class).least.unwrap_or(0);
        let mut slots = vec![];
        let mut fields = vec![];
        for (i, field) in (0..).zip(types) {
            let types = &field.read;
            let start = slots.len();
            let mut choices: Vec<Choice> = vec![];
            for &ty in types {
                // The value of a result can go where the result does.
                if types.iter().any(|&t| payload(t) == Some(ty)) {
                    continue;
                }
                let words = if depth(ty) == 0 {
                    self.words(ty)
                } else {
                    Few::of(&[Repr::of(ty)], Repr::WORD)
                };
                // In memory, variants of a record can share a word.
                let one = choices
                    .iter()
                    .find(|c| boxed && c.len == 1 && words.len() == 1);
                let at = one.map_or(slots.len(), |c| c.at);
                if one.is_none() {
                    slots.extend_from_slice(&words);
                }
                let len = words.len();
                choices.push(Choice { ty, at, len });
            }
            // A variant can have no such field, or one of another type.
            let all = match choices[..] {
                [one] => i < least && field.made.iter().all(|&t| fits(t, one.ty)),
                _ => false,
            };
            if !all {
                slots[start..].iter_mut().for_each(missing);
            }
            fields.push(choices);
        }
        let layout = self.layout(class);
        layout.boxed = boxed;
        layout.slots = slots;
        layout.fields = fields;
    }

    /// The layout of a record, or of a result with one, if it's plain fields.
    pub(super) fn flat(&self, t: Ty) -> Option<&Layout> {
        let t = payload(t).unwrap_or(t);
        let layout = is_record(t).then(|| self.record(t));
        layout.filter(|l| !l.boxed)
    }

    pub(super) fn record(&self, t: Ty) -> &Layout {
        &self.all[self.number(self.class(leaf(t).unwrap()))]
    }

    /// The word of a result that is negative if there is an error, and whether
    /// it comes before those of the record.
    pub(super) fn error(&self, t: Ty) -> (usize, bool) {
        let error = self.flat(t).and_then(|l| l.error);
        (error.unwrap_or(0), error.is_none())
    }

    /// What each word of a value holds.
    pub(super) fn words(&self, t: Ty) -> Few<Repr> {
        let Some(layout) = self.flat(t) else {
            return Few::of(&[self.whole(Repr::of(t))], Repr::WORD);
        };
        let mut words = Few::of(&layout.slots, Repr::WORD);
        if payload(t).is_some() {
            words.iter_mut().for_each(missing);
            match self.error(t) {
                (_, true) => words.insert_first(Repr::of(FAILED)),
                (i, false) if scalar(words[i].ty()) => {
                    words[i] = Repr::of(words[i].ty() + TRY);
                }
                _ => {}
            }
        }
        words
    }

    /// The type of a value that has one word.
    pub(super) fn whole(&self, r: Repr) -> Repr {
        let t = r.ty();
        let Some(record) = leaf(t) else {
            return r;
        };
        let slots = self.flat(record).map(|l| &l.slots[..]);
        let depth = depth(t);
        let one = |list| t - record - depth * STRIDE + list;
        let new = Repr::of(match (depth, slots) {
            (_, None) | (0, _) => self.normal(t),
            (1, Some([word])) if scalar(word.ty()) => one(word.ty() + STRIDE),
            // The word is an integer, or -1 for an error.
            (1, Some([word])) if !word.pointer() => one(INTS),
            (1, Some(slots)) if slots.len() > 1 => {
                let pointers = slots.iter().enumerate().filter(|s| s.1.pointer());
                packed(slots.len(), pointers.fold(0, |bits, (i, _)| bits | 1 << i))
            }
            // Every item is a pointer.
            _ => one(ROWS),
        });
        if r.is_borrowed() { new.borrowed() } else { new }
    }

    /// The words of a record that a value of this type goes to when it's stored as
    /// field `i`.
    pub(super) fn places(&self, record: &Layout, i: usize, t: Ty) -> Vec<Choice> {
        let Some(all) = record.fields.get(i) else {
            return vec![];
        };
        let t = self.normal(t);
        let fitting: Vec<_> = all.iter().filter(|c| fits(t, c.ty)).copied().collect();
        if !fitting.is_empty() {
            return fitting;
        }
        let similar = all.iter().filter(|c| kind(c.ty) == kind(t));
        similar.copied().collect()
    }

    /// The words that hold field `i` if it has this type.
    pub(super) fn place_of(&self, record: &Layout, i: usize, t: Ty) -> Choice {
        let t = self.normal(t);
        let all = &record.fields[i];
        let found = all.iter().find(|c| c.ty == t);
        *found
            .or_else(|| all.iter().find(|c| payload(c.ty) == Some(t)))
            .unwrap()
    }
}

/// Whether no value has both types. One of them can lack arguments that the
/// checker didn't know yet.
fn differ(types: &mut Types, a: Ty, b: Ty) -> bool {
    let (a, b) = (payload(a).unwrap_or(a), payload(b).unwrap_or(b));
    let unknown = |t: Ty| matches!(t, EMPTY | ROWS | NUM | FAILED | RESULT) || t > LAST;
    if a == b || unknown(a) || unknown(b) {
        return false;
    }
    if kind(a) != kind(b) {
        return true;
    }
    if let (Some(a), Some(b)) = (item(a), item(b)) {
        return differ(types, a, b);
    }
    if !is_record(a) {
        return false;
    }
    let template = types.template(a);
    if template != types.template(b) {
        return true;
    }
    (0..types.parameters(template)).any(|i| match (types.given(a, i), types.given(b, i)) {
        (Some(x), Some(y)) if a != template && b != template => differ(types, x, y),
        _ => false,
    })
}

/// The values that a function returns.
pub(super) fn results(f: &Ssa) -> &[Val] {
    let End::Return(args) = f.blocks.last().unwrap().end else {
        unreachable!("a function returns from its last block")
    };
    f.args(args)
}

/// What a value is to the machine: a number, a double, a record or another pointer.
fn kind(t: Ty) -> u8 {
    match payload(t).unwrap_or(t) {
        F64 => 1,
        t if scalar(t) => 0,
        t if is_record(t) => 2,
        _ => 3,
    }
}

/// Whether a field that the program reads as `to` can have been stored as `from`.
/// The builder gives a value the type that it had when it was made.
fn fits(from: Ty, to: Ty) -> bool {
    let (a, b) = (payload(from).unwrap_or(from), payload(to).unwrap_or(to));
    if a == b || a == FAILED || a > LAST {
        return true;
    }
    if scalar(a) || scalar(b) {
        return a == NUM && scalar(b)
            || matches!(a, U8..=BOOL) && a != F64 && matches!(b, INT..=NUM)
            || integer(a) && matches!(b, INT | NAT);
    }
    if is_record(a) && is_record(b) {
        return a == RESULT || b == RESULT;
    }
    if is_record(a) || is_record(b) {
        return false;
    }
    let bytes = |t| match t {
        TEXT => BYTES,
        TEXTS => BYTES + STRIDE,
        t => t,
    };
    let (a, b) = (bytes(a), bytes(b));
    let word = |t| (INT..=NUM).contains(&t) && !matches!(t, U8..=U32);
    a == b
        || a == EMPTY
        || b == EMPTY
        || a == ROWS && depth(b) > 1
        || b == ROWS && depth(a) > 1
        || match (inner(a), inner(b)) {
            (Some((x, m)), Some((y, n))) => m == n && word(x - STRIDE) && word(y - STRIDE),
            _ => false,
        }
}
