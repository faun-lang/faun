//! The methods that the compiler writes for a type: `equals`, `compare`,
//! `hash_into` and `inspect`. Numbers need no call. Each other type has its own instance.
use super::{Arg, DefId, Errors, Front, Value};
use crate::{
    check::{
        BOOL, BYTES, EMPTY, END_RECORD, ERRORS, FAILED, INT, INTS, LAST, NAT, NUMS, RECORD, TEXT,
        TRY, Ty, U64, integer, payload, scalar, word_equality,
    },
    index::Constructor,
    ssa::{Bin, Host, Inst, Val},
    standard::ty,
};
use faun_syntax::lex::Kind::{CallParen, Comma, Dot, Ident};

/// The definitions in the built-in file, by their position.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Derived {
    Equals,
    Compare,
    HashInto,
    Inspect,
}

impl Derived {
    pub(crate) const ALL: [Self; 4] = [Self::Equals, Self::Compare, Self::HashInto, Self::Inspect];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Equals => "equals",
            Self::Compare => "compare",
            Self::HashInto => "hash_into",
            Self::Inspect => "inspect",
        }
    }

    /// The method that the built-in file has at this definition.
    pub(super) fn of(def: DefId) -> Option<Self> {
        Self::ALL.get(def.index()).copied()
    }

    pub(super) fn definition(self) -> Option<DefId> {
        DefId::new(Self::ALL.iter().position(|&d| d == self)?)
    }
}

/// How `compare` counts its three results.
const EQUAL: i64 = 1;

impl<'a> Front<'a, '_> {
    /// `Shape.equals(a, b)` when the declaration supplies the method.
    pub(super) fn derived_function(&mut self, ty: Ty, name: &str, next: u16) -> Option<Value> {
        let methods = self.declared_type(ty)?;
        let derived = match name {
            "equals" if methods.equality => Derived::Equals,
            "compare" if methods.ordered => Derived::Compare,
            "inspect" if methods.printable => Derived::Inspect,
            _ => return None,
        };
        self.eat(CallParen)?;
        let v = self.expr(next)?;
        (self.types.template(v.1) == ty).then_some(())?;
        if derived != Derived::Inspect {
            self.eat(Comma)?;
        }
        self.derived_args(derived, v, next)
    }

    /// `v.equals(…)` and the other methods that every value has. `None` in the
    /// result if this is another method.
    #[expect(clippy::option_option, reason = "reading the argument can fail")]
    pub(super) fn derived_method(&mut self, v: Value, next: u16) -> Option<Option<Value>> {
        let tokens = &self.frame.tokens[self.frame.at..];
        if tokens[1].kind != Ident || tokens.get(2).is_none_or(|t| t.kind != CallParen) {
            return Some(None);
        }
        let name = tokens[1].text(self.frame.file.source);
        let Some(derived) = Derived::ALL.into_iter().find(|d| d.name() == name) else {
            return Some(None);
        };
        let t = self.types.template(v.1);
        let own = self.method_named(t, name).is_some();
        // The library declares how to hash or show a number or a list.
        let library = matches!(derived, Derived::HashInto | Derived::Inspect);
        if own || library && !self.writes(v.1) {
            return Some(None);
        }
        self.eat(Dot)?;
        self.expect([Ident, CallParen])?;
        self.derived_args(derived, v, next).map(Some)
    }

    fn derived_args(&mut self, derived: Derived, v: Value, next: u16) -> Option<Value> {
        if derived == Derived::Inspect {
            self.end_args()?;
            return Some((self.inspect(v)?, TEXT));
        }
        let other = self.expr(next)?;
        self.end_args()?;
        Some(match derived {
            Derived::Equals => (self.equal(v, other)?, BOOL),
            Derived::Compare => {
                let code = self.compare(v, other)?;
                self.order(code)?
            }
            Derived::HashInto | Derived::Inspect => self.hash_into(v, other)?,
        })
    }

    /// Whether the compiler writes `hash_into` for a type.
    fn writes(&mut self, t: Ty) -> bool {
        self.composite(t) || matches!(self.types.root(t), BOOL | INT)
    }

    fn hash_bool(&mut self, v: Val, hasher: Value) -> Option<Value> {
        let [zero, one] = [0, 1].map(|n| self.ssa.int(n));
        let word = self.ssa.select(v, one, zero, U64);
        self.hash_word(word, hasher)
    }

    /// The sign of an integer and then its magnitude.
    fn hash_int(&mut self, v: Val, hasher: Value) -> Option<Value> {
        let zero = self.ssa.int(0);
        let negative = self.ssa.binary(Bin::Lt, v, zero, BOOL);
        let hasher = self.hash_bool(negative, hasher)?;
        let opposite = self.ssa.binary(Bin::Sub, zero, v, INT);
        let magnitude = self.ssa.select(negative, opposite, v, NAT);
        self.hash_into((magnitude, NAT), hasher)
    }

    /// Whether a type has fields.
    pub(super) fn composite(&mut self, t: Ty) -> bool {
        let t = self.types.layout(t);
        matches!(t, FAILED | RECORD..=END_RECORD | TRY..=LAST)
    }

    /// The type of the values `Lt`, `Eq` and `Gt`.
    fn order_type(&mut self) -> Option<Ty> {
        let library = self.files[1..self.sources].iter().filter(|f| f.library);
        let found = library
            .flat_map(|f| &f.constructors)
            .find(|c| c.name == "Lt");
        let Some(c) = found else {
            return self.types.fail("compare needs the type Order");
        };
        Some(c.ty)
    }

    pub(super) fn order(&mut self, code: Val) -> Option<Value> {
        let t = self.order_type()?;
        // Its constructors come in the same order.
        let v = self.ssa.binary(Bin::To, code, code, t);
        // A pattern can test the word that it came from.
        self.known.push(((v, 0), code));
        Some((v, t))
    }

    /// Give two values of one type the same form.
    pub(super) fn alike(&mut self, a: Value, b: Value) -> Option<(Value, Value)> {
        let (a, b) = (self.materialize(a), self.materialize(b));
        let b = self.agree(a, b)?;
        let a = self.agree(b, a)?;
        Some((a, b))
    }

    /// The numbers of errors have no useful order.
    fn comparable_errors(&mut self, derived: Derived) -> Option<()> {
        // Comparing two errors can read fields that no pattern mentions.
        if self.files.iter().any(|f| f.erased_fields) {
            return None;
        }
        let mut sets = self.files[..self.sources]
            .iter()
            .flat_map(|f| &f.error_sets);
        if derived != Derived::Equals && sets.any(|s| s.len() > 1) {
            return self
                .types
                .fail("can't order or hash results with distinct errors");
        }
        Some(())
    }

    /// Whether two results that aren't both `Ok` have the same error.
    fn same_error(&mut self, a: Val, b: Val) -> Val {
        let [a, b] = [a, b].map(|v| self.failure(v).0);
        self.ssa.binary(Bin::Eq, a, b, BOOL)
    }

    /// A literal failure starts without a payload type. The other operand
    /// decides the layout of the values compared on the success path.
    fn compared_half(&mut self, v: Val, t: Ty) -> Val {
        match self.ssa.number(v) {
            Some(n @ ..0) => self.ssa.bind(Inst::Num(n), t),
            _ => v,
        }
    }

    /// Whether two results are equal if one is certainly `Ok`.
    fn equal_values(&mut self, a: Value, b: Value) -> Option<Val> {
        self.comparable_errors(Derived::Equals)?;
        let [a, b] = [self.boxed(a)?, self.boxed(b)?].map(|(v, t)| (self.compared_half(v, t), t));
        let [x, y] = [a.0, b.0].map(|v| self.succeeds(v, true));
        let both = self.ssa.binary(Bin::And, x, y, BOOL);
        let yes = self.ssa.start();
        let known = self.known.len();
        let (a, b) = (self.success(a)?, self.success(b)?);
        let same = self.equal(a, b)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let other = self.ssa.bind(Inst::Num(0), BOOL);
        Some(self.ssa.join(both, (yes, [same]), (no, [other]), [BOOL]))
    }

    /// Whether two values are equal, as a `Bool`.
    pub(super) fn equal(&mut self, a: Value, b: Value) -> Option<Val> {
        let (a, b) = self.alike(a, b)?;
        if let Some(left) = self.failed_with(a)
            && let Some(right) = self.failed_with(b)
        {
            return self.equal(left, right);
        }
        if [a, b].iter().any(|v| self.attempts.sure.contains(v)) {
            return self.equal_values(a, b);
        }
        if a.1 == FAILED || b.1 == FAILED {
            self.comparable_errors(Derived::Equals)?;
            self.unnamed((a.1 == b.1, false))?;
            return Some(self.same_error(a.0, b.0));
        }
        if self.carries(a)
            && self.carries(b)
            && let Some(errors) = self.either_errors(a, b)
            && errors != 0
        {
            let (a, b) = (self.boxed(a)?, self.boxed(b)?);
            self.types.unify(a.1, b.1)?;
            if let Some((_, t)) = self.carried(a.1)
                && self.payload(t) == Some(ERRORS)
            {
                return self.equal_pair(a, b, errors);
            }
        }
        self.equal_data(a, b)
    }

    fn equal_data(&mut self, a: Value, b: Value) -> Option<Val> {
        let (a, b) = (self.boxed(a)?, self.boxed(b)?);
        // An empty list takes the item type of the other one.
        let types = [
            if self.growing(a) { b.1 } else { a.1 },
            if self.growing(b) { a.1 } else { b.1 },
        ];
        let (a, b) = ((a.0, types[0]), (b.0, types[1]));
        let types = [a.1, b.1].map(|t| self.types.layout(t));
        if types.into_iter().any(scalar) || !self.composite(types[0]) && types[0] > LAST {
            return Some(self.arithmetic(Bin::Eq, a, b)?.0);
        }
        if types.contains(&EMPTY) {
            let sizes = [a.0, b.0].map(|v| self.bound(v));
            return Some(self.ssa.binary(Bin::Eq, sizes[0], sizes[1], BOOL));
        }
        if types[0] == TEXT {
            self.types.unify(types[1], TEXT)?;
            return Some(self.equal_words(a.0, b.0));
        }
        if matches!(types[0], INTS..=NUMS) || word_equality(types[0]) {
            let ty = self.types.common(a.1, b.1)?;
            if word_equality(ty) {
                return Some(self.equal_words(a.0, b.0));
            }
            return Some(self.ssa.host(Host::EqualNumbers, &[a.0, b.0], BOOL));
        }
        let (v, t) = self.call_derived(Derived::Equals, a, b)?;
        self.types.unify(t, BOOL)?;
        Some(v)
    }

    /// Compare part of a list where it is, as in `xs.keep(2) == ys`.
    fn equal_words(&mut self, a: Val, b: Val) -> Val {
        for (part, other) in [(a, b), (b, a)] {
            if let Some((list, start, count)) = self.ssa.part(part, true) {
                let args = [list, start, count, other];
                return self.ssa.host(Host::EqualPart, &args, BOOL);
            }
        }
        self.ssa.host(Host::EqualWords, &[a, b], BOOL)
    }

    /// All error sets share a layout. Only the tags of the two operands
    /// need equality on their fields.
    fn equal_pair(&mut self, a: Value, b: Value, errors: Errors) -> Option<Val> {
        let (value, first) = self.halves(a)?;
        let (other, second) = self.halves(b)?;
        let same = self.equal(value, other)?;
        let [e, f] = [first?.0, second?.0].map(|v| self.compared_half(v, TRY + ERRORS));
        let left = self.succeeds(e, true);
        let right = self.succeeds(f, true);
        let both = self.ssa.binary(Bin::And, left, right, BOOL);
        let yes = self.ssa.start();
        let known = self.known.len();
        let pairs = Pairs {
            a: e,
            b: f,
            u: ERRORS,
        };
        let all = self
            .constructors(ERRORS)
            .filter(|c| self.one_of(c.name).is_none_or(|bit| errors & bit != 0))
            .collect::<Vec<_>>();
        let test = self.derive_cases(Derived::Equals, pairs, ERRORS, &all)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let other = self.ssa.binary(Bin::Eq, left, right, BOOL);
        let same_error = self.ssa.join(both, (yes, [test.0]), (no, [other]), [BOOL]);
        Some(self.ssa.binary(Bin::And, same, same_error, BOOL))
    }

    /// 0, 1 or 2 if the first value is less, equal or greater.
    pub(super) fn compare(&mut self, a: Value, b: Value) -> Option<Val> {
        let (a, b) = self.alike(a, b)?;
        let (a, b) = (self.boxed(a)?, self.boxed(b)?);
        let types = [self.types.root(a.1), self.types.root(b.1)];
        let number = |t| integer(t) || t == BOOL;
        if types.into_iter().any(number) || self.types.undecided(types[0]) {
            return Some(self.arithmetic(Bin::Order, a, b)?.0);
        }
        let (v, t) = self.call_derived(Derived::Compare, a, b)?;
        self.types.unify(t, U64)?;
        Some(v)
    }

    /// The method that a type declares for an operator, if any.
    pub(super) fn own(&mut self, t: Ty, derived: Derived) -> Option<DefId> {
        let t = self.types.template(t);
        self.method_named(t, derived.name())
    }

    fn call_derived(&mut self, derived: Derived, a: Value, b: Value) -> Option<Value> {
        if derived == Derived::Equals {
            // Derived equality reads both operands with the same layout.
            if matches!(self.types.layout(a.1), RECORD..=END_RECORD)
                || matches!(self.types.layout(b.1), RECORD..=END_RECORD)
            {
                self.types.unify(a.1, b.1)?;
            }
            if let Some(own) = self.own(a.1, derived) {
                return self.invoke_values(own, &[a, b]);
            }
        }
        if derived != Derived::HashInto
            && let Some(own) = self.own(a.1, Derived::Compare)
        {
            let (v, t) = self.invoke_values(own, &[a, b])?;
            let order = self.order_type()?;
            self.types.unify(t, order)?;
            let code = self.case_of(v, order);
            if derived == Derived::Compare {
                return Some((self.word(code), U64));
            }
            let equal = self.ssa.int(EQUAL);
            return Some((self.ssa.binary(Bin::Eq, code, equal, BOOL), BOOL));
        }
        // Packed library modules can omit the methods of a type.
        if derived == Derived::Equals {
            let template = self.types.template(a.1);
            if self.declared_type(template).is_some_and(|m| !m.equality)
                && !self.home(template)?.in_library()
            {
                return self.types.fail("this type has no equals method");
            }
        }
        self.invoke_values(derived.definition()?, &[a, b])
    }

    pub(super) fn hash_into(&mut self, v: Value, hasher: Value) -> Option<Value> {
        let (v, t) = self.hashed(v, hasher)?;
        self.types.unify(t, hasher.1)?;
        Some((v, hasher.1))
    }

    fn hashed(&mut self, v: Value, hasher: Value) -> Option<Value> {
        let v = self.boxed(v)?;
        let t = self.types.fix(v.1)?;
        let owner = match self.types.root(t) {
            t if self.composite(t) => {
                if let Some(own) = self.own(t, Derived::HashInto) {
                    return self.invoke_values(own, &[v, hasher]);
                }
                return self.invoke_values(Derived::HashInto.definition()?, &[v, hasher]);
            }
            TEXT => ty::STR,
            BOOL => return self.hash_bool(v.0, hasher),
            INT => return self.hash_int(v.0, hasher),
            t if scalar(t) || self.types.undecided(t) => {
                let entry = self.numeric_entry(t, Derived::HashInto.name())?;
                let def = self.library_def(entry)?;
                return self.invoke_values(def, &[v, hasher]);
            }
            _ => ty::LIST,
        };
        let entry = crate::standard::lookup(owner, Derived::HashInto.name())?;
        let def = self.library_def(entry)?;
        self.invoke_values(def, &[v, hasher])
    }

    /// The body of a method that the compiler writes.
    pub(super) fn derive(&mut self, id: usize, derived: Derived) -> Option<Value> {
        let args = &self.args[self.instances[id].args()];
        let &[Arg::Data(owner), Arg::Data(u)] = args else {
            return None;
        };
        let result = self.instances[id].result;
        let out = match derived {
            Derived::Equals => BOOL,
            Derived::Compare => U64,
            Derived::HashInto | Derived::Inspect => u,
        };
        self.types.unify(result, out)?;
        let (a, b) = (Val::new(0), Val::new(1));
        let t = self.types.layout(owner);
        let u = self.types.layout(u);
        if derived == Derived::Inspect {
            return Some((self.derive_inspect(a, owner, b)?, TEXT));
        }
        if payload(t).is_some() {
            return self.derive_result(derived, (a, t), (b, u));
        }
        if matches!(t, RECORD..=END_RECORD) {
            let pairs = Pairs { a, b, u };
            return self.derive_record(derived, pairs, owner, t);
        }
        self.derive_list(derived, (a, t), (b, u))
    }

    /// Compare or hash values of a declared type.
    fn derive_record(&mut self, derived: Derived, pairs: Pairs, owner: Ty, t: Ty) -> Option<Value> {
        let template = self.types.template(t);
        if derived == Derived::Equals
            && let Some(list) = self.types.chain(t)
        {
            return self.derive_list(derived, (pairs.a, list), (pairs.b, list));
        }
        let all: Vec<_> = self.constructors(template).collect();
        if derived == Derived::Compare {
            self.ordered(t, all.is_empty())?;
        }
        if derived != Derived::HashInto && self.by_number(t, derived) {
            let (op, out) = match derived {
                Derived::Equals => (Bin::Eq, BOOL),
                _ => (Bin::Order, U64),
            };
            return Some((self.ssa.binary(op, pairs.a, pairs.b, out), out));
        }
        if all.is_empty() {
            let fields = self.fields(t)?.iter().enumerate();
            let fields: Vec<_> = fields.map(|(i, f)| (i, f.1)).collect();
            return self.derive_fields(derived, pairs, &fields);
        }
        self.derive_cases(derived, pairs, owner, &all)
    }

    /// Fail if values of a type have no order. A `plain` record has a declaration, but
    /// no type of its own.
    fn ordered(&mut self, t: Ty, plain: bool) -> Option<()> {
        let template = self.types.template(t);
        if self.declared_type(template).is_some_and(|m| !m.ordered) {
            return self.types.fail("this type has no compare method");
        }
        if plain || self.named_shape(t).is_some() {
            return self.types.fail("a record has no order");
        }
        Some(())
    }

    fn derive_result(&mut self, derived: Derived, a: Value, b: Value) -> Option<Value> {
        self.comparable_errors(derived)?;
        if derived == Derived::Equals
            && self.payload(a.1).is_some_and(|t| self.types.is_never(t))
            && self.payload(b.1).is_some_and(|t| self.types.is_never(t))
        {
            self.unnamed((true, false))?;
            return Some((self.same_error(a.0, b.0), BOOL));
        }
        let left = self.succeeds(a.0, true);
        if derived == Derived::HashInto {
            let error = self.hash_bool(left, b)?;
            let yes = self.ssa.start();
            let value = self.success(a)?;
            let ok = self.hash_into(value, error)?;
            let no = self.ssa.start();
            return self.join(left, (yes, ok), (no, error));
        }
        let right = self.succeeds(b.0, true);
        let both = self.ssa.binary(Bin::And, left, right, BOOL);
        let yes = self.ssa.start();
        let (x, y) = (self.success(a)?, self.success(b)?);
        let (same, ty) = if derived == Derived::Equals {
            (self.equal(x, y)?, BOOL)
        } else {
            (self.compare(x, y)?, U64)
        };
        let no = self.ssa.start();
        let other = if derived == Derived::Equals {
            self.unnamed((true, false))?;
            self.same_error(a.0, b.0)
        } else {
            // `Ok` comes before `Error`.
            self.order_of(right, left)
        };
        self.join(both, (yes, (same, ty)), (no, (other, ty)))
    }

    pub(super) fn order_of(&mut self, x: Val, y: Val) -> Val {
        self.ssa.binary(Bin::Order, x, y, U64)
    }

    /// The index of a constructor as a word. It can have the type of its value, and a
    /// block has to pass each parameter on as it is.
    fn word(&mut self, index: Val) -> Val {
        if self.ssa.ssa().repr[index.index()].ty() < RECORD {
            return index;
        }
        self.ssa.binary(Bin::To, index, index, U64)
    }

    fn hash_word(&mut self, word: Val, hasher: Value) -> Option<Value> {
        let t = self.types.template(hasher.1);
        let write = self.method_named(t, "write_u64")?;
        self.invoke_values(write, &[hasher, (word, U64)])
    }

    /// Compare or hash fields in order.
    fn derive_fields(
        &mut self,
        derived: Derived,
        pairs: Pairs,
        fields: &[(usize, Ty)],
    ) -> Option<Value> {
        let Some((&(i, t), rest)) = fields.split_first() else {
            return Some(match derived {
                Derived::Equals => (self.ssa.bind(Inst::Num(1), BOOL), BOOL),
                Derived::Compare => (self.ssa.int(EQUAL), U64),
                Derived::HashInto | Derived::Inspect => (pairs.b, pairs.u),
            });
        };
        let x = (self.field_of(pairs.a, i, t), t);
        if derived == Derived::HashInto {
            let hasher = self.hash_into(x, (pairs.b, pairs.u))?;
            let pairs = Pairs {
                b: hasher.0,
                u: hasher.1,
                ..pairs
            };
            return self.derive_fields(derived, pairs, rest);
        }
        let y = (self.field_of(pairs.b, i, t), t);
        let (first, ty, test) = if derived == Derived::Equals {
            let first = self.equal(x, y)?;
            (first, BOOL, first)
        } else {
            let first = self.compare(x, y)?;
            let equal = self.ssa.int(EQUAL);
            (first, U64, self.ssa.binary(Bin::Eq, first, equal, BOOL))
        };
        if rest.is_empty() {
            return Some((first, ty));
        }
        let yes = self.ssa.start();
        let known = self.known.len();
        let more = self.derive_fields(derived, pairs, rest)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        self.join(test, (yes, more), (no, (first, ty)))
    }

    fn derive_cases(
        &mut self,
        derived: Derived,
        pairs: Pairs,
        t: Ty,
        all: &[&'a Constructor<'a>],
    ) -> Option<Value> {
        if all.len() == 1 {
            return self.derive_case(derived, pairs, t, all[0]);
        }
        let x = self.case_of(pairs.a, t);
        if derived == Derived::HashInto {
            let word = self.word(x);
            let (b, u) = self.hash_word(word, (pairs.b, pairs.u))?;
            return self.derive_chain(derived, Pairs { b, u, ..pairs }, t, all);
        }
        let y = self.case_of(pairs.b, t);
        let test = self.ssa.binary(Bin::Eq, x, y, BOOL);
        let yes = self.ssa.start();
        let same = self.derive_chain(derived, pairs, t, all)?;
        let no = self.ssa.start();
        let other = if derived == Derived::Equals {
            (self.ssa.bind(Inst::Num(0), BOOL), BOOL)
        } else {
            (self.order_of(x, y), U64)
        };
        self.join(test, (yes, same), (no, other))
    }

    /// The fields of the constructor that a value has.
    fn derive_chain(
        &mut self,
        derived: Derived,
        pairs: Pairs,
        t: Ty,
        all: &[&'a Constructor<'a>],
    ) -> Option<Value> {
        let Some((c, rest)) = all.split_first() else {
            return self.derive_fields(derived, pairs, &[]);
        };
        if c.fields.is_empty() {
            return self.derive_chain(derived, pairs, t, rest);
        }
        let test = self.has_tag(pairs.a, c);
        let known = self.known.len();
        let yes = self.ssa.start();
        let same = self.derive_case(derived, pairs, t, c)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let other = self.derive_chain(derived, pairs, t, rest)?;
        self.join(test, (yes, same), (no, other))
    }

    fn derive_case(
        &mut self,
        derived: Derived,
        pairs: Pairs,
        t: Ty,
        c: &Constructor<'a>,
    ) -> Option<Value> {
        self.unpack(pairs.a, c)?;
        if derived != Derived::HashInto {
            self.unpack(pairs.b, c)?;
        }
        let mut args = self.parameters_of(c.ty, t)?;
        let fields = c.fields.iter().enumerate();
        let mut fields: Vec<_> = fields
            .map(|(i, &t)| Some((c.slot(i), self.schema(c.ty, t, None, &mut args)?)))
            .collect::<Option<_>>()?;
        if derived == Derived::Equals {
            // A number is quick to compare.
            fields.sort_by_key(|f| !scalar(f.1));
        }
        self.derive_fields(derived, pairs, &fields)
    }

    fn derive_list(&mut self, derived: Derived, a: Value, b: Value) -> Option<Value> {
        let [a, b] = [a, b].map(|(v, t)| (v, if t == TEXT { BYTES } else { t }));
        let (n, m) = (self.bound(a.0), self.bound(b.0));
        let zero = self.ssa.int(0);
        if derived == Derived::Equals {
            let same = self.ssa.binary(Bin::Eq, n, m, BOOL);
            let bound = self.ssa.select(same, n, zero, U64);
            let result = self.derive_items(a, b, bound, (same, BOOL), Self::equal)?;
            return Some((result, BOOL));
        }
        let bound = self.ssa.least(n, m);
        let item = self.item(a.1)?;
        if integer(self.types.root(item)) {
            return self.derive_numbers([a, b], [n, m], bound);
        }
        let start = (self.ssa.int(EQUAL), U64);
        let result = self.derive_items(a, b, bound, start, Self::compare)?;
        let equal = self.ssa.int(EQUAL);
        let test = self.ssa.binary(Bin::Eq, result, equal, BOOL);
        let sizes = self.order_of(n, m);
        Some((self.ssa.select(test, sizes, result, U64), U64))
    }

    /// Order two lists of numbers by the first that differ, or else by their sizes.
    fn derive_numbers(&mut self, lists: [Value; 2], sizes: [Val; 2], bound: Val) -> Option<Value> {
        let [zero, one] = [0, 1].map(|n| self.ssa.int(n));
        let (header, i) = self.ssa.loop_start(bound, zero, [(bound, U64)]);
        let [x, y] = lists.map(|list| self.read(list, i));
        let same = self.equal(x?, y?)?;
        let yes = self.ssa.start();
        let next = self.ssa.binary(Bin::Add, i, one, U64);
        let no = self.ssa.start();
        let arms = ((yes, [next, bound]), (no, [bound, i]));
        let step = self.ssa.join(same, arms.0, arms.1, [U64, U64]);
        self.ssa.loop_jump(header, step, [step + 1]);
        let at = i + 1;
        let differ = self.ssa.binary(Bin::Lt, at, bound, BOOL);
        let yes = self.ssa.start();
        let [x, y] = lists.map(|list| self.read(list, at));
        let order = self.compare(x?, y?)?;
        let no = self.ssa.start();
        let other = self.order_of(sizes[0], sizes[1]);
        Some((
            self.ssa.join(differ, (yes, [order]), (no, [other]), [U64]),
            U64,
        ))
    }

    /// Compare the items of two lists until some differ.
    fn derive_items(
        &mut self,
        a: Value,
        b: Value,
        bound: Val,
        start: Value,
        compare: impl Fn(&mut Self, Value, Value) -> Option<Val>,
    ) -> Option<Val> {
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let (header, i) = self.ssa.loop_start(bound, zero, [start]);
        let known = self.known.len();
        let left = self.read(a, i)?;
        let right = self.read(b, i)?;
        let result = compare(self, left, right)?;
        self.known.truncate(known);
        let same = self.ssa.binary(Bin::Eq, result, one, BOOL);
        let next = self.ssa.binary(Bin::Add, i, one, U64);
        let step = self.ssa.select(same, next, bound, U64);
        self.ssa.loop_jump(header, step, [result]);
        Some(i + 1)
    }
}

/// Two values of a type, or one and a hasher of type `u`.
#[derive(Clone, Copy)]
struct Pairs {
    a: Val,
    b: Val,
    u: Ty,
}

impl Front<'_, '_> {
    /// A comparison of values that aren't numbers.
    pub(super) fn ordering(&mut self, op: Bin, a: Value, b: Value) -> Option<Value> {
        let (code, expected, op) = match op {
            Bin::Eq => return Some((self.equal(a, b)?, BOOL)),
            Bin::Ne => (self.equal(a, b)?, 0, Bin::Eq),
            _ => (self.compare(a, b)?, EQUAL, op),
        };
        let expected = self.ssa.int(expected);
        Some((self.ssa.binary(op, code, expected, BOOL), BOOL))
    }
}
