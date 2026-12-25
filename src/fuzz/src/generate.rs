//! Generates random programs that always have correct types and always end.
//!
//! Start at [`generate`]. Each expression is built for a wanted type, from the
//! variables in scope, the library's table and the helpers that exist so far.
//!
//! A helper recurses only on a list, a tree or a count, which gets smaller at
//! each call. The value that a loop carries can't grow without bound. A number
//! is reduced at each step, and a list or a tree gains at most a few elements.

mod cells;
mod digest;
mod effects;
mod forests;
mod helpers;
mod numbers;
mod recursive_map;
mod steps;
mod texts;

use std::collections::HashMap;

use crate::library::{ENTRIES, Entry, Growth, Replaces, Slot, Types};
use crate::program::{
    Arm, Binding, Declared, Expr, Kind, Pattern, Program, SIZE, Statement, Ty, constructor_name,
};
use crate::rng::Rng;

/// Loops nest at most this deep, so a program's work is at most cubic in
/// its size.
const DEEPEST_LOOP: usize = 2;

/// Generates the program for `seed`. It's the same on every machine.
pub(crate) fn generate(seed: u64) -> Program {
    let mut forest = Rng::new(seed ^ 0x464f_5245_5354);
    if forest.chance(8) {
        return forests::generate(&mut forest);
    }
    let mut map = Rng::new(seed ^ 0x004d_4150_5452_4545);
    if map.chance(8) {
        return recursive_map::generate(&mut map);
    }
    let mut effect = Rng::new(seed ^ 0x4546_4645_4354);
    if effect.chance(8) {
        return effects::generate(&mut effect);
    }
    let mut rng = Rng::new(seed);
    let profile = if rng.chance(12) {
        Profile::Status
    } else {
        Profile::Printed
    };
    let mut generator = Generator {
        rng,
        profile,
        types: Vec::new(),
        signatures: Vec::new(),
        names: 0,
        deepest: 0,
        overwritten: HashMap::new(),
    };
    generator.declare_types();
    let helpers = generator.helpers();
    let main = generator.main();
    Program {
        types: generator.types,
        helpers,
        main,
    }
}

/// The parts of a helper that its callers need.
struct Signature {
    name: String,
    parameters: Vec<Parameter>,
    result: Ty,
    /// The depth of the nested loops that the helper runs.
    loops: usize,
}

#[derive(Clone, PartialEq, Eq)]
enum Parameter {
    Value(Ty),
    /// A count that the helper recurses on. Callers pass a small one.
    Fuel,
    /// A value that the helper changes at each step of its recursion, and then
    /// returns.
    Carried(Ty),
}

/// The kind of program to generate.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Profile {
    /// Prints the values it binds.
    Printed,
    /// Prints nothing, and exits with a status computed from every value it
    /// binds. The program is small enough for the 6502.
    Status,
}

/// Whether a program replaces elements in lists of a type. This is decided once
/// for each type, so that some list types are never written in place.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Overwritten {
    Never,
    Sometimes,
}

struct Generator {
    rng: Rng,
    profile: Profile,
    types: Vec<Declared>,
    signatures: Vec<Signature>,
    names: usize,
    /// The deepest nesting of loops so far in the definition being generated.
    deepest: usize,
    /// By list type.
    overwritten: HashMap<Ty, Overwritten>,
}

/// The value that a match examines.
struct Taken {
    ty: Ty,
    /// Whether the source declares the value's type, as it does for a helper's
    /// result. If so, the error type of a `Result` includes every tag.
    typed: bool,
}

#[derive(Clone, Default)]
struct Scope {
    variables: Vec<(String, Ty)>,
    /// The `Nat` variables no larger than the program's size.
    small: Vec<String>,
    /// How many loops enclose this place.
    loops: usize,
}

impl Scope {
    fn with(&self, name: &str, ty: &Ty) -> Self {
        let mut scope = self.clone();
        scope.variables.push((name.to_owned(), ty.clone()));
        scope
    }

    fn with_small(&self, name: &str) -> Self {
        let mut scope = self.with(name, &Ty::Nat);
        scope.small.push(name.to_owned());
        scope
    }

    fn inside_loop(&self) -> Self {
        let mut scope = self.clone();
        scope.loops += 1;
        scope
    }
}

impl Generator {
    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    const fn types(&mut self) -> Types<'_> {
        Types {
            rng: &mut self.rng,
            declared: self.types.len(),
        }
    }

    fn declare_types(&mut self) {
        let most = match self.profile {
            Profile::Printed => 4,
            Profile::Status => 3,
        };
        for index in 0..self.rng.below(most) {
            let variants = 1 + self.rng.below(5);
            let declared = if self.rng.chance(15) {
                vec![Vec::new(); variants]
            } else {
                (0..variants)
                    .map(|variant| self.fields(index, variant))
                    .collect()
            };
            self.types.push(Declared { variants: declared });
        }
    }

    /// Returns the types of a variant's fields. The first variant never
    /// contains the type itself. Other variants sometimes have many numbers, so
    /// that the program has wide values.
    fn fields(&mut self, declared: usize, variant: usize) -> Vec<Ty> {
        if variant > 0 && self.rng.chance(8) {
            let leaves = 5 + self.rng.below(10);
            return (0..leaves).map(|_| self.types().number()).collect();
        }
        let count = if variant == 0 {
            self.rng.below(3)
        } else {
            1 + self.rng.below(4)
        };
        (0..count)
            .map(|_| {
                if variant > 0 && self.rng.chance(35) {
                    self.holding(declared)
                } else {
                    Types {
                        rng: &mut self.rng,
                        declared,
                    }
                    .any(1)
                }
            })
            .collect()
    }

    /// The type of a field that contains the declared type itself, sometimes
    /// inside a record.
    fn holding(&mut self, declared: usize) -> Ty {
        let itself = Ty::Named(declared);
        if !self.rng.chance(10) {
            return itself;
        }
        let other = self.types().number();
        Ty::Record(vec![itself, other])
    }

    fn main(&mut self) -> Vec<Statement> {
        let mut scope = Scope::default().with_small(SIZE);
        let mut statements = Vec::new();
        let (count, depth) = match self.profile {
            Profile::Printed => (3 + self.rng.below(5), 4),
            Profile::Status => (2 + self.rng.below(4), 3),
        };
        for _ in 0..count {
            let scene = match self.rng.below(10) {
                0..=2 => self.shared_trees(&scope),
                3 => Some(self.kept_element(&scope)),
                4 => Some(self.appended_while_held(&scope)),
                5 => Some(self.inline_texts(&scope)),
                _ => None,
            };
            let scene = scene.unwrap_or_else(|| {
                let ty = self.types().any(2);
                let name = self.name("v");
                let value = self.worked(&ty, &scope, depth);
                cells::Scene::shown(name, value)
            });
            for (name, value) in scene.bindings {
                statements.push(Statement::Bind(Binding {
                    pattern: Pattern::Bind(name),
                    value,
                }));
            }
            for (name, ty) in scene.shown {
                if self.profile == Profile::Printed && self.rng.chance(85) {
                    statements.push(Statement::Print(Expr::var(&name, ty.clone())));
                }
                scope = scope.with(&name, &ty);
            }
        }
        if self.profile == Profile::Status {
            statements.push(Statement::Exit(self.digest_of(&scope.variables)));
        }
        statements
    }

    /// Returns whether the program may replace an element of a list of type
    /// `list`.
    fn may_overwrite(&mut self, list: &Ty) -> bool {
        if let Some(&overwritten) = self.overwritten.get(list) {
            return overwritten == Overwritten::Sometimes;
        }
        let overwritten = if self.rng.chance(50) {
            Overwritten::Sometimes
        } else {
            Overwritten::Never
        };
        self.overwritten.insert(list.clone(), overwritten);
        overwritten == Overwritten::Sometimes
    }

    /// An expression of type `ty`, nested at most `depth` deep.
    fn expr(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        if depth == 0 {
            return self.leaf(ty, scope);
        }
        if *ty == Ty::Nat && self.rng.chance(4) {
            return self.wide_with_word(scope, depth);
        }
        for _ in 0..3 {
            let made = match self.rng.weighted(&[20, 36, 12, 6, 8, 6, 7, 5]) {
                0 => self.variable(ty, scope),
                1 => self.library(ty, scope, depth),
                2 => self.call(ty, scope, depth),
                3 => Some(self.condition(ty, scope, depth)),
                4 => self.matched(ty, scope, depth),
                5 => Some(self.block(ty, scope, depth)),
                6 => self.folded(ty, scope, depth),
                _ => Some(self.constructed(ty, scope, depth)),
            };
            if let Some(made) = made {
                return made;
            }
        }
        self.constructed(ty, scope, depth)
    }

    /// Returns an expression that computes something, if a few tries find one.
    /// A constant or a name alone does not count.
    fn worked(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        for _ in 0..6 {
            let made = self.expr(ty, scope, depth);
            let works = match &made.kind {
                Kind::Number(_) | Kind::Truth(_) | Kind::Var(_) => false,
                Kind::List(parts)
                | Kind::Tuple(parts)
                | Kind::Record(parts)
                | Kind::Construct(_, parts) => !parts.is_empty(),
                _ => true,
            };
            if works {
                return made;
            }
        }
        self.expr(ty, scope, depth)
    }

    fn leaf(&mut self, ty: &Ty, scope: &Scope) -> Expr {
        let variable = if self.rng.chance(92) {
            self.variable(ty, scope)
        } else {
            None
        };
        variable.unwrap_or_else(|| self.constructed(ty, scope, 0))
    }

    fn variable(&mut self, ty: &Ty, scope: &Scope) -> Option<Expr> {
        let fitting: Vec<_> = scope
            .variables
            .iter()
            .filter(|(_, found)| found == ty)
            .collect();
        if fitting.is_empty() {
            return None;
        }
        let (name, _) = self.rng.pick(&fitting);
        Some(Expr::var(name, ty.clone()))
    }

    /// A value written out: a numeral, a list, a tuple or a constructor.
    fn constructed(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let inner = depth.saturating_sub(1);
        let kind = match ty {
            Ty::Nat | Ty::Int | Ty::Word(_) => Kind::Number(self.number(ty)),
            Ty::Bool => Kind::Truth(self.rng.chance(50)),
            Ty::Str => Kind::Text(self.text()),
            Ty::List(element) => return self.listed(element, scope, depth),
            Ty::Tuple(parts) => Kind::Tuple(
                parts
                    .iter()
                    .map(|part| self.expr(part, scope, inner))
                    .collect(),
            ),
            Ty::Record(fields) => Kind::Record(
                fields
                    .iter()
                    .map(|field| self.expr(field, scope, inner).bare())
                    .collect(),
            ),
            Ty::Result(value) if self.rng.chance(70) => {
                Kind::Construct("Ok".to_owned(), vec![self.expr(value, scope, inner)])
            }
            Ty::Result(_) => Kind::Construct(
                "Error".to_owned(),
                vec![self.expr(&Ty::Fault, scope, inner)],
            ),
            Ty::Fault if self.rng.chance(50) => Kind::Construct("Bad".to_owned(), Vec::new()),
            Ty::Fault => {
                Kind::Construct("Worse".to_owned(), vec![self.expr(&Ty::Nat, scope, inner)])
            }
            Ty::Named(declared) => {
                let variants = self.types[*declared].variants.len();
                let variant = if depth == 0 {
                    0
                } else {
                    self.rng.below(variants)
                };
                return self.variant(*declared, variant, scope, inner);
            }
        };
        Expr::new(ty.clone(), kind)
    }

    /// A list built to a length, or its elements written out.
    fn listed(&mut self, element: &Ty, scope: &Scope, depth: usize) -> Expr {
        let inner = depth.saturating_sub(1);
        if self.rng.chance(60) {
            return self.built(element, scope, inner);
        }
        let ty = Ty::list(element.clone());
        let length = if depth == 0 { 0 } else { self.rng.below(4) };
        if length == 0 {
            return Expr::least(&ty, &self.types);
        }
        let elements = (0..length).map(|_| self.expr(element, scope, inner));
        Expr::new(ty, Kind::List(elements.collect()))
    }

    /// A list built to a length: a range, a range mapped, or a repeat.
    fn built(&mut self, element: &Ty, scope: &Scope, depth: usize) -> Expr {
        let ty = Ty::list(element.clone());
        let count = self.count(scope, depth);
        let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![count.clone()]);
        if *element == Ty::Nat && self.rng.chance(50) {
            return range;
        }
        if scope.loops >= DEEPEST_LOOP || self.rng.chance(30) {
            let repeated = self.expr(element, scope, depth);
            return Expr::apply(ty, "List.repeat({0}, {1})", vec![repeated, count]);
        }
        let each = self.lambda(&[Ty::Nat], element, scope, depth);
        Expr::apply(ty, "{0}.map({1})", vec![range, each])
    }

    fn variant(&mut self, declared: usize, variant: usize, scope: &Scope, depth: usize) -> Expr {
        let fields = self.types[declared].variants[variant].clone();
        let fields = fields
            .iter()
            .map(|field| self.expr(field, scope, depth).bare())
            .collect();
        let name = constructor_name(declared, variant);
        Expr::new(Ty::Named(declared), Kind::Construct(name, fields))
    }

    fn library(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        for _ in 0..12 {
            let entry = &ENTRIES[self.rng.below(ENTRIES.len())];
            let Some(slots) = (entry.operands)(ty, &mut self.types()) else {
                continue;
            };
            if Self::is_allowed(entry, &slots, scope) && self.may_replace(entry, &slots) {
                let operands = slots
                    .iter()
                    .map(|slot| self.operand(slot, scope, depth - 1))
                    .collect();
                let made = Expr::apply(ty.clone(), entry.template, operands);
                return Some(self.kept_small(made));
            }
        }
        None
    }

    /// Returns whether a call of `entry` here keeps the program's work bounded.
    fn is_allowed(entry: &Entry, slots: &[Slot], scope: &Scope) -> bool {
        let loops = slots.iter().any(|slot| matches!(slot, Slot::Lambda(..)));
        if loops && scope.loops >= DEEPEST_LOOP {
            return false;
        }
        entry.growth == Growth::Same || scope.loops == 0
    }

    /// Returns whether `entry` may be called with `slots`. If it replaces an
    /// element of a list, the program must allow that for the type of the list.
    fn may_replace(&mut self, entry: &Entry, slots: &[Slot]) -> bool {
        match (entry.replaces, slots.first()) {
            (Replaces::Element, Some(Slot::Value(list))) => self.may_overwrite(list),
            _ => true,
        }
    }

    fn operand(&mut self, slot: &Slot, scope: &Scope, depth: usize) -> Expr {
        match slot {
            Slot::Value(ty) => self.expr(ty, scope, depth),
            Slot::Lambda(parameters, result) => self.lambda(parameters, result, scope, depth),
            Slot::Count => self.count(scope, depth),
            Slot::Index => self.index(scope, depth),
            Slot::Amount => self.amount(scope, depth),
        }
    }

    fn lambda(&mut self, parameters: &[Ty], result: &Ty, scope: &Scope, depth: usize) -> Expr {
        let mut inner = self.enter_loop(scope);
        let mut patterns = Vec::new();
        for parameter in parameters {
            let name = self.name("x");
            inner = inner.with(&name, parameter);
            patterns.push(Pattern::Bind(name));
        }
        let body = self.expr(result, &inner, depth);
        Expr::new(result.clone(), Kind::Lambda(patterns, Box::new(body)))
    }

    fn enter_loop(&mut self, scope: &Scope) -> Scope {
        let inner = scope.inside_loop();
        self.deepest = self.deepest.max(inner.loops);
        inner
    }

    fn call(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        let fitting: Vec<usize> = (0..self.signatures.len())
            .filter(|&index| {
                let signature = &self.signatures[index];
                signature.result == *ty && scope.loops + signature.loops <= DEEPEST_LOOP
            })
            .collect();
        if fitting.is_empty() {
            return None;
        }
        let signature = &self.signatures[*self.rng.pick(&fitting)];
        let (name, parameters) = (signature.name.clone(), signature.parameters.clone());
        self.deepest = self.deepest.max(scope.loops + signature.loops);
        let operands = parameters
            .iter()
            .map(|parameter| match parameter {
                Parameter::Value(ty) | Parameter::Carried(ty) => {
                    self.expr(ty, scope, depth - 1).bare()
                }
                Parameter::Fuel => self.count(scope, depth - 1),
            })
            .collect();
        Some(Expr::new(ty.clone(), Kind::Call(name, operands)))
    }

    fn condition(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let test = self.expr(&Ty::Bool, scope, depth - 1);
        let yes = self.expr(ty, scope, depth - 1);
        let no = self.expr(ty, scope, depth - 1);
        Expr::new(
            ty.clone(),
            Kind::If(Box::new(test), Box::new(yes), Box::new(no)),
        )
    }

    fn block(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let mut scope = scope.clone();
        let mut bindings = Vec::new();
        for _ in 0..=self.rng.below(3) {
            let bound = self.types().any(2);
            let name = self.name("b");
            let value = self.expr(&bound, &scope, depth - 1);
            scope = scope.with(&name, &bound);
            bindings.push(Binding {
                pattern: Pattern::Bind(name),
                value,
            });
        }
        let result = self.expr(ty, &scope, depth - 1);
        Expr::new(ty.clone(), Kind::Block(bindings, Box::new(result)))
    }

    /// A match on a variable in scope, or on an expression made for it.
    fn matched(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        let taken: Vec<_> = scope
            .variables
            .iter()
            .filter(|(_, found)| !matches!(found, Ty::Bool | Ty::Fault | Ty::Int | Ty::Str))
            .collect();
        let value = if !taken.is_empty() && self.rng.chance(65) {
            let (name, found) = self.rng.pick(&taken);
            Expr::var(name, found.clone())
        } else {
            let made = self.types().any(1);
            if matches!(made, Ty::Bool | Ty::Int | Ty::Str) {
                return None;
            }
            self.expr(&made, scope, depth - 1)
        };
        let typed = matches!(value.kind, Kind::Call(..));
        let taken = Taken {
            ty: value.ty.clone(),
            typed,
        };
        let arms = self.arms(&taken, ty, scope, depth - 1);
        Some(Expr::new(ty.clone(), Kind::Match(Box::new(value), arms)))
    }

    /// Returns arms that match a value of type `taken` and return a `ty`. They
    /// name the tags of a `Fault` only if the value's type is known to include
    /// them all.
    fn arms(&mut self, taken: &Taken, ty: &Ty, scope: &Scope, depth: usize) -> Vec<Arm> {
        let Taken { ty: taken, typed } = taken;
        let patterns = self.patterns(taken, *typed);
        let mut arms = Vec::new();
        let mut covered = true;
        for (pattern, total) in patterns {
            if !total && self.rng.chance(15) {
                covered = false;
                continue;
            }
            let inner = bound_by(&pattern, taken, &self.types, scope);
            let guard = self
                .rng
                .chance(15)
                .then(|| self.expr(&Ty::Bool, &inner, depth.min(2)));
            let body = self.expr(ty, &inner, depth);
            let ends = total && guard.is_none();
            covered &= guard.is_none();
            arms.push(Arm {
                pattern,
                guard,
                body,
            });
            if ends {
                return arms;
            }
        }
        if !covered || arms.is_empty() {
            arms.push(Arm {
                pattern: Pattern::Wildcard,
                guard: None,
                body: self.expr(ty, scope, depth),
            });
        }
        arms
    }

    /// Returns patterns that together cover `taken`. Each comes with whether it
    /// matches every value by itself.
    fn patterns(&mut self, taken: &Ty, typed: bool) -> Vec<(Pattern, bool)> {
        match taken {
            Ty::Nat | Ty::Word(_) => self.numerals(taken),
            Ty::Bool | Ty::Fault | Ty::Int | Ty::Str => vec![(Pattern::Wildcard, true)],
            Ty::List(_) => {
                let first = Pattern::Bind(self.name("e"));
                let rest = Pattern::Bind(self.name("t"));
                let front = Pattern::Front(Box::new(first), Box::new(rest));
                vec![(Pattern::Empty, false), (front, false)]
            }
            Ty::Tuple(parts) => {
                let parts = parts
                    .iter()
                    .map(|_| Pattern::Bind(self.name("c")))
                    .collect();
                vec![(Pattern::Tuple(parts), true)]
            }
            Ty::Record(fields) => {
                let fields = fields
                    .iter()
                    .map(|_| Pattern::Bind(self.name("c")))
                    .collect();
                vec![(Pattern::Record(fields), true)]
            }
            Ty::Result(_) => self.outcomes(typed),
            Ty::Named(declared) => {
                let variants = self.types[*declared].variants.clone();
                let single = variants.len() == 1;
                (0..variants.len())
                    .map(|variant| {
                        let fields = variants[variant]
                            .iter()
                            .map(|_| Pattern::Bind(self.name("f")))
                            .collect();
                        let name = constructor_name(*declared, variant);
                        (Pattern::Construct(name, fields), single)
                    })
                    .collect()
            }
        }
    }

    /// Returns a few numerals, then a name that matches every other number. The
    /// caller can leave out arms for the numerals, and the match still covers
    /// everything.
    fn numerals(&mut self, taken: &Ty) -> Vec<(Pattern, bool)> {
        let mut numerals: Vec<u128> = (0..=self.rng.below(3))
            .map(|_| self.number(taken))
            .collect();
        numerals.sort_unstable();
        numerals.dedup();
        let mut patterns: Vec<_> = numerals
            .into_iter()
            .map(|numeral| (Pattern::Number(numeral), false))
            .collect();
        patterns.push((Pattern::Bind(self.name("m")), true));
        patterns
    }

    fn outcomes(&mut self, typed: bool) -> Vec<(Pattern, bool)> {
        let construct = |name: &str, fields| Pattern::Construct(name.to_owned(), fields);
        let ok = construct("Ok", vec![Pattern::Bind(self.name("k"))]);
        if !typed || self.rng.chance(50) {
            return vec![
                (ok, false),
                (construct("Error", vec![Pattern::Wildcard]), false),
            ];
        }
        let worse = construct("Worse", vec![Pattern::Bind(self.name("w"))]);
        let bad = construct("Bad", Vec::new());
        vec![
            (ok, false),
            (construct("Error", vec![bad]), false),
            (construct("Error", vec![worse]), false),
        ]
    }

    /// A fold over a list. [`Self::step`] limits how the carried value can
    /// grow.
    fn folded(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        if scope.loops >= DEEPEST_LOOP || matches!(ty, Ty::Fault) {
            return None;
        }
        let element = self.types().element();
        let list = self.expr(&Ty::list(element.clone()), scope, depth - 1);
        let start = self.expr(ty, scope, depth - 1).typed(&self.types);
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &element);
        let body = self.step(ty, &carried, &inner, depth - 1);
        let mut parameters = vec![Pattern::Bind(carried), Pattern::Bind(each)];
        let template = if self.rng.chance(80) {
            "{0}.fold({1}, {2})"
        } else {
            parameters.reverse();
            "{0}.fold_right({1}, {2})"
        };
        let step = Expr::new(ty.clone(), Kind::Lambda(parameters, Box::new(body)));
        Some(Expr::apply(ty.clone(), template, vec![list, start, step]))
    }
}

/// `scope` with the names `pattern` binds in a value of type `taken`.
fn bound_by(pattern: &Pattern, taken: &Ty, types: &[Declared], scope: &Scope) -> Scope {
    match (pattern, taken) {
        (Pattern::Bind(name), _) => scope.with(name, taken),
        (Pattern::Tuple(parts), Ty::Tuple(tys)) | (Pattern::Record(parts), Ty::Record(tys)) => {
            bound_by_all(parts, tys, types, scope)
        }
        (Pattern::Front(first, rest), Ty::List(element)) => {
            bound_by(rest, taken, types, &bound_by(first, element, types, scope))
        }
        (Pattern::Construct(name, fields), Ty::Result(value)) if name == "Ok" => {
            bound_by_all(fields, std::slice::from_ref(value), types, scope)
        }
        (Pattern::Construct(name, fields), Ty::Result(_)) if name == "Error" => {
            bound_by_all(fields, &[Ty::Fault], types, scope)
        }
        (Pattern::Construct(name, fields), Ty::Fault) if name == "Worse" => {
            bound_by_all(fields, &[Ty::Nat], types, scope)
        }
        (Pattern::Construct(name, fields), Ty::Named(declared)) => {
            let variants = &types[*declared].variants;
            let variant = (0..variants.len())
                .find(|&variant| constructor_name(*declared, variant) == *name)
                .expect("a constructor of the type");
            bound_by_all(fields, &variants[variant], types, scope)
        }
        _ => scope.clone(),
    }
}

fn bound_by_all(patterns: &[Pattern], tys: &[Ty], types: &[Declared], scope: &Scope) -> Scope {
    patterns
        .iter()
        .zip(tys)
        .fold(scope.clone(), |scope, (pattern, ty)| {
            bound_by(pattern, ty, types, &scope)
        })
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::{Generator, Overwritten, Profile, Scope, generate};
    use crate::library::{ENTRIES, Replaces};
    use crate::program::{Expr, Kind, Program, SIZE, Ty};
    use crate::rng::Rng;

    #[test]
    fn same_seed_gives_same_program() {
        assert_eq!(generate(41).render(), generate(41).render());
        assert_ne!(generate(41).render(), generate(42).render());
    }

    #[test]
    fn covers_each_shape_within_200_seeds() {
        let programs: Vec<Program> = (0..200).map(generate).collect();
        let rendered: Vec<String> = programs.iter().map(Program::render).collect();
        let shapes = [
            ("a status", "host.exit!(U8.wrap("),
            ("a deep tree", "(n * 300)"),
            ("a shared tree", "  s"),
            ("a kept element", "  l"),
            ("a held list grown", ").fold(l"),
            ("strings near the inline limit", "  q"),
            ("a short piece grown by one byte", ".append('!')"),
            ("a record taken apart", "{a: c"),
        ];
        for (shape, text) in shapes {
            let count = rendered
                .iter()
                .filter(|program| program.contains(text))
                .count();
            assert!(count >= 3, "{count} programs have {shape}");
        }
        let one_variant = programs
            .iter()
            .filter(|program| program.types.iter().any(|ty| ty.variants.len() == 1));
        assert!(one_variant.count() >= 3);
    }

    #[test]
    fn never_replaces_in_a_list_type_ruled_out() {
        let ruled_out = Ty::list(Ty::Nat);
        let mut generator = Generator {
            rng: Rng::new(5),
            profile: Profile::Printed,
            types: Vec::new(),
            signatures: Vec::new(),
            names: 0,
            deepest: 0,
            overwritten: HashMap::from([(ruled_out.clone(), Overwritten::Never)]),
        };
        let scope = Scope::default().with_small(SIZE);
        for _ in 0..300 {
            let made = generator.expr(&ruled_out, &scope, 4);
            assert!(!replaces_in(&made, &ruled_out), "{made:?}");
        }
    }

    fn replaces_in(expr: &Expr, list: &Ty) -> bool {
        let replacing = |template: &str| {
            ENTRIES
                .iter()
                .any(|entry| entry.template == template && entry.replaces == Replaces::Element)
        };
        let (here, parts): (bool, Vec<&Expr>) = match &expr.kind {
            Kind::Apply(template, operands) => (
                replacing(template) && operands.first().is_some_and(|first| first.ty == *list),
                operands.iter().collect(),
            ),
            Kind::Call(_, parts)
            | Kind::Tuple(parts)
            | Kind::Record(parts)
            | Kind::List(parts)
            | Kind::Construct(_, parts) => (false, parts.iter().collect()),
            Kind::If(test, yes, no) => (false, vec![test, yes, no]),
            Kind::Match(value, arms) => (
                false,
                std::iter::once(&**value)
                    .chain(
                        arms.iter()
                            .flat_map(|arm| arm.guard.iter().chain([&arm.body])),
                    )
                    .collect(),
            ),
            Kind::Block(bindings, result) => (
                false,
                bindings
                    .iter()
                    .map(|binding| &binding.value)
                    .chain([&**result])
                    .collect(),
            ),
            Kind::Lambda(_, body) => (false, vec![body]),
            Kind::Number(_) | Kind::Truth(_) | Kind::Text(_) | Kind::Var(_) => (false, Vec::new()),
        };
        here || parts.into_iter().any(|part| replaces_in(part, list))
    }
}
