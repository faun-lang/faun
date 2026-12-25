//! Generates random programs that always have correct types and always end.
//!
//! Start at [`generate`]. Each expression is built for a wanted type, from the
//! variables in scope, the library's table and the helpers that exist so far.
//!
//! A helper recurses only on a list, a tree or a count, which gets smaller at
//! each call. The value that a loop carries can't grow without bound. A number
//! is reduced at each step, and a list or a tree gains at most a few elements.

mod cells;
mod coverage;
mod digest;
mod effects;
mod exits;
mod forests;
mod generic;
mod helpers;
mod loops;
mod numbers;
mod patterns;
mod recursive_map;
mod states;
mod steps;
mod texts;

use std::collections::HashMap;

use crate::library::{Entry, Growth, Palette, Replaces, Slot, Types, any_entry};
use crate::program::{
    Arm, Binding, Declared, Expr, Kind, Line, Pattern, Program, SIZE, Statement, Ty,
    constructor_name, of_list,
};
use crate::rng::Rng;
use patterns::{Row, Taken};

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
    let palette = Palette {
        containers: rng.chance(35),
        floats: rng.chance(25),
        open: false,
    };
    let generator = Generator {
        rng,
        profile,
        palette,
        types: Vec::new(),
        signatures: Vec::new(),
        names: 0,
        deepest: 0,
        overwritten: HashMap::new(),
    };
    generator.program()
}

/// The parts of a helper that its callers need.
struct Signature {
    name: String,
    parameters: Vec<Parameter>,
    result: Ty,
    /// The depth of the nested loops that the helper runs.
    loops: usize,
    /// Whether it is generic.
    is_open: bool,
}

/// Whether no `Result` is written in `ty`: a value of one may have tags whose
/// row nothing says, and a generic helper's bounds need it.
fn has_plain_errors(ty: &Ty) -> bool {
    match ty {
        Ty::Result(_) | Ty::Fault => false,
        Ty::List(part) | Ty::Set(_, part) => has_plain_errors(part),
        Ty::Tuple(parts) | Ty::Record(parts) => parts.iter().all(has_plain_errors),
        Ty::Map(_, _, value) => has_plain_errors(value),
        _ => true,
    }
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
    palette: Palette,
    names: usize,
    /// The deepest nesting of loops so far in the definition being generated.
    deepest: usize,
    /// By list type.
    overwritten: HashMap<Ty, Overwritten>,
}

#[derive(Clone, Default)]
struct Scope {
    variables: Vec<(String, Ty)>,
    /// The `Nat` variables no larger than the program's size.
    small: Vec<String>,
    /// The variables whose types a signature writes.
    typed: Vec<String>,
    /// How many loops enclose this place.
    loops: usize,
    /// What the clause or the lambda around this place returns, where
    /// returning early keeps the program's work bounded.
    returns: Option<Ty>,
    /// Whether this place's value is a body's, a line's or a binding's, so
    /// that a block here may have a line that returns.
    is_line: bool,
}

impl Scope {
    /// Where a body returning a `ty` begins.
    fn returning(ty: &Ty) -> Self {
        Self {
            returns: Some(ty.clone()),
            is_line: true,
            ..Self::default()
        }
    }

    /// The same names, for an operand of what stands here.
    fn operand(&self) -> Self {
        let mut scope = self.clone();
        scope.is_line = false;
        scope
    }

    /// The same names, for what cannot return early: a guard, or the side
    /// of `&` and `|` that may not run.
    fn guard(&self) -> Self {
        let mut scope = self.operand();
        scope.returns = None;
        scope
    }

    fn with(&self, name: &str, ty: &Ty) -> Self {
        let mut scope = self.clone();
        scope.variables.push((name.to_owned(), ty.clone()));
        scope
    }

    fn with_typed(&self, name: &str, ty: &Ty) -> Self {
        let mut scope = self.with(name, ty);
        scope.typed.push(name.to_owned());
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
        scope.returns = None;
        scope.is_line = false;
        scope
    }
}

impl Generator {
    fn program(mut self) -> Program {
        self.declare_types();
        let helpers = self.helpers();
        let main = self.main();
        Program {
            types: self.types,
            helpers,
            main,
        }
    }

    fn name(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    fn types(&mut self) -> Types<'_> {
        Types {
            rng: &mut self.rng,
            declared: &self.types,
            palette: self.palette,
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
                    self.types().any(1)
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
                    value: value.typed(&self.types),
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
        let operand = &scope.operand();
        if let Some(made) = self.of_its_own(ty, operand, depth) {
            return made;
        }
        for _ in 0..3 {
            let made = match self.rng.weighted(&[20, 36, 12, 6, 8, 6, 7, 5, 6]) {
                0 => self.variable(ty, scope),
                1 => self.library(ty, operand, depth),
                2 => self.call(ty, operand, depth),
                3 => Some(self.condition(ty, scope, depth)),
                4 => Some(self.matched(ty, scope, depth)),
                5 => Some(self.block(ty, scope, depth)),
                6 => self.folded(ty, operand, depth),
                8 => self.looped(ty, operand, depth),
                _ => Some(self.constructed(ty, operand, depth)),
            };
            if let Some(made) = made {
                return made;
            }
        }
        self.constructed(ty, operand, depth)
    }

    /// Now and then, what only some types or places have: a number at an
    /// edge, a string with values in it, or a value an error returns past.
    fn of_its_own(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        if *ty == Ty::Nat && self.rng.chance(4) {
            return Some(self.wide_with_word(scope, depth));
        }
        if (ty.is_number() || *ty == Ty::Int) && self.rng.chance(6) {
            return self.near_edge(ty, scope);
        }
        if matches!(scope.returns, Some(Ty::Result(_))) && self.rng.chance(12) {
            return Some(self.tried(ty, scope, depth));
        }
        (*ty == Ty::Str && self.rng.chance(20)).then(|| self.template(scope, depth))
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
            Ty::Float(float) => return self.float(*float),
            Ty::Open => return Expr::least(ty, &self.types),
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
                    .map(|field| self.expr(field, scope, inner))
                    .collect(),
            ),
            Ty::Result(_) | Ty::Fault => self.tagged(ty, scope, inner),
            Ty::Named(declared) => {
                let variants = self.types[*declared].variants.len();
                let variant = if depth == 0 {
                    0
                } else {
                    self.rng.below(variants)
                };
                return self.variant(*declared, variant, scope, inner);
            }
            Ty::Map(..) | Ty::Set(..) => {
                let entries = self.expr(&ty.entries(), scope, inner);
                Kind::Apply(of_list(ty), vec![entries])
            }
        };
        Expr::new(ty.clone(), kind)
    }

    /// A `Result` or a fault.
    fn tagged(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Kind {
        let (name, field) = match ty {
            Ty::Result(value) if self.rng.chance(70) => ("Ok", &**value),
            Ty::Result(_) => ("Error", &Ty::Fault),
            _ if self.rng.chance(50) => return Kind::Construct("Bad".to_owned(), Vec::new()),
            _ => ("Worse", &Ty::Nat),
        };
        Kind::Construct(name.to_owned(), vec![self.expr(field, scope, depth)])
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
        for _ in 0..30 {
            let entry = any_entry(&mut self.rng);
            let Some(slots) = (entry.operands)(ty, &mut self.types()) else {
                continue;
            };
            if Self::is_allowed(entry, &slots, scope) && self.may_replace(entry, &slots) {
                let skips = ["({0} & {1})", "({0} | {1})"].contains(&entry.template);
                let guard = skips.then(|| scope.guard());
                let operands = slots
                    .iter()
                    .enumerate()
                    .map(|(at, slot)| {
                        let scope = guard.as_ref().filter(|_| at == 1).unwrap_or(scope);
                        let operand = self.operand(slot, scope, depth - 1);
                        if at == 0 && matches!(operand.ty, Ty::Result(_)) {
                            operand.typed(&self.types)
                        } else {
                            operand
                        }
                    })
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
        let patterns = (parameters.iter())
            .map(|parameter| self.total_pattern(parameter, "x"))
            .collect::<Vec<_>>();
        let taken = Taken {
            tys: parameters.to_vec(),
            typed: false,
        };
        inner = self.binding(&patterns, &taken, &inner);
        inner.returns = Some(result.clone());
        inner.is_line = true;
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
                let is_fitting = if signature.is_open {
                    let chosen = signature.result.chosen_for(ty);
                    chosen.map_or(signature.result == *ty, |chosen| has_plain_errors(&chosen))
                } else {
                    signature.result == *ty
                };
                is_fitting && scope.loops + signature.loops <= DEEPEST_LOOP
            })
            .collect();
        if fitting.is_empty() {
            return None;
        }
        let signature = &self.signatures[*self.rng.pick(&fitting)];
        let (name, parameters) = (signature.name.clone(), signature.parameters.clone());
        let (is_open, chosen) = (signature.is_open, signature.result.chosen_for(ty));
        self.deepest = self.deepest.max(scope.loops + signature.loops);
        let chosen = chosen.unwrap_or_else(|| self.any_choice());
        let operands = parameters
            .iter()
            .map(|parameter| match parameter {
                // No signature says what the open type is.
                Parameter::Value(ty) if is_open => self.expr(&ty.closed(&chosen), scope, depth - 1),
                Parameter::Value(ty) | Parameter::Carried(ty) => {
                    self.expr(ty, scope, depth - 1).bare()
                }
                Parameter::Fuel => self.count(scope, depth - 1),
            })
            .collect();
        Some(Expr::new(ty.clone(), Kind::Call(name, operands)))
    }

    /// A type for a generic helper to be called with.
    fn any_choice(&mut self) -> Ty {
        let ty = self.types().any(1);
        if has_plain_errors(&ty) { ty } else { Ty::Nat }
    }

    fn condition(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let (test, passed) = self.test(scope, depth - 1);
        let yes = self.expr(ty, &passed, depth - 1);
        let no = self.expr(ty, scope, depth - 1);
        Expr::new(
            ty.clone(),
            Kind::If(Box::new(test), Box::new(yes), Box::new(no)),
        )
    }

    fn block(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let mut scope = scope.clone();
        let mut lines = Vec::new();
        for _ in 0..=self.rng.below(3) {
            if scope.is_line && self.rng.chance(35) {
                let (leave, passed) = self.leave(&scope, depth - 1);
                lines.push(Line::Leave(leave));
                scope = passed;
            }
            let bound = self.types().any(2);
            let value = self.expr(&bound, &scope, depth - 1);
            let pattern = self.total_pattern(&bound, "b");
            let taken = Taken {
                tys: vec![bound],
                typed: false,
            };
            scope = self.binding(std::slice::from_ref(&pattern), &taken, &scope);
            lines.push(Line::Bind(Binding { pattern, value }));
        }
        let result = self.expr(ty, &scope, depth - 1);
        Expr::new(ty.clone(), Kind::Block(lines, Box::new(result)))
    }

    /// A match on a value in scope, or on one made for it.
    fn matched(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let value = self.matched_value(&scope.operand(), depth - 1);
        let typed = Self::is_typed(&value, scope);
        let taken = Taken {
            tys: vec![value.ty.clone()],
            typed,
        };
        let rows = self.rows(&taken, scope).into_iter();
        let arms = rows
            .map(
                |Row {
                     patterns,
                     is_guarded,
                 }| {
                    let inner = self.binding(&patterns, &taken, scope);
                    let guard = is_guarded
                        .then(|| self.expr(&Ty::Bool, &inner.guard(), (depth - 1).min(2)));
                    let [pattern] =
                        <[Pattern; 1]>::try_from(patterns).expect("one value is matched");
                    Arm {
                        pattern,
                        guard,
                        body: self.expr(ty, &inner, depth - 1),
                    }
                },
            )
            .collect();
        Expr::new(ty.clone(), Kind::Match(Box::new(value), arms))
    }

    /// A value in scope or a new one, to match on.
    fn matched_value(&mut self, scope: &Scope, depth: usize) -> Expr {
        if !scope.variables.is_empty() && self.rng.chance(65) {
            let (name, found) = self.rng.pick(&scope.variables);
            return Expr::var(name, found.clone());
        }
        let made = self.types().any(1);
        self.expr(&made, scope, depth).typed(&self.types)
    }

    /// Whether a signature writes the type of `value`.
    fn is_typed(value: &Expr, scope: &Scope) -> bool {
        match &value.kind {
            Kind::Call(..) => true,
            Kind::Var(name) => scope.typed.contains(name),
            _ => false,
        }
    }

    /// `scope` with the names `patterns` bind in what is taken.
    fn binding(&self, patterns: &[Pattern], taken: &Taken, scope: &Scope) -> Scope {
        let mut scope = scope.clone();
        for (pattern, ty) in patterns.iter().zip(&taken.tys) {
            for (name, ty) in patterns::bindings(pattern, ty, &self.types) {
                if taken.typed {
                    scope.typed.push(name.clone());
                }
                scope.variables.push((name, ty));
            }
        }
        scope
    }

    /// A fold over a list. [`Self::step`] limits how the carried value can
    /// grow.
    fn folded(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        if scope.loops >= DEEPEST_LOOP || matches!(ty, Ty::Fault) {
            return None;
        }
        let element = self.types().element();
        let mut source = Ty::list(element.clone());
        let mut each = vec![element];
        if self.palette.containers && self.rng.chance(30) {
            let container = self.types().container();
            let key = self.types().key(container);
            each = vec![key.clone()];
            source = Ty::set(container, key.clone());
            if self.rng.chance(60) {
                let value = self.types().any(1);
                each.push(value.clone());
                source = Ty::map(container, key, value);
            }
        }
        let is_list = matches!(source, Ty::List(_));
        let source = self.expr(&source, scope, depth - 1);
        let start = self.expr(ty, scope, depth - 1).typed(&self.types);
        let carried = self.name("a");
        let mut parameters = vec![Pattern::Bind(carried.clone())];
        let mut inner = self.enter_loop(scope);
        for each in each {
            let name = self.name("x");
            inner = inner.with(&name, &each);
            parameters.push(Pattern::Bind(name));
        }
        let body = self.step(ty, &carried, &inner, depth - 1);
        let template = if !is_list || self.rng.chance(80) {
            "{0}.fold({1}, {2})"
        } else {
            parameters.reverse();
            "{0}.fold_right({1}, {2})"
        };
        let step = Expr::new(ty.clone(), Kind::Lambda(parameters, Box::new(body)));
        Some(Expr::apply(ty.clone(), template, vec![source, start, step]))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::{Generator, Overwritten, Profile, Scope, generate};
    use crate::library::{Palette, Replaces, TABLES};
    use crate::program::{Expr, Kind, Program, SIZE, Ty};
    use crate::rng::Rng;
    use crate::shrink::children;

    /// What a program holds, and a text it then has.
    const SHAPES: [(&str, &str); 41] = [
        ("a status", "host.exit!(U8.wrap("),
        ("a deep tree", "(n * 300)"),
        ("a shared tree", "  s"),
        ("a kept element", "  l"),
        ("a held list grown", ").fold(l"),
        ("strings near the inline limit", "  q"),
        ("a short piece grown by one byte", ".append('!')"),
        ("a record taken apart", "{a: c"),
        ("a list open at its front", "[*"),
        ("a list open between its ends", ", *_, "),
        ("a string in a pattern", "\" then "),
        ("a character in a pattern", "'z'"),
        ("a range", "_.."),
        ("alternatives", " | "),
        ("a value matched and bound whole", "(w"),
        ("a part compared with a variable", ", =="),
        ("a clause with a guard", ")\n  if "),
        ("a return on a test", " return "),
        ("a return but for a test", " else return "),
        ("an error returned", ")? "),
        ("a test that binds names", "if (("),
        ("a string with values in it", "}\")"),
        ("a parameter taken apart", "|("),
        ("a map changed where it has a key", ".update_or("),
        ("sets joined", ".union("),
        ("a map in another value", "(Map("),
        ("a float that is no number", ".nan"),
        ("a float below zero", "(-0.0"),
        ("a float written out", ".to_fixed("),
        ("a fold that may fail", ".try_fold("),
        ("a map with a state", ".map_with_state("),
        ("a word written as bytes", ".to_be_bytes()"),
        ("a word read from bytes", ".of_le_bytes("),
        ("a list sorted by a key", ".sort_on("),
        ("windows", ".windows("),
        ("a checked difference", ".checked_sub("),
        ("a number either side of an edge", " % 2 == 0 then n + "),
        (
            "a number past two words",
            "340282366920938463463374607431768211456",
        ),
        ("states that call each other", "s1(k"),
        ("a helper of any type", "List(a)"),
        ("a word of a list's first bytes", ".of_be_bytes(e"),
    ];

    #[test]
    fn same_seed_gives_same_program() {
        assert_eq!(generate(41).render(), generate(41).render());
        assert_ne!(generate(41).render(), generate(42).render());
    }

    /// Each shape is in a few of the first programs at least.
    #[test]
    fn covers_each_shape_within_400_seeds() {
        let programs: Vec<Program> = (0..400).map(generate).collect();
        let rendered: Vec<String> = programs.iter().map(Program::render).collect();
        let rare: Vec<_> = SHAPES
            .into_iter()
            .map(|(shape, text)| {
                let having = rendered.iter().filter(|program| program.contains(text));
                (shape, having.count())
            })
            .filter(|(_, count)| *count < 3)
            .collect();
        assert!(rare.is_empty(), "too few programs have {rare:?}");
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
            palette: Palette::default(),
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
            TABLES
                .iter()
                .copied()
                .flatten()
                .any(|entry| entry.template == template && entry.replaces == Replaces::Element)
        };
        let here = match &expr.kind {
            Kind::Apply(template, operands) => {
                replacing(template) && operands.first().is_some_and(|first| first.ty == *list)
            }
            _ => false,
        };
        let parts = children(expr);
        here || parts.into_iter().any(|part| replaces_in(part, list))
    }
}
