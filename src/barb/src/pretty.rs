//! Prints a program as text.

mod facts;

use std::fmt::Write;

use super::model::{Body, ConstId, Expr, ExprId, FnId, Range, Symbol, TypeId};
use super::program::Program;
use super::{Facts, Operation, Optimized, SequenceOperation, TagConversion};

#[derive(Clone, Copy, PartialEq, Eq)]
enum IntrinsicTraversal {
    IncludeBodies,
    SkipBodies,
}

/// What to show of a program.
#[derive(Clone, Copy, Debug)]
pub struct Rendering<'a> {
    /// Only these definitions, or `None` for the whole program.
    pub functions: Option<&'a [FnId]>,
    pub detail: Detail<'a>,
}

/// How much to show of each definition.
#[derive(Clone, Copy, Debug)]
pub enum Detail<'a> {
    /// Its code.
    Code,
    /// The name of the operation if the optimizer recognized the definition as
    /// one, and its code otherwise.
    Operations(&'a Optimized),
    /// The same, with the facts that the optimizer found.
    Facts(&'a Optimized),
}

impl<'a> Detail<'a> {
    const fn operations(self) -> Option<&'a Facts> {
        match self {
            Self::Code => None,
            Self::Operations(optimized) | Self::Facts(optimized) => Some(optimized.facts()),
        }
    }

    const fn notes(self) -> Option<&'a Optimized> {
        match self {
            Self::Code | Self::Operations(_) => None,
            Self::Facts(optimized) => Some(optimized),
        }
    }
}

impl Program {
    /// The whole program as text: its types, then its functions.
    #[must_use]
    pub fn render(&self) -> String {
        self.render_with(Rendering {
            functions: None,
            detail: Detail::Code,
        })
    }

    #[must_use]
    pub fn render_with(&self, Rendering { functions, detail }: Rendering<'_>) -> String {
        let mut out = String::new();
        let Some(functions) = functions else {
            self.render_types(detail, &mut out);
            self.render_shown(detail, &mut out);
            return out;
        };
        for &id in functions {
            if !out.is_empty() {
                out.push('\n');
            }
            self.render_function(id, detail, &mut out);
        }
        out
    }

    /// Returns the functions called `name`, with or without the words before it
    /// that mark an entry.
    #[must_use]
    pub fn functions_named(&self, name: &str) -> Vec<FnId> {
        (0..self.functions().len())
            .map(FnId::at)
            .filter(|&id| {
                let own = self.name(self.function(id).name);
                own == name || own.rsplit(' ').next() == Some(name)
            })
            .collect()
    }

    fn render_types(&self, detail: Detail<'_>, out: &mut String) {
        for id in (0..self.types().len()).map(TypeId::at) {
            if self.type_(id).is_inline() {
                continue;
            }
            self.render_type(id, out);
            if let Some(notes) = detail.notes() {
                for line in notes.facts().field_summary(self, id) {
                    let _ = writeln!(out, "  # {line}");
                }
            }
        }
    }

    /// Renders the definitions that [`Self::shown`] chooses, then names the
    /// others.
    fn render_shown(&self, detail: Detail<'_>, out: &mut String) {
        let mut hidden = Vec::new();
        for (at, shown) in self.shown(detail.operations()).into_iter().enumerate() {
            let id = FnId::at(at);
            if shown {
                out.push('\n');
                self.render_function(id, detail, out);
            } else {
                hidden.push(self.name(self.function(id).name));
            }
        }
        if !hidden.is_empty() {
            let _ = writeln!(
                out,
                "\n# Helpers used only inside recognized operations: {}",
                hidden.join(", ")
            );
        }
    }

    /// Returns whether to render each definition. A definition that the entry
    /// reaches only through the body of a recognized operation is left out,
    /// because a target with an instruction for the operation never uses it.
    fn shown(&self, facts: Option<&Facts>) -> Vec<bool> {
        let count = self.functions().len();
        // A program that is still being built has no entry.
        let Some(entry) = self.entry else {
            return vec![true; count];
        };
        let through = self.reached(entry, facts, IntrinsicTraversal::IncludeBodies);
        let around = self.reached(entry, facts, IntrinsicTraversal::SkipBodies);
        through
            .iter()
            .zip(around)
            .map(|(&through, around)| around || !through)
            .collect()
    }

    /// Returns whether `entry` reaches each definition. `intrinsics` says
    /// whether to follow the bodies of recognized operations.
    fn reached(
        &self,
        entry: FnId,
        facts: Option<&Facts>,
        intrinsics: IntrinsicTraversal,
    ) -> Vec<bool> {
        let mut reached = vec![false; self.functions().len()];
        let mut waiting = vec![entry];
        while let Some(id) = waiting.pop() {
            if std::mem::replace(&mut reached[id.index()], true) {
                continue;
            }
            if intrinsics == IntrinsicTraversal::SkipBodies
                && self.operation_name(id, facts).is_some()
            {
                continue;
            }
            let Some(body) = self.function(id).body() else {
                continue;
            };
            waiting.extend(super::walk::within(self, body).filter_map(
                |expr| match self.expr(expr) {
                    Expr::Call(called, _) => Some(called),
                    _ => None,
                },
            ));
        }
        reached
    }

    fn render_type(&self, id: TypeId, out: &mut String) {
        let ctors: Vec<String> = self
            .ctors(id)
            .iter()
            .map(|ctor| {
                let names = self.field_names(ctor);
                let fields: Vec<String> = self
                    .types_of(ctor.fields)
                    .iter()
                    .zip(names)
                    .map(|(field, name)| {
                        let ty = self.name(self.type_(*field).name);
                        name.map_or_else(|| ty.to_owned(), |name| format!("{name}: {ty}"))
                    })
                    .collect();
                if fields.is_empty() {
                    self.name(ctor.name).to_owned()
                } else {
                    format!("{}({})", self.name(ctor.name), fields.join(", "))
                }
            })
            .collect();
        let name = self.name(self.type_(id).name);
        let _ = if ctors.is_empty() {
            writeln!(out, "{name}")
        } else {
            writeln!(out, "{name} = {}", ctors.join(" | "))
        };
    }

    fn render_function(&self, id: FnId, detail: Detail<'_>, out: &mut String) {
        let notes = detail.notes();
        let function = self.function(id);
        let params: Vec<String> = self
            .parameter_names(id)
            .zip(self.params(id))
            .map(|(name, type_)| format!("{name}: {}", self.name(self.type_(*type_).name)))
            .collect();
        let _ = write!(
            out,
            "{}({}) -> {} =",
            self.name(function.name),
            params.join(", "),
            self.name(self.type_(function.result).name)
        );
        let operation = self.operation_name(id, detail.operations());
        let body = function.body();
        match (&operation, body) {
            (Some(op), _) => {
                let _ = writeln!(out, " <{op}>");
            }
            (None, None) => out.push_str(" <external>\n"),
            (None, Some(_)) => out.push('\n'),
        }
        if let Some(analysis) = notes {
            analysis.write_facts(id, out);
        }
        if let (None, Some(body)) = (operation, body) {
            let locals = self.parameter_names(id).map(str::to_owned).collect();
            BodyPrinter {
                program: self,
                locals,
                out,
                notes: notes.map(Optimized::facts),
                floats: notes.map(Optimized::float_ranges),
            }
            .body(body, 1);
        }
    }

    /// Returns the name of the operation that the definition computes, if it's
    /// recognized as one. Without `facts`, only float operations have names.
    fn operation_name(&self, id: FnId, facts: Option<&Facts>) -> Option<String> {
        if let Some(float) = self.function(id).float {
            return Some(float.to_string());
        }
        if let Some(format) = self.function(id).truncation {
            return Some(format!("{format} truncate"));
        }
        let facts = facts?;
        if let Some(rotation) = facts.rotation(id) {
            return Some(format!("rotate left {}", rotation.bits));
        }
        if let Some(count) = facts.bit_count(id) {
            return Some(count.to_string());
        }
        if let Some(conversion) = facts.tag_conversion(id) {
            return Some(match conversion {
                TagConversion::Number => "number of case".to_owned(),
                TagConversion::Constructor { named, .. } => format!("case below {named}"),
                TagConversion::Natural => "same number".to_owned(),
                TagConversion::Same { .. } => "same case".to_owned(),
            });
        }
        if let Some(operation) = facts.operation(id) {
            return Some(arithmetic_name(operation).to_owned());
        }
        let name = match facts.sequence_operation(id)? {
            SequenceOperation::Length => "length",
            SequenceOperation::ReverseOnto => "reverse onto",
            SequenceOperation::Prepend => "prepend",
            SequenceOperation::Append => "append",
            SequenceOperation::Drop => "drop",
            SequenceOperation::Take => "take",
            SequenceOperation::Replace => "replace",
        };
        Some(name.to_owned())
    }

    /// Prints a constant as the number, text or constructor it represents.
    /// Other constants are shown by their size or type.
    pub(super) fn render_known(&self, value: ConstId) -> String {
        let known = self.constant(value);
        match known.view() {
            super::ConstantView::Natural(number) => number.to_biguint().to_string(),
            super::ConstantView::Spine(spine) => {
                if let Some(run) = spine.to_bytes()
                    && let Ok(text) = std::str::from_utf8(&run)
                {
                    return format!("{text:?}");
                }
                format!("<{} bytes>", known.encoded().len())
            }
            super::ConstantView::Constructor(view)
                if self.fields(view.constructor()).is_empty() =>
            {
                self.name(self.ctor(view.constructor()).name).to_owned()
            }
            super::ConstantView::Constructor(_) => {
                format!("<{}>", self.name(self.type_(known.owner()).name))
            }
        }
    }
}

// The names of the locals in scope. They are stored here, and not derived while
// printing, so that replacing a local with a literal doesn't change the names
// of later ones.
struct BodyPrinter<'a> {
    program: &'a Program,
    locals: Vec<String>,
    notes: Option<&'a Facts>,
    floats: Option<&'a super::float_ranges::FloatRanges>,
    out: &'a mut String,
}

impl BodyPrinter<'_> {
    fn body(&mut self, body: Body, depth: usize) {
        let pad = "  ".repeat(depth);
        let base = self.locals.len();
        for &id in self.program.bindings(body.bindings) {
            if let Expr::Static(value) = self.program.expr(id)
                && let super::ConstantView::Natural(number) = self.program.constant(value).view()
                && let Ok(number) = number.try_u64()
            {
                self.locals.push(number.to_string());
                continue;
            }
            let name = format!("v{}", self.locals.len());
            let _ = write!(self.out, "{pad}{name} = ");
            self.expression(id, depth);
            self.locals.push(name);
        }
        self.out.push_str(&pad);
        self.expression(body.tail, depth);
        self.locals.truncate(base);
    }

    fn expression(&mut self, id: ExprId, depth: usize) {
        let program = self.program;
        match program.expr(id) {
            Expr::Atom(atom) => self.out.push_str(&self.locals[atom.0.index()]),
            Expr::Con(ctor, args) => self.call(program.ctor(ctor).name, args),
            Expr::Call(function, args) => self.call(program.function(function).name, args),
            Expr::Static(value) => self.out.push_str(&program.render_known(value)),
            Expr::Match(scrutinee, arms) => {
                let _ = writeln!(self.out, "match {}", self.locals[scrutinee.0.index()]);
                for arm in program.arms(arms) {
                    let base = self.locals.len();
                    let name = program.name(program.ctor(arm.ctor).name);
                    let pad = "  ".repeat(depth + 1);
                    let _ = write!(self.out, "{pad}{name}");
                    for _ in program.fields(arm.ctor) {
                        self.locals.push(format!("v{}", self.locals.len()));
                    }
                    if self.locals.len() > base {
                        let _ = write!(self.out, "({})", self.locals[base..].join(", "));
                    }
                    self.out.push_str(" =>\n");
                    self.body(arm.body, depth + 2);
                    self.locals.truncate(base);
                }
                return;
            }
        }
        self.annotate(id);
        self.out.push('\n');
    }

    fn annotate(&mut self, id: ExprId) {
        let program = self.program;
        if let Some(facts) = self.notes {
            if let Some(range) = facts::interval(facts.expression_bounds(id)) {
                let what = match program.expr(id) {
                    Expr::Call(function, _) => {
                        facts::measure(program, program.function(function).result)
                    }
                    Expr::Con(ctor, _) => facts::measure(program, program.ctor(ctor).owner),
                    Expr::Static(value) => facts::measure(program, program.constant(value).owner()),
                    _ => "",
                };
                let _ = write!(self.out, "  # {what}{range}");
            }
            if facts.is_exact_difference(id) {
                self.out.push_str("  # exact subtraction");
            }
            if facts.replacement_in_bounds(id) {
                self.out.push_str("  # index in bounds");
            }
            if facts.divides_by_more(id) {
                self.out.push_str("  # divisor above dividend");
            }
        }
        let Some(floats) = self.floats else {
            return;
        };
        if let Some((format, magnitude)) = floats.result(id)
            && magnitude != super::float_ranges::Magnitude::any(format)
        {
            let _ = write!(self.out, "  # {format} {}", magnitude.describe(format));
        }
        if floats.exact_split(id).is_some() {
            self.out.push_str("  # exact split");
        }
    }

    fn call(&mut self, name: Symbol, args: Range) {
        self.out.push_str(self.program.name(name));
        let args = self.program.atoms(args);
        if !args.is_empty() {
            self.out.push('(');
            for (index, atom) in args.iter().enumerate() {
                if index > 0 {
                    self.out.push_str(", ");
                }
                self.out.push_str(&self.locals[atom.0.index()]);
            }
            self.out.push(')');
        }
    }
}

const fn arithmetic_name(operation: Operation) -> &'static str {
    match operation {
        Operation::Add => "add",
        Operation::Monus => "monus",
        Operation::Mul => "mul",
        Operation::Div => "div",
        Operation::Mod => "mod",
        Operation::And => "and",
        Operation::Or => "or",
        Operation::Xor => "xor",
        Operation::Pow => "pow",
        Operation::Equals { .. } => "equals",
        Operation::LessThan { .. } => "less than",
    }
}
