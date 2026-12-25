//! Diagnostic text with explicit values, classes and region edges, not pool runs.
//!
//! Enter through [`Program::render`], or [`Program::render_with`] to choose
//! the functions and the detail. A function's regions are printed where the
//! instruction holding them stands, indented beneath it, so a function reads
//! from top to bottom in the order it runs.

use std::fmt::Write;

use super::natural::ReferenceCounts;
use super::ownership::OwnedParameters;
use super::{Class, Definition, FunctionId, Op, Program, RegionId, Returns, Termination, ValueId};

const CLASS_LEGEND: &str = "\
# Classes are per-value representation requirements, not source types.
# low..high is every value one can be; it is a fit requirement, not a
# wrapping type, and a target holds one in whatever it has that is wide
# enough. A narrower sink requires a fit proof or an explicit conversion.

";

const COMPACT_LEGEND: &str = "\
# Compact: a constant is written where it is read, and a value read
# through a cast between an address and a word, or through a conversion to
# another range of the same width, is named as the value converted.

";

/// What [`Program::render_with`] prints.
#[derive(Clone, Copy, Debug, Default)]
pub struct Rendering<'a> {
    /// The functions to print, or every one. A program printed in part
    /// leaves out its data.
    pub functions: Option<&'a [FunctionId]>,
    pub detail: Detail,
}

/// How much of each instruction is printed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Detail {
    /// Every instruction, on a line of its own.
    #[default]
    Full,
    /// A constant written where it is read, and no line for a conversion
    /// that writes the value it reads.
    Compact,
}

/// How a value is named where it is read.
#[derive(Clone, Copy)]
enum Shown {
    Named,
    Number(u64),
    Same(ValueId),
}

pub(super) struct Printer<'a> {
    program: &'a Program,
    shown: Vec<Shown>,
    borrowed: Vec<bool>,
}

impl Program {
    /// Render every declaration and function.
    ///
    /// This is diagnostic text, not a serialization or source language.
    /// References and pool ranges must be well formed, as for other queries;
    /// pending definitions are rendered explicitly.
    #[must_use]
    pub fn render(&self) -> String {
        self.render_with(Rendering::default())
    }

    /// [`Self::render`], of the functions and at the detail `rendering` says.
    #[must_use]
    pub fn render_with(&self, rendering: Rendering<'_>) -> String {
        let printer = Printer::new(self, rendering.detail);
        let selected = |id: FunctionId| rendering.functions.is_none_or(|ids| ids.contains(&id));
        let mut out = String::new();
        if !self.functions().is_empty() {
            out.push_str(CLASS_LEGEND);
        }
        if rendering.detail == Detail::Compact {
            out.push_str(COMPACT_LEGEND);
        }
        if let Some(layout) = self.layout() {
            let _ = writeln!(out, "layout {layout:?}");
        }
        if rendering.functions.is_none() {
            self.render_data(&mut out);
        }
        self.render_types(&mut out);
        self.render_shapes(&mut out);
        for id in self.functions.ids().filter(|&id| selected(id)) {
            let _ = writeln!(out, "{}", self.declaration(id));
        }
        self.render_cell_regions(&mut out, &selected);
        for id in self.functions.ids().filter(|&id| selected(id)) {
            if let Some(text) = printer.function(id) {
                out.push('\n');
                out.push_str(&text);
            }
        }
        out
    }

    /// The functions called `name`, with or without the words before it
    /// that mark an entry.
    #[must_use]
    pub fn functions_named(&self, name: &str) -> Vec<FunctionId> {
        self.functions
            .iter_enumerated()
            .filter(|(_, function)| {
                let own = self.name(function.name);
                own == name || own.rsplit(' ').next() == Some(name)
            })
            .map(|(id, _)| id)
            .collect()
    }

    fn render_data(&self, out: &mut String) {
        if !self.data().is_empty() {
            let _ = writeln!(out, "data = {:02x?}", self.data());
        }
        if !self.globals().is_empty() {
            let _ = writeln!(out, "globals = {:02x?}", self.globals());
        }
        for (id, span) in self.spans.iter().enumerate() {
            let end = u64::from(span.start) + u64::from(span.len);
            let _ = writeln!(out, "d{id} = {:?}[{}..{end}]", span.origin, span.start);
        }
    }

    fn declaration(&self, id: FunctionId) -> String {
        let function = self.function(id);
        let params = self.render_params(id);
        let returns = match function.returns {
            Returns::Never => "never".to_owned(),
            Returns::Values(classes) => format!("({})", class_list(self.signature(classes))),
        };
        let body = match function.definition {
            Definition::External => "external".to_owned(),
            Definition::Declared(root) => format!("pending r{}", root.index()),
            Definition::Body(root) => format!("r{}", root.index()),
        };
        format!(
            "fn f{} {}({params}) -> {returns} = {body}",
            id.index(),
            self.name(function.name)
        )
    }

    /// Explain the placement decision while the dump still has cell types.
    fn render_cell_regions(&self, out: &mut String, selected: &dyn Fn(FunctionId) -> bool) {
        if !self.ops.iter().any(|op| matches!(op, Op::Cell { .. })) {
            return;
        }
        let packed: Vec<_> = self
            .shape_ids()
            .map(|s| super::packing::Packed::of(self.shaped(s), 64))
            .collect();
        let owned = OwnedParameters::of(self, ReferenceCounts::Calls);
        let plan = super::region::Plan::of(
            self,
            super::region::Candidates {
                packed: &packed,
                owned: &owned,
                allowed: None,
            },
        );
        for (id, f) in self.functions.iter_enumerated() {
            if plan.constructors.contains(&id) && selected(id) {
                let _ = writeln!(
                    out,
                    "# {} builds in a caller-owned region on the growing 64-bit heap: every subtree joins the result and every root use borrows it",
                    self.name(f.name)
                );
                if plan.nullable.builders.contains(&id) {
                    let _ = writeln!(
                        out,
                        "# {} encodes empty as null and stores only payload fields in region nodes",
                        self.name(f.name)
                    );
                }
            }
        }
    }

    fn cell_borrows(&self) -> Vec<bool> {
        if self.ops.iter().any(|op| matches!(op, Op::CellField { .. })) {
            let owned = OwnedParameters::of(self, ReferenceCounts::Calls);
            let borrows = super::ownership::Borrows::of(self, &owned);
            let immortal = super::legalize::immortal(self);
            super::ownership::Unclaimed::of(self, &owned, &borrows, immortal).into_borrowed()
        } else {
            Vec::new()
        }
    }

    /// Each type of cells or buffers, by the source types it holds.
    fn render_types(&self, out: &mut String) {
        for ty in self.type_ids() {
            let _ = writeln!(out, "t{} = {}", ty.index(), self.type_(ty).name);
        }
    }

    /// Each shape an object or an element is stored as, by the leaves it
    /// names.
    fn render_shapes(&self, out: &mut String) {
        for shape in self.shape_ids() {
            let _ = writeln!(
                out,
                "s{} = ({})",
                shape.index(),
                class_list(self.shaped(shape))
            );
        }
    }

    fn render_params(&self, id: FunctionId) -> String {
        let function = self.function(id);
        self.parameter_names(id)
            .zip(self.signature(function.params))
            .map(|(name, parameter_class)| format!("{name}: {}", class(*parameter_class)))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

impl<'a> Printer<'a> {
    pub(super) fn new(program: &'a Program, detail: Detail) -> Self {
        let mut shown = vec![Shown::Named; program.values_count()];
        if detail == Detail::Compact {
            for (op, results) in program.ops.iter().zip(&program.results) {
                let &[result] = program.values(*results) else {
                    continue;
                };
                shown[result.index()] = match *op {
                    Op::Constant { value } => Shown::Number(value),
                    Op::Convert { value }
                        if restates(program.class(value), program.class(result)) =>
                    {
                        Shown::Same(value)
                    }
                    _ => Shown::Named,
                };
            }
        }
        Self {
            program,
            shown,
            borrowed: program.cell_borrows(),
        }
    }

    /// A function's regions under a line naming it, or nothing for a
    /// function without a body.
    fn function(&self, id: FunctionId) -> Option<String> {
        let function = self.program.function(id);
        let (Definition::Body(root) | Definition::Declared(root)) = function.definition else {
            return None;
        };
        let mut out = format!("# f{} {}\n", id.index(), self.program.name(function.name));
        self.region(&mut out, root, 0);
        Some(out)
    }

    fn region(&self, out: &mut String, id: RegionId, depth: usize) {
        let program = self.program;
        let region = program.region(id);
        let indent = "  ".repeat(depth);
        let ending = match region.termination {
            Termination::MayHang => "  # may hang",
            Termination::Unsaid | Termination::Ends => "",
        };
        let _ = writeln!(
            out,
            "{indent}r{}({}):{ending}",
            id.index(),
            self.bindings(program.values(region.params))
        );
        for (op, results) in program.walk(id) {
            if matches!(results, [result] if !matches!(self.shown[result.index()], Shown::Named)) {
                continue;
            }
            let _ = writeln!(out, "{indent}  {}", self.instruction(*op, results));
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(out, then_region, depth + 2);
                    self.region(out, else_region, depth + 2);
                }
                Op::Loop { body, .. } => self.region(out, body, depth + 2),
                _ => {}
            }
        }
        if let Some(term) = region.terminator {
            let _ = writeln!(out, "{indent}  {}", self.terminator(term));
        }
    }

    pub(super) fn terminator(&self, term: super::Terminator) -> String {
        let program = self.program;
        let values = self.arguments(program.values(term.values));
        match term.exit {
            super::Exit::TailCall(function) => format!(
                "TailCall {}({values})  # f{}",
                program.name(program.function(function).name),
                function.index()
            ),
            exit => format!("{exit:?}({values})"),
        }
    }

    pub(super) fn instruction(&self, op: Op, results: &[ValueId]) -> String {
        let written = if results.is_empty() {
            String::new()
        } else {
            format!("{} = ", self.bindings(results))
        };
        let (text, note) = (self.render_op(op, results), self.note(op, results));
        format!("{written}{text}{note}")
    }

    /// What a reader cannot see in the instruction itself.
    fn note(&self, op: Op, results: &[ValueId]) -> &'static str {
        let program = self.program;
        match op {
            Op::CellField { .. } if program.class(results[0]).is_cell() => {
                if self.borrowed[results[0].index()] {
                    "  # borrowed from caller through immutable cells"
                } else {
                    "  # retain child independently of parent"
                }
            }
            Op::Constant { value } if !holds(program.class(results[0]), value) => {
                "  # placeholder: not a value of its class, and never read as one"
            }
            _ => "",
        }
    }

    fn bindings(&self, values: &[ValueId]) -> String {
        values
            .iter()
            .map(|&v| format!("v{}: {}", v.index(), class(self.program.class(v))))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// `value` as it is named where it is read.
    fn value(&self, value: ValueId) -> String {
        match self.shown[value.index()] {
            Shown::Named => format!("v{}", value.index()),
            Shown::Number(number) => number.to_string(),
            Shown::Same(original) => self.value(original),
        }
    }

    fn arguments(&self, values: &[ValueId]) -> String {
        values
            .iter()
            .map(|&value| self.value(value))
            .collect::<Vec<_>>()
            .join(", ")
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one textual form per operation in an exhaustive match"
    )]
    fn render_op(&self, op: Op, results: &[ValueId]) -> String {
        let program = self.program;
        match op {
            Op::Constant { value, .. } => format!("const {value}"),
            Op::NaturalConstant(data) => format!("natural d{}", data.index()),
            Op::AddressOf(data) => format!("address d{}", data.index()),
            Op::Frame { bytes, align } => format!("frame {bytes} align {}", align.bytes()),
            Op::Select {
                condition,
                then,
                otherwise,
            } => format!(
                "select {}, {}, {}",
                self.value(condition),
                self.value(then),
                self.value(otherwise)
            ),
            Op::Cell { tag, fields, shape } => {
                format!(
                    "cell {tag}({}) as s{}",
                    self.arguments(program.values(fields)),
                    shape.index()
                )
            }
            Op::CellTag { cell } => format!("cell_tag {}", self.value(cell)),
            Op::CellField { cell, index, shape } => {
                format!(
                    "cell_field {}, {index} of s{}",
                    self.value(cell),
                    shape.index()
                )
            }
            Op::BufferEmpty { shape } => format!("buffer_empty of s{}", shape.index()),
            Op::Known(id) => format!("known k{}", id.index()),
            Op::BufferPush { operands, shape } => format!(
                "buffer_push {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferAppend { operands, shape } => format!(
                "buffer_append {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferReplace { operands, shape } => format!(
                "buffer_replace {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferMove { operands, shape } => format!(
                "buffer_move {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferPrepend { operands, shape } => format!(
                "buffer_prepend_reversed {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferExtend { operands, shape } => format!(
                "buffer_extend {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferConcat {
                operands, shape, ..
            } => format!(
                "buffer_concat {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferReserve { operands, shape } => format!(
                "buffer_reserve {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferRepeat { operands, shape } => format!(
                "buffer_repeat {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferDifference { operands, shape } => format!(
                "buffer_difference {} of s{}",
                self.arguments(program.values(operands)),
                shape.index()
            ),
            Op::BufferRoom { count, shape } => {
                format!("buffer_room {} of s{}", self.value(count), shape.index())
            }
            Op::BufferAt {
                buffer,
                start,
                shape,
            } => format!(
                "buffer_at {}, {} of s{}",
                self.value(buffer),
                self.value(start),
                shape.index()
            ),
            Op::Keep { value } => format!("keep {}", self.value(value)),
            Op::Claim { value } => format!("claim {}", self.value(value)),
            Op::Release { value } => format!("release {}", self.value(value)),
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => format!(
                "buffer_field {}, {}, {index} of s{}",
                self.value(buffer),
                self.value(start),
                shape.index()
            ),
            Op::Binary { op, left, right } => {
                format!("{op:?} {}, {}", self.value(left), self.value(right))
            }
            Op::Float { float, operands } => {
                format!("{float} {}", self.arguments(program.values(operands)))
            }
            Op::SwapBytes { bits, value } => format!("swap{bits} {}", self.value(value)),
            Op::Count { count, value } => format!("{count} {}", self.value(value)),
            Op::Truncate { format, value } => format!("{format} truncate {}", self.value(value)),
            Op::Block { block, operands } => {
                format!("{} {}", block, self.arguments(program.values(operands)))
            }
            Op::Shift {
                direction,
                value,
                by,
            } => format!("{direction:?} {} by {by}", self.value(value)),
            Op::Compare {
                relation,
                left,
                right,
            } => format!("{relation:?} {}, {}", self.value(left), self.value(right)),
            Op::Load {
                width,
                address,
                offset,
            } => format!("load.{width:?} {}, {offset:?}", self.value(address)),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => format!(
                "store.{width:?} {}, {offset:?}, {}",
                self.value(address),
                self.value(value)
            ),
            // The class is the one the value it writes is held at, shown
            // beside that value already; saying it again here is for whoever
            // reads a conversion and wants to see what it converts to.
            Op::Convert { value } => format!(
                "{} {} to {}",
                if program.fitted.contains(&results[0]) {
                    "fit"
                } else {
                    "convert"
                },
                self.value(value),
                class(program.class(results[0]))
            ),
            Op::Call { function, args, .. } => format!(
                "call {}({})  # f{}",
                program.name(program.function(function).name),
                self.arguments(program.values(args)),
                function.index()
            ),
            Op::If {
                condition,
                then_region,
                else_region,
            } => format!(
                "if {} then r{} else r{}",
                self.value(condition),
                then_region.index(),
                else_region.index()
            ),
            Op::Loop { initial, body } => format!(
                "loop r{}({})",
                body.index(),
                self.arguments(program.values(initial))
            ),
        }
    }
}

/// Whether `number` is a value of `class`.
fn holds(class: Class, number: u64) -> bool {
    class
        .facts()
        .is_none_or(|bounds| number >= bounds.low && bounds.high.is_none_or(|high| number <= high))
}

/// Whether a conversion from `from` to `to` writes the value it reads: a
/// cast between an address and a word, or another range of one width.
fn restates(from: Class, to: Class) -> bool {
    match (from, to) {
        (Class::Address, Class::Word) | (Class::Word, Class::Address) => true,
        (Class::Bounded(_), Class::Bounded(_)) => from.width() == to.width(),
        _ => false,
    }
}

fn class(class: Class) -> String {
    match class {
        Class::Cell(ty) if ty == super::TypeId::ERASED => "cell".to_owned(),
        Class::Buffer(ty) if ty == super::TypeId::ERASED => "buffer".to_owned(),
        Class::Cell(ty) => format!("cell t{}", ty.index()),
        Class::Buffer(ty) => format!("buffer t{}", ty.index()),
        Class::Natural => "natural".to_owned(),
        Class::Word => "word".to_owned(),
        Class::Address => "address".to_owned(),
        Class::Frame(super::Slot::Own) => "frame".to_owned(),
        Class::Frame(super::Slot::Borrowed) => "borrowed frame".to_owned(),
        // What is known, not how wide it makes the value. A width rounds
        // the greatest up to the next power of two and says nothing of the
        // least, so it hides what this tier was told.
        Class::Bounded(facts) => facts.high.map_or_else(
            || format!("{}..", facts.low),
            |high| format!("{}..{high}", facts.low),
        ),
    }
}

fn class_list(classes: &[Class]) -> String {
    classes
        .iter()
        .map(|&c| class(c))
        .collect::<Vec<_>>()
        .join(", ")
}
