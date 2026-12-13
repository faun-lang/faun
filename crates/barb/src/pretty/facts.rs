//! Project the existing analysis tables onto types and definitions. Nothing
//! here chooses a representation or re-runs range analysis.

use std::fmt::Write;

use crate::{
    Bounds, Containment, Facts, FnId, Optimized, Program, ResultField, TreeRole, TypeId, TypeShape,
    type_shape,
};

pub(super) fn interval(bounds: Bounds) -> Option<String> {
    if bounds == Bounds::ANY || bounds.is_nothing() {
        return None;
    }
    Some(match bounds.high {
        Some(high) if high == bounds.low => high.to_string(),
        Some(high) => format!("{}..{high}", bounds.low),
        None => format!("{}..", bounds.low),
    })
}

const fn shape(ty: TypeShape) -> &'static str {
    match ty {
        TypeShape::Unit { .. } => "unit",
        TypeShape::Uninhabited => "uninhabited",
        TypeShape::Wrapper { .. } => "wrapper",
        TypeShape::Product { .. } => "product",
        TypeShape::Natural { .. } => "natural",
        TypeShape::Sequence { .. } => "sequence",
        TypeShape::Spine { .. } => "recursive sequence",
        TypeShape::Enumeration => "enumeration",
        TypeShape::Sum => "sum",
    }
}

pub(super) fn measure(program: &Program, ty: TypeId) -> &'static str {
    match type_shape(program, ty) {
        TypeShape::Sum | TypeShape::Enumeration | TypeShape::Product { .. } => "tag ",
        TypeShape::Sequence { .. } => "length ",
        _ => "",
    }
}

impl Facts {
    /// Field bounds used by machine layout analysis, in declaration order.
    #[must_use]
    pub fn field_summary(&self, program: &Program, ty: TypeId) -> Vec<String> {
        let mut lines = Vec::new();
        for (tag, ctor) in (0u32..).zip(program.ctors(ty)) {
            let id = program.ctor_at(ty, tag);
            for (at, &field) in program.fields(id).iter().enumerate() {
                let Some(range) = interval(self.field_bounds(program, id, at)) else {
                    continue;
                };
                let name = program.name(ctor.name);
                let path = program.field_name(id, at).map_or_else(
                    || format!("{name} field {}", at + 1),
                    |label| format!("{name}.{label}"),
                );
                let what = measure(program, field);
                let ty = program.name(program.type_(field).name);
                lines.push(format!("{path} ({ty}): {what}{range}"));
            }
        }
        lines
    }
}

impl Optimized {
    /// Print facts with the optimized definitions they describe.
    #[must_use]
    pub fn render_annotated(&self) -> String {
        self.program().rendered(Some(self.facts()), Some(self))
    }

    /// Inspect final facts by exact definition or type name. An empty string
    /// means the requested name is absent.
    #[must_use]
    pub fn render_facts(&self, only: Option<&str>) -> String {
        let program = self.program();
        let mut out = String::new();
        for (at, ty) in program.types().iter().enumerate() {
            let name = program.name(ty.name);
            if only.is_some_and(|wanted| name != wanted) {
                continue;
            }
            let id = TypeId::at(at);
            let _ = writeln!(out, "type {name}: {}", shape(type_shape(program, id)));
            for line in self.facts().field_summary(program, id) {
                let _ = writeln!(out, "  {line}");
            }
        }
        for id in program.function_ids() {
            let name = program.name(program.function(id).name);
            if only
                .is_some_and(|wanted| name != wanted && name.strip_prefix("start ") != Some(wanted))
            {
                continue;
            }
            let _ = writeln!(out, "fn {name}");
            let start = out.len();
            self.write_facts(id, "  ", &mut out);
            if start == out.len() {
                out.push_str("  no additional facts\n");
            }
        }
        out
    }

    /// Facts about a Barb function before the machine tier fits its signature.
    #[must_use]
    pub fn function_summary(&self, id: FnId) -> Vec<String> {
        let program = self.program();
        let facts = self.facts();
        let mut lines = Vec::new();
        if facts.pure(id) {
            lines.push("pure".to_owned());
        }
        if let Some(op) = program.operation_name(id, Some(facts)) {
            lines.push(format!("operation: {op}"));
        }
        match facts.tree_role(id) {
            TreeRole::Builder => lines.push("tree builder".to_owned()),
            TreeRole::Reader => lines.push("tree reader".to_owned()),
            TreeRole::Other => {}
        }
        for ((name, &ty), &bounds) in program
            .parameter_names(id)
            .zip(program.params(id))
            .zip(facts.parameter_bounds(id))
        {
            if let Some(range) = interval(bounds) {
                lines.push(format!("parameter {name}: {}{range}", measure(program, ty)));
            }
        }
        if let Some(range) = interval(facts.result_bounds(id)) {
            lines.push(format!(
                "result: {}{range}",
                measure(program, program.function(id).result)
            ));
        }
        lines
    }

    pub(super) fn write_facts(&self, id: FnId, prefix: &str, out: &mut String) {
        for fact in self.function_summary(id) {
            let _ = writeln!(out, "{prefix}{fact}");
        }
        self.write_storage(id, prefix, out);
    }

    fn write_storage(&self, id: FnId, prefix: &str, out: &mut String) {
        for piece in self.returned_pieces(id) {
            let path = result_path(self.program(), &piece.fields);
            let what = if piece.whole {
                "full-length slice"
            } else {
                "slice"
            };
            let _ = writeln!(
                out,
                "{prefix}{path}: {what} of parameter {}",
                piece.parameter + 1
            );
        }
        for result in self.destination_results(id) {
            let path = result_path(self.program(), &result.fields);
            let storage = match result.storage {
                Containment::Fresh => "eligible for a caller-owned region".to_owned(),
                Containment::InParameter(at) => {
                    format!("can use parameter {}'s region if exclusive", at + 1)
                }
                Containment::Borrows(at) => format!("borrows parameter {}", at + 1),
                Containment::Unknown => "no destination proved".to_owned(),
            };
            let _ = writeln!(out, "{prefix}{path}: {storage}");
        }
    }
}

fn result_path(program: &Program, fields: &[ResultField]) -> String {
    let mut path = String::from("result");
    for field in fields {
        let name = program.name(program.ctor(field.constructor).name);
        if let Some(label) = program.field_name(field.constructor, field.index) {
            let _ = write!(path, " / {name}.{label}");
        } else {
            let _ = write!(path, " / {name} field {}", field.index + 1);
        }
    }
    path
}
