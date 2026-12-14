use std::fmt::{self, Display, Formatter};

use super::{
    Cause, FunctionReport, Location, ObjectLayout, Passing, Rejection, Report, Transfer,
    ValueLayout,
};

impl Display for Report {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let types = !self.values.is_empty() || !self.objects.is_empty();
        if types {
            self.write_types(out)?;
        }
        if !self.functions.is_empty() || !self.source_functions.is_empty() {
            if types {
                writeln!(out)?;
            }
            self.write_functions(out)?;
        }
        self.write_destination_calls(out)?;
        self.write_variants(out)?;
        self.write_lists(out)
    }
}

impl Report {
    fn write_functions(&self, out: &mut Formatter<'_>) -> fmt::Result {
        writeln!(out, "Functions")?;
        for function in self
            .functions
            .iter()
            .filter(|function| self.show_runtime || !function.runtime)
        {
            function.fmt(out)?;
        }
        self.write_expanded_pieces(out)
    }

    fn write_lists(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if !self.families.shown.is_empty() {
            writeln!(out, "\nStored list families")?;
            for (at, family) in self.families.shown.iter().enumerate() {
                writeln!(out, "Family {}", at + 1)?;
                family.fmt(out)?;
            }
        }
        if !self.stored_lists.is_empty() {
            writeln!(out, "\nStored text layouts")?;
            for layout in &self.stored_lists {
                writeln!(out, "{layout}")?;
            }
        }
        if !self.stored_accesses.is_empty() {
            writeln!(out, "\nStored text access sites")?;
            for (function, access) in &self.stored_accesses {
                writeln!(out, "{function}: {access}")?;
            }
        }
        Ok(())
    }

    fn write_variants(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if self.variants.is_empty() {
            return Ok(());
        }
        writeln!(out, "\nSpecialized functions")?;
        for variant in &self.variants {
            writeln!(
                out,
                "{} -> {} ({})",
                variant.original, variant.name, variant.reason
            )?;
            writeln!(out, "  {}", variant.signature.join(", "))?;
        }
        Ok(())
    }

    fn write_expanded_pieces(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let names: std::collections::BTreeSet<_> = self
            .functions
            .iter()
            .map(|function| function.name.as_str())
            .collect();
        for (name, storage) in &self.source_functions {
            if (!storage.pieces.is_empty() || !storage.destinations.is_empty())
                && !names.contains(name.as_str())
            {
                writeln!(out, "{name}")?;
                storage.fmt(out)?;
            }
        }
        Ok(())
    }

    fn write_types(&self, out: &mut Formatter<'_>) -> fmt::Result {
        writeln!(out, "Types")?;
        let objects: std::collections::BTreeMap<_, _> = self
            .objects
            .iter()
            .map(|object| (object.id, object))
            .collect();
        let mut described = std::collections::BTreeSet::new();
        for value in &self.values {
            let object = value.object.and_then(|id| objects.get(&id).copied());
            if let Some(object) = object {
                described.insert(object.id);
            }
            write_value(out, value, object, self.show_runtime)?;
        }
        for object in self
            .objects
            .iter()
            .filter(|object| !described.contains(&object.id))
        {
            write_object(out, object, self.show_runtime)?;
        }
        Ok(())
    }
}

fn write_value(
    out: &mut Formatter<'_>,
    value: &ValueLayout,
    object: Option<&ObjectLayout>,
    details: bool,
) -> fmt::Result {
    write!(out, "{}: {}", value.name, value.form)?;
    if let Some(bytes) = value.bytes {
        write!(out, ", {bytes} bytes")?;
    }
    let shapes = object.map_or(&[][..], |object| &object.shapes);
    if value.tag == "first leaf" {
        write!(out, ". Tag comes first")?;
    }
    writeln!(out)?;
    for bound in &value.bounds {
        writeln!(out, "  Barb: {bound}")?;
    }
    writeln!(out, "  Why: {}", value.reason)?;
    if let Some(rejected) = &value.rejected {
        rejected.fmt(out)?;
    }
    if details && !value.leaves.is_empty() {
        writeln!(out, "  Value fields: {}", value.leaves.join(", "))?;
    }
    write_shapes(out, shapes, details)
}

fn write_object(out: &mut Formatter<'_>, object: &ObjectLayout, details: bool) -> fmt::Result {
    writeln!(
        out,
        "{}: {}, {} bytes",
        object.name, object.form, object.bytes
    )?;
    if !object.members.is_empty() {
        writeln!(
            out,
            "  Holds any of {} because these types share one field",
            object.members.join(", ")
        )?;
    }
    write_shapes(out, &object.shapes, details)
}

fn write_shapes(
    out: &mut Formatter<'_>,
    shapes: &[super::ObjectShape],
    details: bool,
) -> fmt::Result {
    for shape in shapes {
        writeln!(out, "  {shape}")?;
        writeln!(out, "    Why: {}", shape.reason)?;
        if details && !shape.fields.is_empty() {
            writeln!(out, "    Fields: {}", shape.fields.join(", "))?;
        }
        for rejected in &shape.rejected {
            write!(out, "  ")?;
            rejected.fmt(out)?;
        }
    }
    Ok(())
}

impl Display for super::ObjectShape {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let unit = if self.size == 1 { "byte" } else { "bytes" };
        write!(out, "{} holds {} {unit}", self.label, self.size)?;
        if self.header > 0 {
            write!(
                out,
                ", header {} bytes: {}",
                self.header, self.header_fields
            )?;
        }
        if self.tag != "none" {
            write!(out, ". Tag: {}", self.tag)?;
        }
        Ok(())
    }
}

impl Display for FunctionReport {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        writeln!(out, "{}", self.name)?;
        for parameter in &self.params {
            writeln!(
                out,
                "  parameter {}: {}",
                parameter.name, parameter.transfer
            )?;
        }
        match &self.results {
            None => writeln!(out, "  never returns"),
            Some(results) if results.is_empty() => writeln!(out, "  returns no values"),
            Some(results) => {
                for (at, result) in results.iter().enumerate() {
                    writeln!(out, "  result {}: {result}", at + 1)?;
                }
                Ok(())
            }
        }?;
        self.storage.fmt(out)?;
        self.summary.fmt(out)?;
        let mut sites: Vec<_> = self
            .sites
            .iter()
            .map(|(site, count)| (site.description(), count))
            .collect();
        sites.sort_unstable();
        for (action, count) in sites {
            let unit = if *count == 1 { "site" } else { "sites" };
            writeln!(out, "  Storage: {action} ({count} {unit})")?;
        }
        Ok(())
    }
}

impl Display for super::ResultStorage {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        if !self.facts.is_empty() {
            writeln!(out, "  Barb: {}", self.facts.join(", "))?;
        }
        for piece in &self.pieces {
            Display::fmt(piece, out)?;
        }
        for destination in &self.destinations {
            Display::fmt(destination, out)?;
        }
        Ok(())
    }
}

impl Display for super::Piece {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(out, "  result")?;
        for field in &self.fields {
            write!(out, " / {field}")?;
        }
        writeln!(out, " is a piece of parameter {}", self.parameter + 1)
    }
}

impl Display for super::Destination {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(out, "  result")?;
        for field in &self.fields {
            write!(out, " / {field}")?;
        }
        match self.storage {
            barb::Containment::Fresh => writeln!(out, " can be built in the caller's region"),
            barb::Containment::InParameter(at) => {
                writeln!(out, " can be built in the region of parameter {}", at + 1)
            }
            barb::Containment::Borrows(at) => writeln!(out, " borrows parameter {}", at + 1),
            barb::Containment::Unknown => writeln!(out, " has no proved destination"),
        }
    }
}

impl Display for Transfer {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let place = match self.location {
            Location::Direct => "passed directly",
            Location::Register => "in registers",
            Location::Stack => "on the stack",
            Location::ZeroPage => "in zero-page memory",
            Location::WasmValue => "as a Wasm value",
            Location::Entry => "at program entry",
            Location::Provider => "by the host",
        };
        let ownership = match self.passing {
            Some(Passing::Borrowed) => "borrowed",
            Some(Passing::Owned) => "owned",
            None => "copied",
        };
        write!(
            out,
            "{} ({ownership} {place}), {}",
            self.class, self.representation
        )
    }
}

impl Display for Rejection {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(out, "  Skipped {}: ", self.form)?;
        match self.cause {
            Cause::Disabled(switch) => writeln!(out, "{switch} is disabled"),
            Cause::TooManyLeaves { found, limit } => {
                writeln!(out, "{found} leaves exceed the limit of {limit}")
            }
            Cause::Recursive => writeln!(out, "a field refers back to the type"),
            Cause::AddressBits { needed, available } => {
                writeln!(out, "needs {needed} bits, has {available}")
            }
            Cause::NoNestedCells => writeln!(out, "no counted cell has a cell field"),
            Cause::HeadedRegion => writeln!(out, "a region node needs the same field offsets"),
            Cause::SharedWordBits => {
                writeln!(out, "block size, tags and variants do not fit together")
            }
            Cause::TagHasHeader => writeln!(out, "the tag needs space in the header"),
            Cause::NarrowWord => writeln!(out, "target words are narrower than 32 bits"),
            Cause::CountsByCall => writeln!(out, "target counts claims through calls"),
            Cause::NoCountedCells => writeln!(out, "the program builds no counted cells"),
            Cause::FixedHeap => writeln!(out, "target heap has fixed space"),
            Cause::NoRuntimeWrites => writeln!(out, "no runtime writes to this shape"),
            Cause::NoSavings => writeln!(out, "bit packing leaves the stride unchanged"),
            Cause::InactiveAddress => writeln!(out, "address slot has no safe inactive value"),
            Cause::WrappedCell => writeln!(out, "wrapped value uses a cell"),
        }
    }
}
