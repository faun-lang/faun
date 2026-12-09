use std::fmt::{self, Display, Formatter};

use super::{
    Cause, Function, Location, ObjectLayout, Passing, Rejection, Report, Transfer, ValueLayout,
};

impl Display for Report {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        writeln!(out, "Value layouts")?;
        for value in &self.values {
            value.fmt(out)?;
        }
        writeln!(out, "\nObject storage")?;
        for object in &self.objects {
            object.fmt(out)?;
        }
        writeln!(out, "\nFunction contracts")?;
        for function in &self.functions {
            function.fmt(out)?;
        }
        writeln!(out, "\nBarb variants")?;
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
}

impl Display for ValueLayout {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(out, "{}: {}", self.name, self.form)?;
        if let Some(bytes) = self.bytes {
            write!(out, ", {bytes} bytes")?;
        }
        writeln!(out, "; tag: {}; niches: none offered", self.tag)?;
        if !self.leaves.is_empty() {
            writeln!(out, "  leaves: {}", self.leaves.join(", "))?;
        }
        writeln!(out, "  because {}", self.reason)?;
        if let Some(rejected) = &self.rejected {
            rejected.fmt(out)?;
        }
        Ok(())
    }
}

impl Display for ObjectLayout {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        writeln!(
            out,
            "{}: {}, {} bytes; niches: none offered",
            self.name, self.form, self.bytes
        )?;
        if !self.members.is_empty() {
            writeln!(out, "  members: {}", self.members.join(", "))?;
            writeln!(out, "  because several object types share this leaf")?;
        }
        for shape in &self.shapes {
            writeln!(
                out,
                "  {}: {} bytes payload, {} bytes header; tag: {}",
                shape.label, shape.size, shape.header, shape.tag
            )?;
            writeln!(out, "    header: {}", shape.header_fields)?;
            writeln!(out, "    leaves: [{}]", shape.fields.join(", "))?;
            writeln!(out, "    because {}", shape.reason)?;
            for rejected in &shape.rejected {
                write!(out, "  ")?;
                rejected.fmt(out)?;
            }
        }
        Ok(())
    }
}

impl Display for Function {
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
        }
    }
}

impl Display for Transfer {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let place = match self.location {
            Location::Direct => "direct ABI value",
            Location::Register => "register",
            Location::Stack => "call frame slot",
            Location::ZeroPage => "zero-page pair",
            Location::WasmValue => "Wasm value",
            Location::Entry => "entry ABI",
            Location::Provider => "provider ABI",
        };
        write!(out, "{}; {place}", self.class)?;
        if self.frame {
            write!(out, ", points to a frame slot")?;
        }
        match self.passing {
            Some(Passing::Borrowed) => write!(out, ", borrowed"),
            Some(Passing::Owned) => write!(out, ", owned"),
            None => Ok(()),
        }
    }
}

impl Display for Rejection {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        write!(out, "  skipped {}: ", self.form)?;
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
