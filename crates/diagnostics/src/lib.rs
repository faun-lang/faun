//! What the compiler says, and how it is shown.

pub mod commands;
pub mod definitions;
pub mod diagnostic;
pub mod functions;
pub mod literals;
pub mod modules;
pub mod names;
pub mod packages;
mod pass_errors;
pub mod patterns;
pub mod programs;
pub mod resources;
mod source;
pub mod standard;
pub mod warnings;

pub use diagnostic::Diagnostic;
pub use pass_errors::{ERRORS_SHOWN, PassErrors};
pub use source::{BYTE_ORDER_MARK, ModuleId, Source, SourceId, Span};
