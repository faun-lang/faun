//! The text of every message the compiler prints, and the code that renders it.

pub mod calls;
mod color;
pub mod commands;
pub mod constructors;
pub mod conversions;
pub mod coverage;
pub mod definitions;
pub mod diagnostic;
pub mod effects;
pub mod function_values;
pub mod functions;
pub mod literals;
pub mod methods;
pub mod modules;
pub mod names;
pub mod numerals;
pub mod operators;
pub mod packages;
mod pass_errors;
pub mod patterns;
pub mod programs;
pub mod records;
pub mod resources;
pub mod returns;
pub mod signatures;
mod source;
mod spelling;
pub mod standard;
pub mod syntax;
pub mod types;
pub mod warnings;

pub use color::colors;
pub use diagnostic::Diagnostic;
pub use pass_errors::{ERRORS_SHOWN, PassErrors};
pub use source::{BYTE_ORDER_MARK, ModuleId, Source, SourceId, Span};
pub use spelling::closest;
