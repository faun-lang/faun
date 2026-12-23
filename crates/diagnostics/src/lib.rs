//! What the compiler says, and how it is shown.

pub mod calls;
pub mod constructors;
pub mod conversions;
pub mod diagnostic;
pub mod effects;
pub mod function_values;
pub mod methods;
pub mod numerals;
pub mod operators;
mod pass_errors;
pub mod patterns;
pub mod records;
pub mod returns;
pub mod signatures;
mod source;
pub mod syntax;
pub mod types;

pub use diagnostic::Diagnostic;
pub use pass_errors::{ERRORS_SHOWN, PassErrors};
pub use source::{BYTE_ORDER_MARK, ModuleId, Source, SourceId, Span};
