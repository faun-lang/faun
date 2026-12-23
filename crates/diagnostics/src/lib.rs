//! What the compiler says, and how it is shown.

pub mod diagnostic;
mod pass_errors;
mod source;
pub mod syntax;

pub use diagnostic::Diagnostic;
pub use pass_errors::{ERRORS_SHOWN, PassErrors};
pub use source::{BYTE_ORDER_MARK, ModuleId, Source, SourceId, Span};
