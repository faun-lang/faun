//! Explains where a member in an error comes from if the marked code does not
//! write it. An operator, a derived method or the bounds of a called function can
//! require one.

use crate::check::{Checker, PendingMethod, Requirement, View};
use crate::declarations as n;
use crate::diagnostic::PassError;
use faun_diagnostics::methods;

impl Checker<'_> {
    /// Adds a note about the operator or the definition that requires the member,
    /// unless the program writes the member's name.
    pub(super) fn explain_use(&self, error: PassError, pending: &PendingMethod) -> PassError {
        let at = pending.at();
        let name = self.symbols.text(pending.name);
        if let Some(required) = pending.required_by {
            if error.at == at {
                methods::because_of_definition(error, self.required_by(required), name)
            } else {
                error
            }
        } else if pending.places.is_some() && !pending.names_member() {
            let error = methods::because_of_operator(error, name);
            let receiver = self.env.infer.resolve(pending.receiver);
            let is_number = matches!(receiver.view(), View::Named(owner, _)
                if matches!(self.symbols.spelling(owner), "Int" | "F64" | "F32"));
            if is_number && matches!(name, "and" | "or") {
                methods::no_bits(error)
            } else {
                error
            }
        } else {
            error
        }
    }

    /// The name of the definition as the program writes it.
    pub(super) fn required_by(&self, required: Requirement) -> &str {
        match self.symbols.spelling(required.definition) {
            // A build replaces `dbg` by one of these.
            "dbg_shown" | "dbg_hidden" => "dbg",
            written => written,
        }
    }

    /// Returns the type whose derived method contains `pending`.
    pub(super) fn deriving(&self, pending: &PendingMethod) -> Option<&n::Data> {
        // The clauses of a derived method have the span of its signature.
        let at = pending.at();
        self.env
            .methods
            .values()
            .flatten()
            .find(|method| self.env.defined.get(&method.target) == Some(&at))
            .and_then(|method| self.program.data.get(&method.owner))
    }
}
