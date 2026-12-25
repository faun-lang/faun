//! Resolves the methods of tuples, records and tag rows.
//!
//! These types have no block of their own. `(a, b) == (c, d)` compares each
//! member, so it requires `equals` of the type of each member.

use crate::Symbol;
use crate::check::pending::Pass;
use crate::check::render::show;
use crate::check::{Checker, PendingMethod, Reach, Ty, View};
use crate::diagnostic::PassError;
use faun_diagnostics::methods;
use faun_diagnostics::methods::MemberKind;
use faun_diagnostics::types;
use faun_diagnostics::types::Rest;

/// The result of resolving a method as one of a tuple, a record or a tag row.
pub(super) enum Structural {
    Resolved,
    /// The receiver can still get more fields or tags.
    Waits,
    /// The receiver has another type, or its type has no such method.
    OtherReceiver,
}

impl Checker<'_> {
    /// Resolves `pending` by requiring the same method of each part of its
    /// receiver.
    pub(super) fn structural(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Structural, PassError> {
        if pending.reach == Reach::Bare {
            return Ok(Structural::OtherReceiver);
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        let components = match receiver.view() {
            View::Tuple(members) => members.to_vec(),
            View::Record(fields, _) => fields.iter().map(|(_, ty)| *ty).collect(),
            View::Variants(tags, _) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .collect(),
            _ => return Ok(Structural::OtherReceiver),
        };
        let is = |member: Option<Symbol>| member == Some(pending.name);
        // Hashing a tag row also writes a word that identifies the tag.
        let fed_word = match receiver.view() {
            View::Variants(..) => self.prelude.write_u64.zip(self.prelude.u64_()),
            _ => None,
        };
        let hashing = is(self.prelude.hash_into)
            && (fed_word.is_some() || !matches!(receiver.view(), View::Variants(..)))
            && pending.arguments.len() == 1;
        let return_ty = if is(self.prelude.equals) {
            Ty::named(self.prelude.bool_, Vec::new())
        } else if is(self.prelude.compare) && matches!(receiver.view(), View::Tuple(_)) {
            Ty::named(self.prelude.order, Vec::new())
        } else if is(self.prelude.inspect) {
            Ty::named(self.prelude.str_, Vec::new())
        } else if hashing {
            pending.arguments[0]
        } else {
            return Ok(Structural::OtherReceiver);
        };
        if let View::Record(_, Some(tail)) = receiver.view() {
            if pass != Pass::Final && matches!(tail.view(), View::Var(_)) {
                return Ok(Structural::Waits);
            }
            return Err(self.lacks_component(pending, receiver, Rest::Fields));
        }
        // Unification can add tags to an open row until the final pass.
        if let View::Variants(_, Some(tail)) = receiver.view() {
            match tail.view() {
                View::Var(_) if pass != Pass::Final => return Ok(Structural::Waits),
                View::Var(_) => {}
                _ => {
                    return Err(self.lacks_component(pending, receiver, Rest::Tags));
                }
            }
        }
        let unary = is(self.prelude.inspect);
        match pending.arguments.as_slice() {
            [] if unary => {}
            [_] if hashing => {}
            [other] if !unary => self.unify_at(pending.module, pending.span, other, &receiver)?,
            _ => return Ok(Structural::OtherReceiver),
        }
        self.unify_at(pending.module, pending.span, &return_ty, &pending.result)?;
        for component in &components {
            if self.env.infer.is_label(*component) {
                continue;
            }
            let arguments = if unary {
                Vec::new()
            } else if hashing {
                vec![return_ty]
            } else {
                vec![*component]
            };
            let required = required_part(pending, *component, pending.name, arguments, return_ty);
            self.work.pending_methods.push(required);
        }
        if let Some((write_u64, u64_)) = fed_word.filter(|_| hashing) {
            let word = vec![Ty::named(u64_, Vec::new())];
            let required = required_part(pending, return_ty, write_u64, word, return_ty);
            self.work.pending_methods.push(required);
        }
        if let Some(site) = pending.site {
            self.work.checked.methods.insert(site, pending.name);
        }
        Ok(Structural::Resolved)
    }

    /// Creates the error for a receiver with an open row. The caller chooses its
    /// other fields or tags, and those may not have the method.
    fn lacks_component(&self, pending: &PendingMethod, receiver: Ty, rest: Rest) -> PassError {
        let shown = show(receiver, &self.names);
        let name = self.symbols.text(pending.name);
        let error = methods::lacks(&shown, MemberKind::Method, name);
        types::caller_chooses(error.at(pending.module, pending.span), rest)
    }
}

/// Creates the requirement that `owner`, a part of the receiver or the hasher,
/// has `member`.
const fn required_part(
    pending: &PendingMethod,
    owner: Ty,
    member: Symbol,
    arguments: Vec<Ty>,
    result: Ty,
) -> PendingMethod {
    PendingMethod {
        site: None,
        module: pending.module,
        span: pending.span,
        name: member,
        receiver: owner,
        arguments,
        result,
        reach: Reach::Called,
        resolved: false,
        required_by: None,
        parent_requirement: pending.parent_requirement,
        numeral: None,
        origin: pending.origin,
        block: pending.block,
        defaulted: pending.defaulted,
        places: None,
    }
}
