//! A definition can need a method through a bound while the method itself uses
//! the definition.
//!
//! No order of inference suits both, and inferring them together would give the
//! definition only one type. But if every type in the requirement is known, the
//! method tells the definition nothing. So the definition is inferred without
//! the method, which is checked against the requirement once it has a type.

use super::{
    Checker, Finish, HashMap, HashSet, PassError, PendingMethod, Symbol, UnsignedMethod, View,
    free_variables,
};

pub(super) struct Postponed {
    /// The definitions that need the method.
    pub(super) component: Vec<Symbol>,
    pub(super) requirement: PendingMethod,
}

#[derive(PartialEq, Eq, Hash)]
struct Member {
    owner: Symbol,
    spelling: Symbol,
}

/// The unsigned members, with the requirements found on those that have no type.
#[derive(Default)]
pub(super) struct Untyped {
    members: HashSet<Member>,
    requirements: Vec<PendingMethod>,
}

impl Untyped {
    pub(super) fn new(methods: &HashMap<Symbol, Vec<UnsignedMethod>>) -> Self {
        let members = methods.iter().flat_map(|(&spelling, methods)| {
            methods.iter().map(move |method| Member {
                owner: method.owner,
                spelling,
            })
        });
        Self {
            members: members.collect(),
            requirements: Vec::new(),
        }
    }

    pub(super) fn take_requirements(&mut self) -> Vec<PendingMethod> {
        std::mem::take(&mut self.requirements)
    }
}

impl Checker<'_> {
    /// Keep a requirement on a method that has no type yet, and return whether
    /// it can be checked later.
    pub(super) fn postpone(&mut self, pending: &PendingMethod) -> bool {
        let receiver = self.env.infer.resolve(pending.receiver);
        let View::Named(owner, _) = receiver.view() else {
            return false;
        };
        let spelling = pending.name;
        if !self.untyped.members.contains(&Member { owner, spelling }) {
            return false;
        }
        let arguments: Vec<_> = pending
            .arguments
            .iter()
            .map(|ty| self.env.infer.resolve(ty))
            .collect();
        let result = self.env.infer.resolve(pending.result);
        let is_known = arguments
            .iter()
            .chain([&receiver, &result])
            .all(|ty| free_variables(*ty).is_empty());
        if is_known {
            self.untyped.requirements.push(PendingMethod {
                receiver,
                arguments,
                result,
                parent_requirement: None,
                ..pending.clone()
            });
        }
        is_known
    }

    pub(super) fn check_postponed(&mut self, pending: PendingMethod) -> Result<(), PassError> {
        let marks = self.marks();
        self.work.pending_methods.push(pending);
        self.finish_pending(marks, Finish::Signed)
    }
}
