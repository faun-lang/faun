//! The recursive definitions of the list operations.
//!
//! Each one is used in two ways: to recognize a function that is written like
//! it, and to write that function where a program has none.

use super::super::SequenceOperation;
use Term::{Again, Element, Empty, Fewer, Helper, OnCount, OnList, Parameter, Push, Rest};

/// The code of a function whose first parameter is a list. If the function also
/// takes a count, it is the second parameter.
pub(super) enum Term {
    Parameter(usize),
    /// The first element of the list, inside the `push` of an [`OnList`].
    Element,
    /// The list without its first element, inside the `push` of an [`OnList`].
    Rest,
    /// The count minus one, inside the `succ` of an [`OnCount`].
    Fewer,
    /// `[]`
    Empty,
    /// `[element, *rest]`
    Push(&'static Self, &'static Self),
    /// A call to the function that this is the code of.
    Again(&'static [Self]),
    /// A call to [`Definition::helper`].
    Helper(&'static [Self]),
    /// A match on the list.
    OnList {
        empty: &'static Self,
        push: &'static Self,
    },
    /// A match on the count.
    OnCount {
        zero: &'static Self,
        succ: &'static Self,
    },
}

/// The type of a parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    List,
    Element,
    Count,
}

/// A function that returns a list.
pub(in super::super) struct Definition {
    /// `None` for a function that is only the helper of another.
    pub(super) operation: Option<SequenceOperation>,
    pub(super) name: &'static str,
    pub(super) params: &'static [Kind],
    pub(super) helper: Option<&'static Self>,
    /// The code that the compiler writes.
    pub(super) body: Term,
    /// Another way to write the same function.
    pub(super) alternative: Option<Term>,
}

const LIST: Term = Parameter(0);

/// ```text
/// reverse_onto([], onto) -> onto
/// reverse_onto([x, *rest], onto) -> reverse_onto(rest, [x, *onto])
/// ```
pub(in super::super) static REVERSE_ONTO: Definition = Definition {
    operation: Some(SequenceOperation::ReverseOnto),
    name: "reverse_onto",
    params: &[Kind::List, Kind::List],
    helper: None,
    body: OnList {
        empty: &Parameter(1),
        push: &Again(&[Rest, Push(&Element, &Parameter(1))]),
    },
    alternative: None,
};

/// ```text
/// prepend(list, after) -> reverse_onto(reverse_onto(list, []), after)
/// ```
pub(in super::super) static PREPEND: Definition = Definition {
    operation: Some(SequenceOperation::Prepend),
    name: "prepend",
    params: &[Kind::List, Kind::List],
    helper: Some(&REVERSE_ONTO),
    body: Helper(&[Helper(&[LIST, Empty]), Parameter(1)]),
    alternative: None,
};

/// ```text
/// append(list, x) -> prepend(list, [x])
/// ```
pub(in super::super) static APPEND: Definition = Definition {
    operation: Some(SequenceOperation::Append),
    name: "append",
    params: &[Kind::List, Kind::Element],
    helper: Some(&PREPEND),
    body: Helper(&[LIST, Push(&Parameter(1), &Empty)]),
    alternative: None,
};

/// ```text
/// drop(list, 0) -> list
/// drop([], _) -> []
/// drop([_, *rest], n) -> drop(rest, n - 1)
/// ```
///
/// The alternative looks at the list before it looks at the count.
pub(in super::super) static DROP: Definition = Definition {
    operation: Some(SequenceOperation::Drop),
    name: "drop",
    params: &[Kind::List, Kind::Count],
    helper: None,
    body: OnCount {
        zero: &LIST,
        succ: &OnList {
            empty: &Empty,
            push: &Again(&[Rest, Fewer]),
        },
    },
    alternative: Some(OnList {
        empty: &Empty,
        push: &OnCount {
            zero: &LIST,
            succ: &Again(&[Rest, Fewer]),
        },
    }),
};

/// ```text
/// take(list, n) -> take_onto(list, n, [])
/// ```
pub(in super::super) static TAKE: Definition = Definition {
    operation: Some(SequenceOperation::Take),
    name: "take",
    params: &[Kind::List, Kind::Count],
    helper: Some(&TAKE_ONTO),
    body: Helper(&[LIST, Parameter(1), Empty]),
    alternative: None,
};

/// `taken` has the elements taken so far, the last one first.
///
/// ```text
/// take_onto([], _, taken) -> reverse_onto(taken, [])
/// take_onto(_, 0, taken) -> reverse_onto(taken, [])
/// take_onto([x, *rest], n, taken) -> take_onto(rest, n - 1, [x, *taken])
/// ```
static TAKE_ONTO: Definition = Definition {
    operation: None,
    name: "take_onto",
    params: &[Kind::List, Kind::Count, Kind::List],
    helper: Some(&REVERSE_ONTO),
    body: OnList {
        empty: &Helper(&[Parameter(2), Empty]),
        push: &OnCount {
            zero: &Helper(&[Parameter(2), Empty]),
            succ: &Again(&[Rest, Fewer, Push(&Element, &Parameter(2))]),
        },
    },
    alternative: None,
};

/// ```text
/// replace([], _, _) -> []
/// replace([_, *rest], 0, value) -> [value, *rest]
/// replace([x, *rest], n, value) -> [x, *replace(rest, n - 1, value)]
/// ```
pub(in super::super) static REPLACE: Definition = Definition {
    operation: Some(SequenceOperation::Replace),
    name: "replace",
    params: &[Kind::List, Kind::Count, Kind::Element],
    helper: None,
    body: OnList {
        empty: &Empty,
        push: &OnCount {
            zero: &Push(&Parameter(2), &Rest),
            succ: &Push(&Element, &Again(&[Rest, Fewer, Parameter(2)])),
        },
    },
    alternative: None,
};

/// The definitions of the operations, without those that are only helpers.
pub(super) static OPERATIONS: [&Definition; 6] =
    [&REVERSE_ONTO, &PREPEND, &APPEND, &DROP, &TAKE, &REPLACE];
