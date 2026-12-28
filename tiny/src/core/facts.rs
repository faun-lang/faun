// Every lowering rule contributes a variant, even if the library does not match.
pub(crate) use crate::standard::Op;

// The list component of a traversal result. A filter may shorten a
// fused chain. Flattening has an input-sized temporary, then a new list.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Length {
    Input,
    Minimum,
    AtMostInput,
    SumOfLengths,
}

impl Op {
    pub(crate) const fn length(self) -> Option<Length> {
        match self {
            Self::Map
            | Self::Reverse
            | Self::Sort
            | Self::SortOn
            | Self::RunningFold
            | Self::MapWithState => Some(Length::Input),
            Self::Map2 => Some(Length::Minimum),
            Self::KeepIf | Self::KeepWhile => Some(Length::AtMostInput),
            Self::FlatMap => Some(Length::SumOfLengths),
            _ => None,
        }
    }
}
