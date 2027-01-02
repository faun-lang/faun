/// The type of the result decides whether arithmetic is exact, wraps or
/// rounds. A comparison looks at the types of its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bin {
    Eq,
    Ne,
    Lt,
    Ge,
    Le,
    Gt,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    /// The square root of the first operand, which is also the second.
    Sqrt,
    /// The first operand as a number of the result's type.
    To,
    /// The tag of Lt, Eq or Gt.
    Order,
    /// The smaller or the larger operand.
    Min,
    Max,
}

impl Bin {
    /// The comparison that holds on an edge.
    /// Reversing the answer to an inequality requires a total order.
    #[must_use]
    pub const fn on_edge(self, taken: bool) -> Self {
        match (self, taken) {
            (Self::Eq, false) => Self::Ne,
            (Self::Ne, false) => Self::Eq,
            (Self::Lt, false) => Self::Ge,
            (Self::Ge, false) => Self::Lt,
            (Self::Le, false) => Self::Gt,
            (Self::Gt, false) => Self::Le,
            _ => self,
        }
    }

    #[must_use]
    pub const fn swap_if(self, swapped: bool) -> Self {
        match (self, swapped) {
            (Self::Lt, true) => Self::Gt,
            (Self::Gt, true) => Self::Lt,
            (Self::Le, true) => Self::Ge,
            (Self::Ge, true) => Self::Le,
            _ => self,
        }
    }

    #[must_use]
    pub const fn compares(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Lt | Self::Ge | Self::Le | Self::Gt | Self::Order
        )
    }
}
