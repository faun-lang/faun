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
    #[must_use]
    pub const fn compares(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Lt | Self::Ge | Self::Le | Self::Gt | Self::Order
        )
    }
}
