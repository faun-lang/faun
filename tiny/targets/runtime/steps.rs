use super::Bin;

// The build script numbers temporaries, puts non-overlapping ones in the
// same slot and resolves local branches. Targets supply registers and opcodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Input,
    Arg,
    Call,
    Return,
    Exit,
    Second,
    Stack,
    Move,
    Jump,
    Zero,
    Binary(Bin),
    High,
    Sar,
    Log,
    Ctz,
    /// A bit for each of the 16 bytes at an address that's the same in the second
    /// input, which has the byte in all eight places.
    Same,
    Float,
    /// Whether the first input is less than the second, or more.
    Signed,
    Above,
    /// Jump if the inputs have no bit in common, or with false if they have one.
    Bits(bool),
    /// Jump unless the low 32 bits of the input are all ones, or with false if they are.
    Ones(bool),
    Load(u8),
    /// Load the word at an address plus eight times the second input.
    Item,
    Store(u8),
    /// Copy 16 bytes to the first address from the second, both with the same offset.
    Copy,
}

/// Opcode, result slot, two input slots and an immediate. Slot zero means
/// absent. A comparison without a result branches to the immediate on false.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Step(
    pub(crate) Op,
    pub(crate) u8,
    pub(crate) u8,
    pub(crate) u8,
    pub(crate) i32,
);

pub(crate) const HEAP_SLOT: u8 = 128;
