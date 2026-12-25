//! The layout that a program's data was written for. Every target is
//! little-endian, so a layout is only the width of a word.

/// The word width of a program that contains data in the target's layout. Such
/// a program can only run at this width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub word_bits: u16,
}
