//! The entries of host.s, in table order, as reserved call targets.
pub(crate) const ARG_NAT: usize = 0xffff_ffff - 32;
pub(crate) const PRINT_NAT: usize = ARG_NAT + 1;
pub(crate) const PRINT_INT: usize = ARG_NAT + 2;
pub(crate) const PRINT_TEXT: usize = ARG_NAT + 3;
pub(crate) const REPEAT: usize = ARG_NAT + 4;
pub(crate) const SET: usize = ARG_NAT + 5;
pub(crate) const GET: usize = ARG_NAT + 6;
pub(crate) const COUNT: usize = ARG_NAT + 7;
pub(super) const FILL: usize = ARG_NAT + 8;
pub(crate) const PRINT_FIXED: usize = ARG_NAT + 9;
pub(super) const SIGNED_DIV: usize = ARG_NAT + 10;
pub(super) const UNSIGNED_DIV: usize = ARG_NAT + 11;
pub(crate) const REPEAT_WORD: usize = ARG_NAT + 12;
pub(crate) const CHECKPOINT: usize = ARG_NAT + 13;
pub(crate) const RESTORE: usize = ARG_NAT + 14;
pub(crate) const FLATTEN: usize = ARG_NAT + 15;
pub(crate) const WRITE_BYTES: usize = ARG_NAT + 16;
pub(crate) const ARRAY: usize = ARG_NAT + 17;
pub(crate) const CONS: usize = ARG_NAT + 18;
pub(crate) const CONCAT: usize = ARG_NAT + 19;
pub(crate) const SLICE: usize = ARG_NAT + 20;
pub(crate) const SWAP: usize = ARG_NAT + 21;
pub(crate) const APPEND: usize = ARG_NAT + 22;
pub(crate) const COPY: usize = ARG_NAT + 23;

/// The registers that a call can change, one bit each: 16 general registers,
/// then 16 for doubles. Helpers always leave their result in rax and can
/// change r14. A Faun function can change every other allocated register.
pub(super) const fn clobbers(target: usize) -> u32 {
    const DOUBLES: u32 = 0xffff << 16;
    match target {
        SET | GET | CHECKPOINT => 0,
        ARG_NAT => bits(&[2, 7]),
        SWAP => bits(&[1, 7]),
        COUNT => bits(&[1, 2, 7]) | DOUBLES,
        ARRAY => bits(&[1, 2, 6, 7, 8, 9, 10, 11, 13]),
        RESTORE => bits(&[1, 6, 7, 8, 9, 10, 11]),
        ARG_NAT.. => 0xffff,
        _ => !0,
    }
}

const fn bits(registers: &[u8]) -> u32 {
    let mut mask = 0;
    let mut i = 0;
    while i < registers.len() {
        mask |= 1 << registers[i];
        i += 1;
    }
    mask
}
