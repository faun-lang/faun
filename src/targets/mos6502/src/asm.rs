//! 6502 instructions and the labels that connect them.
//!
//! An instruction is stored as a mnemonic and an operand, so that a later pass
//! can tell a load from a store without decoding bytes. The bytes are written
//! once, at the end, when every address is known.
//!
//! A branch such as `beq` takes two bytes and reaches 128 bytes back or 127
//! forward. If its target is further away, it is written as the inverse branch
//! over a `jmp`, which takes five bytes. The width of a branch depends on
//! addresses, and addresses depend on the widths of the branches before them.
//! All widths are therefore measured before any byte is written.
//!
//! Functions and tables marked with [`Assembler::movable`] can then be placed
//! in a different order, so that fewer branches cross a page. [`crate::place`]
//! explains how.

use std::ops::Range;

pub(crate) use faun_machine::targets::code::Label;
use faun_machine::targets::code::{self, BranchWidth, Code, Layout};

use crate::place;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Cc {
    Equal,
    NotEqual,
    NoCarry,
    Carry,
}

impl Cc {
    const fn opcode(self) -> u8 {
        match self {
            Self::Equal => 0xF0,    // beq
            Self::NotEqual => 0xD0, // bne
            Self::NoCarry => 0x90,  // bcc
            Self::Carry => 0xB0,    // bcs
        }
    }

    const fn flipped(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::NoCarry => Self::Carry,
            Self::Carry => Self::NoCarry,
        }
    }

    /// The opcode of the opposite branch, which skips a `jmp` to a target that
    /// is out of reach.
    const fn inverse_opcode(self) -> u8 {
        match self {
            Self::Equal => 0xD0,
            Self::NotEqual => 0xF0,
            Self::NoCarry => 0xB0,
            Self::Carry => 0x90,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Half {
    Low,
    High,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mnemonic {
    Lda,
    Sta,
    Ldx,
    Stx,
    Ldy,
    Sty,
    Iny,
    Dey,
    Dex,
    Inx,
    Asl,
    Rol,
    Lsr,
    Ror,
    And,
    Ora,
    Eor,
    Txs,
    Tsx,
    Clc,
    Sec,
    Adc,
    Sbc,
    Cmp,
    Cpx,
    Cpy,
    Inc,
    Dec,
    Rts,
    Jsr,
    Jmp,
}

impl Mnemonic {
    /// Returns whether the instruction pushes to the hardware stack. An
    /// instruction added to this enum that pushes, such as `pha`, must be
    /// listed here.
    const fn pushes(self) -> bool {
        matches!(self, Self::Jsr)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ByteOperand {
    Imm(u8),
    Zero(u8),
}

/// The known contents of a register. The register can equal both a number and a
/// zero-page byte at the same time, for example after `lda #7; sta $20`.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Register {
    number: Option<u8>,
    place: Option<u8>,
}

impl Register {
    const NOTHING: Self = Self {
        number: None,
        place: None,
    };

    const fn containing(byte: ByteOperand) -> Self {
        match byte {
            ByteOperand::Imm(number) => Self {
                number: Some(number),
                place: None,
            },
            ByteOperand::Zero(place) => Self {
                number: None,
                place: Some(place),
            },
        }
    }

    const fn contains(self, byte: ByteOperand) -> bool {
        match byte {
            ByteOperand::Imm(value) => matches!(self.number, Some(known) if known == value),
            ByteOperand::Zero(at) => matches!(self.place, Some(known) if known == at),
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            number: same(self.number, other.number),
            place: same(self.place, other.place),
        }
    }
}

/// The flags whose values are known. The interrupt, decimal and break flags are
/// left out because the code written here never changes them or branches on
/// them.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Flags {
    carry: Option<bool>,
    zero: Option<bool>,
    negative: Option<bool>,
    overflow: Option<bool>,
    /// The register whose value set N and Z. Comparing this register with zero
    /// before a `beq` or `bne` would be redundant.
    from: Option<Reg>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reg {
    A,
    X,
}

impl Flags {
    const fn with_nz(mut self, value: Option<u8>) -> Self {
        self.zero = match value {
            Some(value) => Some(value == 0),
            None => None,
        };
        self.negative = match value {
            Some(value) => Some(value & 0x80 != 0),
            None => None,
        };
        self
    }

    fn join(self, other: Self) -> Self {
        Self {
            carry: same(self.carry, other.carry),
            zero: same(self.zero, other.zero),
            negative: same(self.negative, other.negative),
            overflow: same(self.overflow, other.overflow),
            from: same(self.from, other.from),
        }
    }
}

fn same<T: Copy + PartialEq>(left: Option<T>, right: Option<T>) -> Option<T> {
    if left == right { left } else { None }
}

const fn stored(register: Register, operand: Operand) -> Register {
    match operand {
        Operand::Zero(at) => Register {
            place: Some(at),
            ..register
        },
        Operand::Implied | Operand::Imm(_) | Operand::Indirect(_) | Operand::Abs(_) => Register {
            place: None,
            ..register
        },
    }
}

fn overwritten(register: Register, operand: Operand) -> Register {
    match operand {
        Operand::Zero(at) if register.place == Some(at) => Register {
            place: None,
            ..register
        },
        // Pointers don't point into the zero page, but the assembler can't
        // prove that, so treat the byte as changed.
        Operand::Indirect(_) => Register {
            place: None,
            ..register
        },
        Operand::Implied | Operand::Imm(_) | Operand::Zero(_) | Operand::Abs(_) => register,
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct MachineState {
    acc: Register,
    x: Register,
    flags: Flags,
    /// Known after a load of a number, or after the caller names the value with
    /// [`Assembler::record_y`].
    y: Option<YIndex>,
}

/// The [`YIndex::named`] of a `Y` that contains a known number, which is then
/// in [`YIndex::past`]. The names that lowering gives to values are too small
/// to equal this.
const NUMBER: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct YIndex {
    named: u32,
    past: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Edge {
    Taken,
    NotTaken,
}

impl MachineState {
    const UNKNOWN: Self = Self {
        acc: Register::NOTHING,
        x: Register::NOTHING,
        flags: Flags {
            carry: None,
            zero: None,
            negative: None,
            overflow: None,
            from: None,
        },
        y: None,
    };

    pub(crate) fn join(self, other: Self) -> Self {
        Self {
            acc: self.acc.join(other.acc),
            x: self.x.join(other.x),
            flags: self.flags.join(other.flags),
            y: self.y.filter(|_| self.y == other.y),
        }
    }

    const fn branch_taken(self, cc: Cc) -> Option<bool> {
        let (flag, when) = match cc {
            Cc::Equal => (self.flags.zero, true),
            Cc::NotEqual => (self.flags.zero, false),
            Cc::Carry => (self.flags.carry, true),
            Cc::NoCarry => (self.flags.carry, false),
        };
        match flag {
            Some(set) => Some(set == when),
            None => None,
        }
    }

    const fn after_branch(mut self, cc: Cc, edge: Edge) -> Self {
        let taken = matches!(edge, Edge::Taken);
        match cc {
            Cc::Equal => self.flags.zero = Some(taken),
            Cc::NotEqual => self.flags.zero = Some(!taken),
            Cc::NoCarry => self.flags.carry = Some(!taken),
            Cc::Carry => self.flags.carry = Some(taken),
        }
        self
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Operand {
    Implied,
    Imm(u8),
    Zero(u8),
    /// The byte at the address in this zero-page pair, plus `Y`. For example,
    /// `lda ($20),y`.
    Indirect(u8),
    Abs(u16),
}

impl Operand {
    const fn len(self) -> usize {
        match self {
            Self::Implied => 0,
            Self::Imm(_) | Self::Zero(_) | Self::Indirect(_) => 1,
            Self::Abs(_) => 2,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Inst {
    Op {
        mnemonic: Mnemonic,
        operand: Operand,
    },
    Branch {
        cc: Cc,
        to: Label,
    },
    Absolute {
        mnemonic: Mnemonic,
        to: Label,
    },
    Half {
        to: Label,
        half: Half,
    },
    Word(u16),
    Address(Label),
    Byte(u8),
}

impl Inst {
    const fn is_jump(self) -> bool {
        matches!(
            self,
            Self::Op {
                mnemonic: Mnemonic::Jmp,
                ..
            } | Self::Absolute {
                mnemonic: Mnemonic::Jmp,
                ..
            }
        )
    }

    const fn len(self, width: BranchWidth) -> usize {
        match self {
            Self::Op { operand, .. } => 1 + operand.len(),
            Self::Branch { .. } if width.is_long() => 5,
            Self::Absolute { .. } => 3,
            Self::Branch { .. } | Self::Half { .. } | Self::Word(_) | Self::Address(_) => 2,
            Self::Byte(_) => 1,
        }
    }
}

/// # Panics
/// Panics if the 6502 has no such instruction. The methods of [`Assembler`]
/// never ask for one.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive instruction encoding table is clearer in one place"
)]
const fn opcode(mnemonic: Mnemonic, operand: Operand) -> u8 {
    use Mnemonic as M;
    use Operand as O;
    match (mnemonic, operand) {
        (M::Lda, O::Imm(_)) => 0xA9,
        (M::Lda, O::Zero(_)) => 0xA5,
        (M::Lda, O::Indirect(_)) => 0xB1,
        (M::Lda, O::Abs(_)) => 0xAD,
        (M::Sta, O::Zero(_)) => 0x85,
        (M::Sta, O::Indirect(_)) => 0x91,
        (M::Sta, O::Abs(_)) => 0x8D,
        (M::Ldx, O::Imm(_)) => 0xA2,
        (M::Ldx, O::Zero(_)) => 0xA6,
        (M::Stx, O::Zero(_)) => 0x86,
        (M::Ldy, O::Imm(_)) => 0xA0,
        (M::Ldy, O::Zero(_)) => 0xA4,
        (M::Cpy, O::Imm(_)) => 0xC0,
        (M::Cpy, O::Zero(_)) => 0xC4,
        (M::Sty, O::Zero(_)) => 0x84,
        (M::Iny, O::Implied) => 0xC8,
        (M::Dey, O::Implied) => 0x88,
        (M::Dex, O::Implied) => 0xCA,
        (M::Inx, O::Implied) => 0xE8,
        (M::Asl, O::Implied) => 0x0A,
        (M::Asl, O::Zero(_)) => 0x06,
        (M::Rol, O::Implied) => 0x2A,
        (M::Rol, O::Zero(_)) => 0x26,
        (M::Lsr, O::Implied) => 0x4A,
        (M::Lsr, O::Zero(_)) => 0x46,
        (M::Ror, O::Implied) => 0x6A,
        (M::Ror, O::Zero(_)) => 0x66,
        (M::And, O::Imm(_)) => 0x29,
        (M::And, O::Zero(_)) => 0x25,
        (M::Ora, O::Imm(_)) => 0x09,
        (M::Ora, O::Zero(_)) => 0x05,
        (M::Eor, O::Imm(_)) => 0x49,
        (M::Eor, O::Zero(_)) => 0x45,
        (M::Txs, O::Implied) => 0x9A,
        (M::Tsx, O::Implied) => 0xBA,
        (M::Clc, O::Implied) => 0x18,
        (M::Sec, O::Implied) => 0x38,
        (M::Adc, O::Zero(_)) => 0x65,
        (M::Adc, O::Indirect(_)) => 0x71,
        (M::Sbc, O::Indirect(_)) => 0xF1,
        (M::And, O::Indirect(_)) => 0x31,
        (M::Ora, O::Indirect(_)) => 0x11,
        (M::Eor, O::Indirect(_)) => 0x51,
        (M::Cmp, O::Indirect(_)) => 0xD1,
        (M::Adc, O::Imm(_)) => 0x69,
        (M::Sbc, O::Zero(_)) => 0xE5,
        (M::Sbc, O::Imm(_)) => 0xE9,
        (M::Cmp, O::Imm(_)) => 0xC9,
        (M::Cmp, O::Zero(_)) => 0xC5,
        (M::Cpx, O::Imm(_)) => 0xE0,
        (M::Cpx, O::Zero(_)) => 0xE4,
        (M::Inc, O::Zero(_)) => 0xE6,
        (M::Dec, O::Zero(_)) => 0xC6,
        (M::Rts, O::Implied) => 0x60,
        (M::Jsr, O::Abs(_)) => 0x20,
        (M::Jmp, O::Abs(_)) => 0x4C,
        _ => panic!("no such instruction on this machine"),
    }
}

/// Returns whether the instruction is a jump or a return. The next instruction
/// then runs only if something branches to it.
const fn ends_flow(inst: Inst) -> bool {
    inst.is_jump()
        || matches!(
            inst,
            Inst::Op {
                mnemonic: Mnemonic::Rts,
                ..
            }
        )
}

/// Returns whether execution can continue from this instruction to the next.
/// Data in a table is never executed, so it returns false for data.
const fn falls(inst: Inst) -> bool {
    !ends_flow(inst) && !matches!(inst, Inst::Word(_) | Inst::Address(_) | Inst::Byte(_))
}

/// Merges a piece of a function into the piece before it if it contains no
/// short branches. Pieces are placed separately only to keep their branches
/// from crossing a page.
fn merge_straight(
    ranges: &[Range<usize>],
    runs: Vec<place::Run>,
    joined: &[bool],
) -> (Vec<Range<usize>>, Vec<place::Run>, Vec<bool>) {
    let mut merged: (Vec<Range<usize>>, Vec<place::Run>, Vec<bool>) = Default::default();
    for ((range, run), &joins) in ranges.iter().zip(runs).zip(joined) {
        match (merged.0.last_mut(), merged.1.last_mut()) {
            (Some(last), Some(before))
                if joins && run.loops.is_empty() && run.forward.is_empty() =>
            {
                last.end = range.end;
                before.size += run.size;
            }
            _ => {
                merged.0.push(range.clone());
                merged.1.push(run);
                merged.2.push(joins);
            }
        }
    }
    merged
}

#[derive(Clone, Default)]
pub(crate) struct Assembler {
    code: Code<Inst>,
    origin: u16,
    /// The state after the last instruction. Instruction selection reads it
    /// while the code is being written, so it is updated on every instruction.
    state: MachineState,
    /// For each label, the facts that hold on every edge to it written so far.
    /// `None` until the first edge is written.
    arriving: Vec<Option<MachineState>>,
    /// For each bound label, the state that the code after it relies on. An
    /// edge written later must agree with it.
    assumed: Vec<Option<MachineState>>,
    unreached: bool,
    /// Zero-page bytes that are read by something other than an instruction.
    /// For example, sim65 reads a hook's arguments through `CSP`.
    outside: Vec<u8>,
    /// A bit for each zero-page byte that has been stored and not read since.
    /// The bits are cleared at every label, branch, call and jump, because the
    /// byte may be read on the other path.
    stored: [u64; 4],
    stores: Vec<usize>,
    /// The byte that `inc` or `dec` last changed, while N and Z still reflect
    /// its value.
    stepped: Option<u8>,
    /// Zero-page bytes that nothing reads after the next branch.
    dead_at_branch: Vec<u8>,
    /// Addresses that end the program when it jumps to them, such as sim65's
    /// exit hook. Nothing reads the program's zero page after that.
    ends: Vec<u16>,
    /// Labels at the start of functions and tables that can be placed anywhere
    /// in the image, because execution never falls into them.
    movable: Vec<Label>,
    /// The zero-page byte that `X` holds while a loop counts in `X`.
    ///
    /// The byte in memory is out of date until [`Self::give_back_x`] stores it.
    /// Until then, no instruction may read or write the byte or change `X` in
    /// any other way.
    owned_x: Option<u8>,
    /// The zero-page byte that `Y` holds while a loop keeps its index in `Y`,
    /// and the name of the index. The same rules apply as for `owned_x`.
    owned_y: Option<(u8, u32)>,
}

impl Assembler {
    pub(crate) fn pushes(&self) -> bool {
        self.code.insts().iter().any(|inst| match *inst {
            Inst::Op { mnemonic, .. } | Inst::Absolute { mnemonic, .. } => mnemonic.pushes(),
            Inst::Branch { .. }
            | Inst::Half { .. }
            | Inst::Word(_)
            | Inst::Address(_)
            | Inst::Byte(_) => false,
        })
    }

    /// Records that something other than an instruction reads this byte, so
    /// that stores to it are kept.
    pub(crate) fn read_outside(&mut self, at: u8) {
        self.outside.push(at);
    }

    pub(crate) const fn origin(&self) -> u16 {
        self.origin
    }

    pub(crate) fn new(origin: u16) -> Self {
        Self {
            origin,
            stores: vec![0; 256],
            ..Self::default()
        }
    }

    pub(crate) fn label(&mut self) -> Label {
        self.arriving.push(None);
        self.assumed.push(None);
        self.code.label()
    }

    /// Binds a label that is reached only by falling into it or by edges
    /// already written. An edge written later must agree with the state assumed
    /// here. For a loop's head, use [`Self::bind_reentered`].
    pub(crate) fn bind(&mut self, label: Label) {
        // A jump to the next instruction does nothing.
        if self.jumps_to() == Some(label) {
            self.code.remove(self.code.insts().len() - 1);
        }
        self.branch_over_jump(label);
        let arriving = self.arriving[label.index()].take();
        self.state = match (arriving, self.unreached) {
            (Some(arriving), false) => arriving.join(self.state),
            (Some(arriving), true) => arriving,
            (None, false) => self.state,
            (None, true) => self.unknown(),
        };
        self.place(label);
    }

    /// Binds a label without assuming anything about the registers and flags.
    /// Use it for a loop's head, which is reached again later, and for a
    /// function's start, which is reached from calls anywhere.
    pub(crate) fn bind_reentered(&mut self, label: Label) {
        self.arriving[label.index()] = None;
        self.state = MachineState::UNKNOWN;
        self.place(label);
    }

    /// Binds a loop's head like [`Self::bind_reentered`], except that every
    /// edge to it leaves the number `y` in `Y`, if there is one. A byte that
    /// `X` or `Y` holds for the loop is still known too.
    pub(crate) fn bind_reentered_holding(&mut self, label: Label, y: Option<u8>) {
        self.arriving[label.index()] = None;
        self.state = self.unknown();
        if let Some(past) = y {
            self.state.y = Some(YIndex {
                named: NUMBER,
                past,
            });
        }
        self.place(label);
    }

    /// Returns a state in which only the bytes that `X` and `Y` hold for a loop
    /// are known. Every edge inside the loop keeps them in those registers.
    const fn unknown(&self) -> MachineState {
        let mut state = MachineState::UNKNOWN;
        if let Some(at) = self.owned_x {
            state.x = Register {
                number: None,
                place: Some(at),
            };
        }
        if let Some((_, named)) = self.owned_y {
            state.y = Some(YIndex { named, past: 0 });
        }
        state
    }

    /// Moves the byte at `at` into `X` until [`Self::give_back_x`] or
    /// [`Self::drop_x`]. See `owned_x` for the rules that apply until then.
    pub(crate) fn own_x(&mut self, at: u8) {
        assert!(self.owned_x.is_none(), "X holds one byte at a time");
        if !self.state.x.contains(ByteOperand::Zero(at)) {
            self.ldx_zp(at);
        }
        self.owned_x = Some(at);
    }

    /// Like [`Self::own_x`], but loads the byte's first value from `from`. The
    /// byte at `at` isn't written.
    pub(crate) fn own_x_from(&mut self, at: u8, from: ByteOperand) {
        assert!(self.owned_x.is_none(), "X holds one byte at a time");
        match from {
            ByteOperand::Imm(value) => self.ldx_imm(value),
            ByteOperand::Zero(byte) => self.ldx_zp(byte),
        }
        self.owned_x = Some(at);
        self.state.x.place = Some(at);
    }

    pub(crate) const fn owns_x(&self, at: u8) -> bool {
        matches!(self.owned_x, Some(owned) if owned == at)
    }

    /// Adds one to the byte that `X` holds, or subtracts one from it.
    pub(crate) fn step_x(&mut self, up: bool) {
        let at = self.owned_x.expect("a byte X holds");
        self.owned_x = None;
        self.op(
            if up { Mnemonic::Inx } else { Mnemonic::Dex },
            Operand::Implied,
        );
        self.owned_x = Some(at);
        self.state.x.place = Some(at);
    }

    /// Stores the byte that `X` holds, after which instructions can use its
    /// zero-page address again.
    pub(crate) fn give_back_x(&mut self) {
        let at = self.owned_x.take().expect("a byte X holds");
        self.stx_zp(at);
    }

    /// Undoes [`Self::give_back_x`] for the code that follows. `X` must still
    /// contain the byte.
    pub(crate) fn retake_x(&mut self, at: u8) {
        assert!(
            self.unreached || self.state.x.contains(ByteOperand::Zero(at)),
            "X still holds the byte it takes over again"
        );
        self.owned_x = Some(at);
    }

    /// Releases `X` after the loop without storing the byte. Use it when
    /// nothing reads the byte's address again. The byte in memory may be out of
    /// date, so `X` is no longer known to equal it.
    pub(crate) fn drop_x(&mut self) {
        if let Some(at) = self.owned_x.take()
            && self.state.x.place == Some(at)
        {
            self.state.x.place = None;
        }
    }

    /// Moves the byte at `at` into `Y` until [`Self::give_back_y`] or
    /// [`Self::drop_y`], loading its first value from `from` if there is one.
    /// See `owned_y` for the rules that apply until then.
    ///
    /// `named` is the name of the loop's index. It refers to the current value
    /// of the index, so [`Self::y_past`] still returns zero for it after
    /// [`Self::step_y`].
    pub(crate) fn own_y(&mut self, at: u8, named: u32, from: Option<ByteOperand>) {
        assert!(self.owned_y.is_none(), "Y holds one byte at a time");
        match from {
            Some(ByteOperand::Imm(value)) => self.op(Mnemonic::Ldy, Operand::Imm(value)),
            Some(ByteOperand::Zero(byte)) => self.ldy_zp(byte),
            None => self.ldy_zp(at),
        }
        self.owned_y = Some((at, named));
        self.record_y(named, 0);
    }

    pub(crate) const fn is_in_y(&self, byte: ByteOperand) -> bool {
        matches!(byte, ByteOperand::Zero(at) if self.owns_y(at))
    }

    pub(crate) const fn owns_y(&self, at: u8) -> bool {
        matches!(self.owned_y, Some((owned, _)) if owned == at)
    }

    /// Adds one to the byte that `Y` holds.
    pub(crate) fn step_y(&mut self) {
        let (at, named) = self.owned_y.take().expect("a byte Y holds");
        self.iny();
        self.owned_y = Some((at, named));
        self.record_y(named, 0);
    }

    /// Stores the byte that `Y` holds, after which instructions can use its
    /// zero-page address again.
    pub(crate) fn give_back_y(&mut self) {
        let (at, _) = self.owned_y.take().expect("a byte Y holds");
        self.op(Mnemonic::Sty, Operand::Zero(at));
    }

    /// Undoes [`Self::give_back_y`] for the code that follows. `Y` must still
    /// contain the byte.
    pub(crate) fn retake_y(&mut self, at: u8, named: u32) {
        assert!(
            self.unreached || self.y_past(named) == Some(0),
            "Y still holds the byte it takes over again"
        );
        self.owned_y = Some((at, named));
    }

    /// Releases `Y` after the loop without storing the byte. Use it when
    /// nothing reads the byte's address again.
    pub(crate) const fn drop_y(&mut self) {
        self.owned_y = None;
    }

    /// Replaces a branch over a `jmp` with one branch.
    ///
    /// For example, `bcs exit; jmp head; exit:` becomes `bcc head; exit:`. If
    /// the new branch is within reach, that saves three bytes, and two cycles
    /// each time it goes to `head`.
    fn branch_over_jump(&mut self, label: Label) {
        let count = self.code.insts().len();
        if count < 2 || self.code.labelled_from(count - 1) {
            return;
        }
        let (
            Inst::Branch { cc, to },
            Inst::Absolute {
                mnemonic: Mnemonic::Jmp,
                to: target,
            },
        ) = (self.code.insts()[count - 2], self.code.insts()[count - 1])
        else {
            return;
        };
        if to == label {
            self.code.remove(count - 1);
            self.code.insts_mut()[count - 2] = Inst::Branch {
                cc: cc.flipped(),
                to: target,
            };
        }
    }

    fn place(&mut self, label: Label) {
        self.assumed[label.index()] = Some(self.state);
        self.unreached = false;
        self.stored = [0; 4];
        self.stepped = None;
        self.dead_at_branch.clear();
        self.code.bind(label);
    }

    /// Marks a bound label as the start of a function or table that can be
    /// placed anywhere, because execution never falls into it.
    pub(crate) fn movable(&mut self, label: Label) {
        self.movable.push(label);
    }

    pub(crate) fn jumps_to(&self) -> Option<Label> {
        match self.code.insts().last() {
            Some(&Inst::Absolute {
                mnemonic: Mnemonic::Jmp,
                to,
            }) => Some(to),
            _ => None,
        }
    }

    /// Records that nothing reads this byte after the next branch.
    /// [`Self::branch`] then removes an unread store to it. A label, a call or
    /// a jump before that branch cancels the record.
    pub(crate) fn mark_dead_at_branch(&mut self, at: u8) {
        self.dead_at_branch.push(at);
    }

    fn is_stored(&self, at: u8) -> bool {
        self.stored[usize::from(at >> 6)] & (1 << (at & 63)) != 0
    }

    /// Returns whether any store can still be removed by [`Self::mark_dead`].
    pub(crate) fn has_unread_stores(&self) -> bool {
        self.stored != [0; 4]
    }

    /// Records that nothing reads this byte before it is next written, and
    /// removes the last store to it if nothing has read it. Stores before the
    /// last label, branch, call or jump are kept.
    pub(crate) fn mark_dead(&mut self, at: u8) {
        if !self.is_stored(at) || self.outside.contains(&at) {
            return;
        }
        self.stored[usize::from(at >> 6)] &= !(1 << (at & 63));
        let index = self.stores[usize::from(at)];
        self.code.remove(index);
        // Removing the instruction moved every later store down by one.
        for byte in u8::MIN..=u8::MAX {
            if self.stored[usize::from(byte >> 6)] == 0 {
                continue;
            }
            if self.is_stored(byte) && self.stores[usize::from(byte)] > index {
                self.stores[usize::from(byte)] -= 1;
            }
        }
        // The byte in memory no longer has the value that was stored, so no
        // register equals it. If `X` holds the byte for a loop, `X` is still
        // right.
        let forgets_x = self.owned_x != Some(at);
        for (register, forgets) in [(&mut self.state.acc, true), (&mut self.state.x, forgets_x)] {
            if forgets && register.place == Some(at) {
                register.place = None;
            }
        }
    }

    fn follow_stores(&mut self, mnemonic: Mnemonic, operand: Operand) {
        use Mnemonic as M;
        let stepped = self.stepped.take();
        match (mnemonic, operand) {
            // A call may read any byte, and execution doesn't continue past a
            // jump or a return.
            (M::Jsr | M::Jmp | M::Rts, _) => self.stored = [0; 4],
            (M::Sta | M::Stx | M::Sty, Operand::Zero(at)) => {
                self.mark_dead(at);
                self.stores[usize::from(at)] = self.code.insts().len();
                self.stored[usize::from(at >> 6)] |= 1 << (at & 63);
                self.stepped = stepped.filter(|&byte| byte != at);
            }
            (M::Inc | M::Dec, Operand::Zero(at)) => {
                self.stored[usize::from(at >> 6)] &= !(1 << (at & 63));
                self.stepped = Some(at);
            }
            (_, Operand::Zero(at)) => self.stored[usize::from(at >> 6)] &= !(1 << (at & 63)),
            (_, Operand::Indirect(at)) => {
                let next = at.wrapping_add(1);
                self.stored[usize::from(at >> 6)] &= !(1 << (at & 63));
                self.stored[usize::from(next >> 6)] &= !(1 << (next & 63));
            }
            (M::Clc | M::Sec, _) => self.stepped = stepped,
            (_, Operand::Implied | Operand::Imm(_) | Operand::Abs(_)) => {}
        }
    }

    /// Records the state at a jump, branch or call to `label`.
    ///
    /// # Panics
    /// Panics if the label is already bound and the state doesn't agree with
    /// the one assumed there, because the code after the label may rely on it.
    fn record_edge(&mut self, label: Label, state: MachineState) {
        if let Some(assumed) = self.assumed[label.index()] {
            assert!(
                assumed.join(state) == assumed,
                "an edge into a bound label contradicts what it assumed"
            );
            return;
        }
        let arriving = &mut self.arriving[label.index()];
        *arriving = Some(arriving.map_or(state, |known| known.join(state)));
    }

    /// Returns whether [`Self::load`] would write an instruction. Instruction
    /// selection uses this to start a commutative operation with the operand
    /// that is already in `A`.
    pub(crate) const fn needs_load(&self, byte: ByteOperand) -> bool {
        !self.state.acc.contains(byte)
    }

    pub(crate) const fn is_in_x(&self, byte: ByteOperand) -> bool {
        self.state.x.contains(byte)
    }

    pub(crate) const fn is_reflected_in_z(&self, byte: ByteOperand) -> bool {
        match self.state.flags.from {
            Some(Reg::A) => self.state.acc.contains(byte),
            Some(Reg::X) => self.state.x.contains(byte),
            None => {
                matches!((self.stepped, byte), (Some(at), ByteOperand::Zero(known)) if at == known)
            }
        }
    }

    /// Loads the byte into `A`, unless `A` already contains it. N and Z may
    /// then not reflect the byte. Before you branch on them directly, check
    /// [`Self::is_reflected_in_z`].
    pub(crate) fn load(&mut self, byte: ByteOperand) {
        if !self.needs_load(byte) {
            return;
        }
        match byte {
            ByteOperand::Imm(value) => self.lda_imm(value),
            ByteOperand::Zero(at) => self.lda_zp(at),
        }
    }

    pub(crate) fn copy_byte(&mut self, from: ByteOperand, to: u8) {
        self.load(from);
        self.sta_zp(to);
    }

    fn number(&self, operand: Operand) -> Option<u8> {
        match operand {
            Operand::Imm(value) => Some(value),
            Operand::Zero(at) => [self.state.acc, self.state.x]
                .into_iter()
                .find_map(|register| {
                    (register.place == Some(at))
                        .then_some(register.number)
                        .flatten()
                }),
            Operand::Implied | Operand::Indirect(_) | Operand::Abs(_) => None,
        }
    }

    fn after(&self, mnemonic: Mnemonic, operand: Operand) -> MachineState {
        let mut state = self.effect(mnemonic, operand);
        state.flags.from = self.nz_from(mnemonic, operand);
        state
    }

    const fn nz_from(&self, mnemonic: Mnemonic, operand: Operand) -> Option<Reg> {
        use Mnemonic as M;
        match (mnemonic, operand) {
            (M::Lda | M::Adc | M::Sbc | M::And | M::Ora | M::Eor, _)
            | (M::Asl | M::Rol | M::Lsr | M::Ror, Operand::Implied) => Some(Reg::A),
            (M::Ldx | M::Dex | M::Inx | M::Tsx, _) => Some(Reg::X),
            (M::Sta | M::Stx | M::Sty | M::Clc | M::Sec | M::Txs | M::Jmp | M::Rts, _) => {
                self.state.flags.from
            }
            _ => None,
        }
    }

    /// Returns what is known of `X` after a write to `operand`. A byte that `X`
    /// holds for a loop is never written in memory, even through a pointer, so
    /// `X` is unaffected.
    fn x_after_write(&self, x: Register, operand: Operand) -> Register {
        if self.owned_x.is_some() {
            x
        } else {
            overwritten(x, operand)
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive arm per machine instruction family"
    )]
    fn effect(&self, mnemonic: Mnemonic, operand: Operand) -> MachineState {
        use Mnemonic as M;
        let before = self.state;
        match mnemonic {
            M::Lda => self.after_load(operand),
            M::Ldx => self.after_load_x(operand),
            M::Sta => {
                let acc = stored(before.acc, operand);
                let x = self.x_after_write(before.x, operand);
                MachineState { acc, x, ..before }
            }
            M::Stx => {
                let acc = overwritten(before.acc, operand);
                let x = stored(before.x, operand);
                MachineState { acc, x, ..before }
            }
            M::Sty => MachineState {
                acc: overwritten(before.acc, operand),
                x: self.x_after_write(before.x, operand),
                ..before
            },
            M::Ldy => MachineState {
                flags: before.flags.with_nz(self.number(operand)),
                y: match operand {
                    Operand::Imm(value) => Some(YIndex {
                        named: NUMBER,
                        past: value,
                    }),
                    _ => None,
                },
                ..before
            },
            M::Iny | M::Dey => {
                let y = before.y.map(|YIndex { named, past }| {
                    let step = if mnemonic == M::Iny { 1 } else { u8::MAX };
                    YIndex {
                        named,
                        past: past.wrapping_add(step),
                    }
                });
                // If `Y` steps from a known number, N and Z are known too.
                let number = y.and_then(|held| (held.named == NUMBER).then_some(held.past));
                MachineState {
                    flags: before.flags.with_nz(number),
                    y,
                    ..before
                }
            }
            M::Tsx => MachineState {
                x: Register::NOTHING,
                flags: before.flags.with_nz(None),
                ..before
            },
            M::Dex | M::Inx => {
                let number = before.x.number.map(|value| {
                    if mnemonic == M::Dex {
                        value.wrapping_sub(1)
                    } else {
                        value.wrapping_add(1)
                    }
                });
                MachineState {
                    x: Register {
                        number,
                        place: None,
                    },
                    flags: before.flags.with_nz(number),
                    ..before
                }
            }
            M::Clc | M::Sec => MachineState {
                flags: Flags {
                    carry: Some(mnemonic == M::Sec),
                    ..before.flags
                },
                ..before
            },
            M::Cmp => self.after_compare(before.acc, operand),
            M::Cpx => self.after_compare(before.x, operand),
            M::Cpy => self.after_compare(Register::NOTHING, operand),
            M::And | M::Ora | M::Eor => self.after_logic(mnemonic, operand),
            M::Adc | M::Sbc => self.after_arithmetic(mnemonic, operand),
            M::Asl | M::Rol | M::Lsr | M::Ror => self.after_shift(mnemonic, operand),
            M::Inc | M::Dec => MachineState {
                acc: overwritten(before.acc, operand),
                x: self.x_after_write(before.x, operand),
                flags: before.flags.with_nz(None),
                y: before.y,
            },
            // The called routine may change every register and flag. After a
            // jump, the state doesn't matter, because execution doesn't
            // continue to the next instruction.
            M::Jsr => MachineState::UNKNOWN,
            M::Txs | M::Jmp | M::Rts => before,
        }
    }

    fn loaded(&self, operand: Operand) -> Register {
        let number = self.number(operand);
        match operand {
            Operand::Imm(value) => Register::containing(ByteOperand::Imm(value)),
            Operand::Zero(at) => Register {
                number,
                place: Some(at),
            },
            Operand::Implied | Operand::Indirect(_) | Operand::Abs(_) => Register {
                number,
                place: None,
            },
        }
    }

    fn after_load(&self, operand: Operand) -> MachineState {
        let acc = self.loaded(operand);
        MachineState {
            acc,
            flags: self.state.flags.with_nz(acc.number),
            ..self.state
        }
    }

    fn after_load_x(&self, operand: Operand) -> MachineState {
        let x = self.loaded(operand);
        MachineState {
            x,
            flags: self.state.flags.with_nz(x.number),
            ..self.state
        }
    }

    fn after_compare(&self, register: Register, operand: Operand) -> MachineState {
        let flags = match (register.number, self.number(operand)) {
            (Some(left), Some(right)) => self.state.flags.with_nz(Some(left.wrapping_sub(right))),
            _ => self.state.flags.with_nz(None),
        };
        // No byte is below zero, so a compare against zero always sets carry.
        let carry = match (register.number, self.number(operand)) {
            (Some(left), Some(right)) => Some(left >= right),
            (_, Some(0)) => Some(true),
            _ => None,
        };
        MachineState {
            flags: Flags { carry, ..flags },
            ..self.state
        }
    }

    fn after_logic(&self, mnemonic: Mnemonic, operand: Operand) -> MachineState {
        let number = self
            .state
            .acc
            .number
            .zip(self.number(operand))
            .map(|(left, right)| match mnemonic {
                Mnemonic::And => left & right,
                Mnemonic::Ora => left | right,
                Mnemonic::Eor => left ^ right,
                _ => unreachable!("a logical instruction"),
            });
        MachineState {
            acc: Register {
                number,
                place: None,
            },
            flags: self.state.flags.with_nz(number),
            ..self.state
        }
    }

    fn after_arithmetic(&self, mnemonic: Mnemonic, operand: Operand) -> MachineState {
        let known = self
            .state
            .acc
            .number
            .zip(self.number(operand))
            .zip(self.state.flags.carry);
        let Some(((left, right), carry)) = known else {
            return MachineState {
                acc: Register::NOTHING,
                flags: Flags::default(),
                ..self.state
            };
        };
        let (number, carry, overflow) = match mnemonic {
            Mnemonic::Adc => {
                let sum = u16::from(left) + u16::from(right) + u16::from(carry);
                let number = sum.to_le_bytes()[0];
                let overflow = (!(left ^ right) & (left ^ number) & 0x80) != 0;
                (number, sum > 0xFF, overflow)
            }
            Mnemonic::Sbc => {
                let subtrahend = u16::from(right) + u16::from(!carry);
                let number = left.wrapping_sub(subtrahend.to_le_bytes()[0]);
                let overflow = ((left ^ number) & (left ^ right) & 0x80) != 0;
                (number, u16::from(left) >= subtrahend, overflow)
            }
            _ => unreachable!("an arithmetic instruction"),
        };
        MachineState {
            acc: Register {
                number: Some(number),
                place: None,
            },
            flags: Flags {
                carry: Some(carry),
                overflow: Some(overflow),
                ..self.state.flags.with_nz(Some(number))
            },
            ..self.state
        }
    }

    fn after_shift(&self, mnemonic: Mnemonic, operand: Operand) -> MachineState {
        let before = self.state;
        let value = match operand {
            Operand::Implied => before.acc.number,
            _ => self.number(operand),
        };
        let known = value.zip(match mnemonic {
            Mnemonic::Rol | Mnemonic::Ror => before.flags.carry,
            Mnemonic::Asl | Mnemonic::Lsr => Some(false),
            _ => unreachable!("a shift instruction"),
        });
        let result = known.map(|(value, carry)| match mnemonic {
            Mnemonic::Asl => (value << 1, value & 0x80 != 0),
            Mnemonic::Rol => ((value << 1) | u8::from(carry), value & 0x80 != 0),
            Mnemonic::Lsr => (value >> 1, value & 1 != 0),
            Mnemonic::Ror => ((value >> 1) | (u8::from(carry) << 7), value & 1 != 0),
            _ => unreachable!("a shift instruction"),
        });
        let number = result.map(|(number, _)| number);
        let acc = match operand {
            Operand::Implied => Register {
                number,
                place: None,
            },
            _ => overwritten(before.acc, operand),
        };
        MachineState {
            acc,
            x: self.x_after_write(before.x, operand),
            flags: Flags {
                carry: result.map(|(_, carry)| carry),
                ..before.flags.with_nz(number)
            },
            y: before.y,
        }
    }

    /// Returns the bytes of the image.
    ///
    /// # Panics
    ///
    /// Panics if a label was never bound, or if the image ends past 64 KiB.
    #[cfg(test)]
    pub(crate) fn finish(self) -> Vec<u8> {
        self.settle()
            .unwrap_or_else(|end| panic!("an image within 64 KiB, not ending at {end:#x}"))
            .bytes()
            .0
    }

    /// Decides the width of every branch, which determines the size of the
    /// image. Placing the runs later doesn't change the size.
    ///
    /// # Errors
    /// Returns the address where the image would end if that is past the 64 KiB
    /// that a 6502 can address.
    pub(crate) fn settle(mut self) -> Result<Settled, usize> {
        self.drop_unread_stores();
        self.thread_jumps();
        self.drop_repeated_jumps();
        self.drop_stores_before_ends();
        let layout = self.settle_widths();
        let end = usize::from(self.origin) + layout.offsets().last().copied().unwrap_or(0);
        if end > 0x1_0000 {
            return Err(end);
        }
        Ok(Settled { asm: self, layout })
    }

    fn write(&self, inst: Inst, id: usize, layout: &Layout, bytes: &mut Vec<u8>) {
        let at = layout.offsets();
        match inst {
            Inst::Op { mnemonic, operand } => {
                bytes.push(opcode(mnemonic, operand));
                match operand {
                    Operand::Implied => {}
                    Operand::Imm(byte) | Operand::Zero(byte) | Operand::Indirect(byte) => {
                        bytes.push(byte);
                    }
                    Operand::Abs(address) => bytes.extend_from_slice(&address.to_le_bytes()),
                }
            }
            Inst::Word(word) => bytes.extend_from_slice(&word.to_le_bytes()),
            Inst::Address(to) => bytes.extend_from_slice(&self.address(at, to).to_le_bytes()),
            Inst::Byte(byte) => bytes.push(byte),
            Inst::Absolute { mnemonic, to } => {
                bytes.push(opcode(mnemonic, Operand::Abs(0)));
                bytes.extend_from_slice(&self.address(at, to).to_le_bytes());
            }
            Inst::Half { to, half } => {
                let [low, high] = self.address(at, to).to_le_bytes();
                let byte = match half {
                    Half::Low => low,
                    Half::High => high,
                };
                bytes.extend_from_slice(&[0xA9, byte]);
            }
            Inst::Branch { cc, to } => {
                if layout.width(id).is_long() {
                    // The inverse branch skips the `jmp`, which is three bytes.
                    bytes.extend_from_slice(&[cc.inverse_opcode(), 3, 0x4C]);
                    bytes.extend_from_slice(&self.address(at, to).to_le_bytes());
                } else {
                    let step = self.step_to(at, id, to, 2);
                    let step = i8::try_from(step).expect("a branch that reaches");
                    bytes.extend_from_slice(&[cc.opcode(), step.cast_unsigned()]);
                }
            }
        }
    }

    /// Removes stores to zero-page bytes that nothing in the program reads. A
    /// load through a pointer doesn't count as a read of them, because pointers
    /// never point into the zero page.
    fn drop_unread_stores(&mut self) {
        let read = self.bytes_read();
        let kept: Vec<bool> = self
            .code
            .insts()
            .iter()
            .map(|inst| match *inst {
                Inst::Op {
                    mnemonic: Mnemonic::Sta | Mnemonic::Stx | Mnemonic::Sty,
                    operand: Operand::Zero(at),
                } => read[usize::from(at)],
                _ => true,
            })
            .collect();
        self.code.keep(&kept);
    }

    /// Retargets a jump or branch that leads to a `jmp`, so that it goes
    /// straight to where that `jmp` goes. This saves the cycles of the second
    /// jump.
    fn thread_jumps(&mut self) {
        for at in 0..self.code.insts().len() {
            // Each step follows one more jump. Only a cycle of jumps could take
            // more steps than there are instructions.
            for _ in 0..self.code.insts().len() {
                let (to, branch) = match self.code.insts()[at] {
                    Inst::Absolute {
                        mnemonic: Mnemonic::Jmp,
                        to,
                    } => (to, None),
                    Inst::Branch { cc, to } => (to, Some(cc)),
                    _ => break,
                };
                let landing = self
                    .code
                    .position(to)
                    .and_then(|id| self.code.insts().get(id))
                    .copied();
                match (landing, branch) {
                    (Some(next), None) if next.is_jump() && next != self.code.insts()[at] => {
                        self.code.insts_mut()[at] = next;
                    }
                    (
                        Some(Inst::Absolute {
                            mnemonic: Mnemonic::Jmp,
                            to: on,
                        }),
                        Some(cc),
                    ) if on != to => {
                        self.code.insts_mut()[at] = Inst::Branch { cc, to: on };
                    }
                    _ => break,
                }
            }
        }
    }

    /// Removes a jump to the next instruction, and a jump that is followed by
    /// an identical one. The second case happens when an arm of a branch and
    /// the code after it both jump to the same place.
    fn drop_repeated_jumps(&mut self) {
        let insts = self.code.insts();
        let kept: Vec<_> = (0..insts.len())
            .map(|at| {
                let to_next = matches!(insts[at], Inst::Absolute { mnemonic: Mnemonic::Jmp, to }
                    if self.code.position(to) == Some(at + 1));
                let repeated =
                    at + 1 < insts.len() && insts[at].is_jump() && insts[at] == insts[at + 1];
                !(to_next || repeated)
            })
            .collect();
        self.code.keep(&kept);
    }

    /// Removes stores that are followed by the end of the program without a
    /// read. For example, in `sta $20; jmp exit` nothing reads `$20`.
    ///
    /// Run this after [`Self::thread_jumps`], which gives each arm that leads
    /// to the end its own jump there.
    fn drop_stores_before_ends(&mut self) {
        if self.ends.is_empty() {
            return;
        }
        let insts = self.code.insts();
        let mut kept = vec![true; insts.len()];
        for (end, inst) in insts.iter().enumerate() {
            if !matches!(*inst, Inst::Op { mnemonic: Mnemonic::Jmp, operand: Operand::Abs(to) }
                if self.ends.contains(&to))
            {
                continue;
            }
            self.drop_unread_before(insts, end, &mut kept);
        }
        self.code.keep(&kept);
    }

    /// Clears `kept` for each store that nothing reads before the jump at
    /// `end`, which ends the program. The search goes back only to the nearest
    /// branch, jump, call or return.
    fn drop_unread_before(&self, insts: &[Inst], end: usize, kept: &mut [bool]) {
        let mut read = [false; 256];
        for &at in &self.outside {
            read[usize::from(at)] = true;
        }
        for at in (0..end).rev() {
            match insts[at] {
                Inst::Op {
                    mnemonic: Mnemonic::Sta | Mnemonic::Stx | Mnemonic::Sty,
                    operand: Operand::Zero(byte),
                } => {
                    kept[at] &= read[usize::from(byte)];
                    // An earlier store to this byte is overwritten here, so it
                    // is unread unless something read it in between.
                    read[usize::from(byte)] = self.outside.contains(&byte);
                }
                Inst::Op {
                    mnemonic: Mnemonic::Jmp | Mnemonic::Jsr | Mnemonic::Rts,
                    ..
                }
                | Inst::Branch { .. }
                | Inst::Absolute { .. }
                | Inst::Word(_)
                | Inst::Address(_)
                | Inst::Byte(_) => break,
                Inst::Op {
                    operand: Operand::Zero(byte),
                    ..
                } => read[usize::from(byte)] = true,
                Inst::Op {
                    operand: Operand::Indirect(byte),
                    ..
                } => {
                    read[usize::from(byte)] = true;
                    read[usize::from(byte.wrapping_add(1))] = true;
                }
                // The instruction can also name a zero-page byte by its 16-bit
                // address.
                Inst::Op {
                    operand: Operand::Abs(at),
                    ..
                } if at < 0x100 => read[usize::from(at)] = true,
                Inst::Op { .. } | Inst::Half { .. } => {}
            }
        }
    }

    fn bytes_read(&self) -> [bool; 256] {
        let mut read = [false; 256];
        for &at in &self.outside {
            read[usize::from(at)] = true;
        }
        for inst in self.code.insts() {
            let Inst::Op { mnemonic, operand } = *inst else {
                continue;
            };
            match (mnemonic, operand) {
                (Mnemonic::Sta | Mnemonic::Stx | Mnemonic::Sty, Operand::Zero(_)) => {}
                // Only the pair itself is read, because pointers never point
                // into the zero page.
                (_, Operand::Indirect(at)) => {
                    read[usize::from(at)] = true;
                    read[usize::from(at.wrapping_add(1))] = true;
                }
                // This includes `inc` and `asl`, which read the byte before
                // they write it.
                (_, Operand::Zero(at)) => read[usize::from(at)] = true,
                _ => {}
            }
        }
        read
    }

    /// Reorders the runs of the image so that fewer branches cross a page, as
    /// [`crate::place`] describes. Returns the new layout and the offset of the
    /// program's first instruction.
    fn place_runs(&mut self, layout: Layout) -> (Layout, usize) {
        let at = layout.offsets();
        let origin = usize::from(self.origin);
        let crosses = self
            .short_branches(&layout)
            .into_iter()
            .any(|(low, high, _)| {
                at[high] - at[low] < 0x100 && (origin + at[low]) >> 8 != (origin + at[high]) >> 8
            });
        if !crosses {
            return (layout, 0);
        }
        let insts = self.code.insts();
        let branches: Vec<(usize, usize)> = (0..insts.len())
            .filter_map(|id| match insts[id] {
                Inst::Branch { to, .. } => Some((id, self.code.position(to)?)),
                _ => None,
            })
            .collect();
        let Some((ranges, joined)) = self.runs(&branches) else {
            return (layout, 0);
        };
        let (ranges, runs, joined) =
            merge_straight(&ranges, self.measure(&layout, &ranges), &joined);
        let placed_at = place::place(usize::from(self.origin), &runs, &joined);
        // Placement usually changes nothing, and then the layout already
        // measured is still right.
        if ranges
            .iter()
            .zip(&placed_at)
            .all(|(range, &placed)| at[range.start] == placed)
        {
            return (layout, 0);
        }
        let entry = placed_at[0];
        let mut order: Vec<(usize, Range<usize>)> = placed_at.into_iter().zip(ranges).collect();
        order.sort_by_key(|(placed, range)| (*placed, range.start));
        self.lay_out(&layout, &order)
            .map_or((layout, 0), |placed| (placed, entry))
    }

    /// Returns the size of each run and the short branches inside it, measured
    /// from the start of the run.
    fn measure(&self, layout: &Layout, ranges: &[Range<usize>]) -> Vec<place::Run> {
        let at = layout.offsets();
        let mut runs: Vec<place::Run> = ranges
            .iter()
            .map(|range| place::Run {
                size: at[range.end] - at[range.start],
                loops: Vec::new(),
                forward: Vec::new(),
            })
            .collect();
        for (low, high, back) in self.short_branches(layout) {
            let within = ranges.partition_point(|range| range.start <= low) - 1;
            let range = &ranges[within];
            if high <= range.end {
                let start = at[range.start];
                let span = (at[low] - start, at[high] - start);
                let run = &mut runs[within];
                if back {
                    &mut run.loops
                } else {
                    &mut run.forward
                }
                .push(span);
            }
        }
        runs
    }

    /// Moves each run of code to the address in `order`. Distances within a run
    /// don't change.
    ///
    /// Returns `None` and changes nothing if a short branch to another run
    /// would no longer reach its target. Widening that branch would change the
    /// size of the image.
    fn lay_out(&mut self, layout: &Layout, order: &[(usize, Range<usize>)]) -> Option<Layout> {
        let at = layout.offsets();
        let mut moved = vec![0; at.len()];
        for (address, range) in order {
            let start = at[range.start];
            for id in range.clone() {
                moved[id] = address + at[id] - start;
            }
        }
        moved[at.len() - 1] = at[at.len() - 1];
        let reaches =
            (0..at.len() - 1).all(|id| layout.width(id).is_long() || !self.misses(&moved, id));
        if !reaches {
            return None;
        }
        let mut widths = Vec::with_capacity(at.len());
        let mut offsets = Vec::with_capacity(at.len());
        for (_, range) in order {
            widths.extend(range.clone().map(|id| layout.width(id)));
            offsets.extend(range.clone().map(|id| moved[id]));
        }
        offsets.push(moved[at.len() - 1]);
        let runs: Vec<Range<usize>> = order.iter().map(|(_, range)| range.clone()).collect();
        self.code.reorder(&runs);
        Some(Layout::new(widths, offsets))
    }

    /// Returns the short branches. For each, the two numbers are the positions
    /// of its target and of the instruction after it, with the lower one first.
    /// The flag is true for a backward branch.
    ///
    /// A branch that is taken costs an extra cycle if those two positions are
    /// on different pages. Long branches are left out because a `jmp` costs the
    /// same everywhere.
    fn short_branches(&self, layout: &Layout) -> Vec<(usize, usize, bool)> {
        let insts = self.code.insts();
        (0..insts.len())
            .filter_map(|id| match insts[id] {
                Inst::Branch { to, .. } if !layout.width(id).is_long() => {
                    let to = self.code.position(to)?;
                    Some((to.min(id + 1), to.max(id + 1), to <= id))
                }
                _ => None,
            })
            .collect()
    }

    /// Splits the code into runs that execution never falls into, in the order
    /// they were written. The flag of a run is true if it continues the
    /// function of the run before it.
    ///
    /// `branches` contains the position of each branch and of its target.
    /// Returns `None` if execution can continue past the last instruction,
    /// because then no code may be placed after it.
    fn runs(&self, branches: &[(usize, usize)]) -> Option<(Vec<Range<usize>>, Vec<bool>)> {
        let insts = self.code.insts();
        let count = insts.len();
        if count == 0 || falls(insts[count - 1]) {
            return None;
        }
        let mut starts: Vec<usize> = self
            .movable
            .iter()
            .filter_map(|&label| self.code.position(label))
            .filter(|&start| 0 < start && start < count && !falls(insts[start - 1]))
            .collect();
        starts.sort_unstable();
        starts.dedup();
        // A function is cut only after a jump or a return, so execution never
        // falls into the next piece. It is also never cut between a branch and
        // its target unless the target is in another function or table.
        let mut inside = vec![0_i32; count + 1];
        for &(id, to) in branches {
            inside[id.min(to) + 1] += 1;
            inside[id.max(to) + 1] -= 1;
        }
        let mut depth = 0;
        let mut next = starts.iter().peekable();
        let (mut bounds, mut joined) = (vec![0], vec![false]);
        for cut in 1..count {
            depth += inside[cut];
            let start = next.next_if_eq(&&cut).is_some();
            if start || (depth == 0 && ends_flow(insts[cut - 1])) {
                bounds.push(cut);
                joined.push(!start);
            }
        }
        bounds.push(count);
        let ranges = bounds.windows(2).map(|pair| pair[0]..pair[1]).collect();
        Some((ranges, joined))
    }

    fn settle_widths(&self) -> Layout {
        let insts = self.code.insts();
        code::settle(
            insts.len(),
            |id, width| insts[id].len(width),
            |at, id| self.misses(at, id),
        )
    }

    /// Returns whether the target of the branch at `id` is out of reach for a
    /// two-byte branch.
    fn misses(&self, at: &[usize], id: usize) -> bool {
        let Inst::Branch { to, .. } = self.code.insts()[id] else {
            return false;
        };
        i8::try_from(self.step_to(at, id, to, 2)).is_err()
    }

    fn address(&self, at: &[usize], label: Label) -> u16 {
        let position = self.code.position(label).expect("every label is bound");
        self.origin + u16::try_from(at[position]).expect("an image within 64 KiB")
    }

    fn step_to(&self, at: &[usize], from: usize, to: Label, width: usize) -> i32 {
        let target = self.code.position(to).expect("every label is bound");
        let after = i32::try_from(at[from] + width).expect("an image within 64 KiB");
        i32::try_from(at[target]).expect("an image within 64 KiB") - after
    }

    // In the methods below, a pair is two zero-page bytes, the low byte first.

    pub(crate) fn lda_imm(&mut self, value: u8) {
        self.op(Mnemonic::Lda, Operand::Imm(value));
    }

    pub(crate) fn lda_imm_half(&mut self, label: Label, half: Half) {
        // The address may be used to jump to the label from anywhere, so
        // nothing is known there.
        self.record_edge(label, MachineState::UNKNOWN);
        self.stepped = None;
        self.state = MachineState {
            acc: Register::NOTHING,
            flags: Flags {
                from: Some(Reg::A),
                ..self.state.flags.with_nz(None)
            },
            ..self.state
        };
        self.code.push(Inst::Half { to: label, half });
    }

    pub(crate) fn word(&mut self, value: u16) {
        self.state = MachineState::UNKNOWN;
        self.code.push(Inst::Word(value));
    }

    pub(crate) fn address_word(&mut self, label: Label) {
        self.state = MachineState::UNKNOWN;
        self.code.push(Inst::Address(label));
    }

    pub(crate) fn bytes(&mut self, values: &[u8]) {
        self.state = MachineState::UNKNOWN;
        for &value in values {
            self.code.push(Inst::Byte(value));
        }
    }

    pub(crate) fn lda_zp(&mut self, at: u8) {
        self.op(Mnemonic::Lda, Operand::Zero(at));
    }

    /// Stores `A`, unless the byte is already known to equal it.
    pub(crate) fn sta_zp(&mut self, at: u8) {
        if self.state.acc.place == Some(at) {
            return;
        }
        self.op(Mnemonic::Sta, Operand::Zero(at));
    }

    pub(crate) fn stx_zp(&mut self, at: u8) {
        self.op(Mnemonic::Stx, Operand::Zero(at));
    }

    /// Loads a byte that may be a hardware register. It can change without a
    /// store, so `A` isn't recorded as equal to it.
    pub(crate) fn lda_abs(&mut self, at: u16) {
        self.op(Mnemonic::Lda, Operand::Abs(at));
    }

    /// Stores without reading the byte first. `sta (pair),y` does read it,
    /// which matters for a hardware register that changes when it is read.
    pub(crate) fn sta_abs(&mut self, at: u16) {
        self.op(Mnemonic::Sta, Operand::Abs(at));
    }

    /// Loads from an address computed at run time. The registers have only
    /// eight bits, so the address must be in a zero-page pair.
    pub(crate) fn lda_ind_y(&mut self, pair: u8) {
        self.op(Mnemonic::Lda, Operand::Indirect(pair));
    }

    pub(crate) fn sta_ind_y(&mut self, pair: u8) {
        self.op(Mnemonic::Sta, Operand::Indirect(pair));
    }

    /// Applies an add, subtract, bitwise operation or compare to `A` and the
    /// byte at the address in `pair` plus `Y`.
    pub(crate) fn op_ind_y(&mut self, mnemonic: Mnemonic, pair: u8) {
        debug_assert!(matches!(
            mnemonic,
            Mnemonic::Adc
                | Mnemonic::Sbc
                | Mnemonic::And
                | Mnemonic::Ora
                | Mnemonic::Eor
                | Mnemonic::Cmp
        ));
        self.op(mnemonic, Operand::Indirect(pair));
    }

    /// Loads a number into `X`. If `X` is known to be one away from it, `inx`
    /// or `dex` does the same with one byte instead of two. Both take two
    /// cycles and set N and Z alike.
    pub(crate) fn ldx_imm(&mut self, value: u8) {
        match self.state.x.number {
            Some(known) if known.wrapping_sub(1) == value => self.dex(),
            Some(known) if known.wrapping_add(1) == value => {
                self.op(Mnemonic::Inx, Operand::Implied);
            }
            _ => self.op(Mnemonic::Ldx, Operand::Imm(value)),
        }
    }

    pub(crate) fn ldx_zp(&mut self, at: u8) {
        self.op(Mnemonic::Ldx, Operand::Zero(at));
    }

    /// Loads a number into `Y`, unless `Y` already contains it. N and Z are
    /// then not set from it, and no caller relies on them.
    ///
    /// If `Y` is known to be one away from the number, `iny` or `dey` is
    /// written instead. That takes the same two cycles and one byte less.
    pub(crate) fn ldy_imm(&mut self, value: u8) {
        match self.y_past(NUMBER) {
            Some(held) if held == value => {}
            Some(held) if held.checked_add(1) == Some(value) => self.iny(),
            Some(held) if held.checked_sub(1) == Some(value) => self.dey(),
            _ => self.op(Mnemonic::Ldy, Operand::Imm(value)),
        }
    }

    /// Returns how far `Y` is past the value called `named`, or `None` if `Y`
    /// isn't known to be based on that value.
    pub(crate) fn y_past(&self, named: u32) -> Option<u8> {
        self.state
            .y
            .and_then(|held| (held.named == named).then_some(held.past))
    }

    pub(crate) const fn record_y(&mut self, named: u32, past: u8) {
        self.state.y = Some(YIndex { named, past });
    }

    pub(crate) fn ldy_zp(&mut self, at: u8) {
        self.op(Mnemonic::Ldy, Operand::Zero(at));
    }

    pub(crate) fn dey(&mut self) {
        self.op(Mnemonic::Dey, Operand::Implied);
    }

    pub(crate) fn iny(&mut self) {
        self.op(Mnemonic::Iny, Operand::Implied);
    }

    pub(crate) fn dex(&mut self) {
        self.op(Mnemonic::Dex, Operand::Implied);
    }

    pub(crate) fn asl(&mut self) {
        self.op(Mnemonic::Asl, Operand::Implied);
    }

    pub(crate) fn rol(&mut self) {
        self.op(Mnemonic::Rol, Operand::Implied);
    }

    pub(crate) fn lsr(&mut self) {
        self.op(Mnemonic::Lsr, Operand::Implied);
    }

    pub(crate) fn ror(&mut self) {
        self.op(Mnemonic::Ror, Operand::Implied);
    }

    pub(crate) fn asl_zp(&mut self, at: u8) {
        self.op(Mnemonic::Asl, Operand::Zero(at));
    }

    pub(crate) fn rol_zp(&mut self, at: u8) {
        self.op(Mnemonic::Rol, Operand::Zero(at));
    }

    pub(crate) fn lsr_zp(&mut self, at: u8) {
        self.op(Mnemonic::Lsr, Operand::Zero(at));
    }

    pub(crate) fn ror_zp(&mut self, at: u8) {
        self.op(Mnemonic::Ror, Operand::Zero(at));
    }

    pub(crate) fn and_imm(&mut self, value: u8) {
        self.op(Mnemonic::And, Operand::Imm(value));
    }

    pub(crate) fn txs(&mut self) {
        self.op(Mnemonic::Txs, Operand::Implied);
    }

    pub(crate) fn tsx(&mut self) {
        self.op(Mnemonic::Tsx, Operand::Implied);
    }

    pub(crate) const fn known_carry(&self) -> Option<bool> {
        self.state.flags.carry
    }

    pub(crate) fn clc(&mut self) {
        if self.state.flags.carry != Some(false) {
            self.op(Mnemonic::Clc, Operand::Implied);
        }
    }

    pub(crate) fn sec(&mut self) {
        if self.state.flags.carry != Some(true) {
            self.op(Mnemonic::Sec, Operand::Implied);
        }
    }

    /// Records what the carry flag contains. The caller must have proved it
    /// from the ranges of the operands.
    pub(crate) const fn record_carry(&mut self, set: bool) {
        self.state.flags.carry = Some(set);
    }

    pub(crate) fn adc_zp(&mut self, at: u8) {
        self.op(Mnemonic::Adc, Operand::Zero(at));
    }

    pub(crate) fn adc_imm(&mut self, value: u8) {
        self.op(Mnemonic::Adc, Operand::Imm(value));
    }

    pub(crate) fn sbc_zp(&mut self, at: u8) {
        self.op(Mnemonic::Sbc, Operand::Zero(at));
    }

    pub(crate) fn sbc_imm(&mut self, value: u8) {
        self.op(Mnemonic::Sbc, Operand::Imm(value));
    }

    pub(crate) fn cmp_imm(&mut self, value: u8) {
        self.op(Mnemonic::Cmp, Operand::Imm(value));
    }

    pub(crate) fn cpx_imm(&mut self, value: u8) {
        self.op(Mnemonic::Cpx, Operand::Imm(value));
    }

    pub(crate) fn cpx_zp(&mut self, at: u8) {
        self.op(Mnemonic::Cpx, Operand::Zero(at));
    }

    pub(crate) fn cpy_imm(&mut self, value: u8) {
        self.op(Mnemonic::Cpy, Operand::Imm(value));
    }

    pub(crate) fn cpy_zp(&mut self, at: u8) {
        self.op(Mnemonic::Cpy, Operand::Zero(at));
    }

    pub(crate) fn inc_zp(&mut self, at: u8) {
        self.op(Mnemonic::Inc, Operand::Zero(at));
    }

    pub(crate) fn dec_zp(&mut self, at: u8) {
        self.op(Mnemonic::Dec, Operand::Zero(at));
    }

    pub(crate) fn cmp_zp(&mut self, at: u8) {
        self.op(Mnemonic::Cmp, Operand::Zero(at));
    }

    pub(crate) fn ora_zp(&mut self, at: u8) {
        self.op(Mnemonic::Ora, Operand::Zero(at));
    }

    pub(crate) fn logic(&mut self, mnemonic: Mnemonic, byte: ByteOperand) {
        debug_assert!(matches!(
            mnemonic,
            Mnemonic::And | Mnemonic::Ora | Mnemonic::Eor
        ));
        let operand = match byte {
            ByteOperand::Imm(value) => Operand::Imm(value),
            ByteOperand::Zero(at) => Operand::Zero(at),
        };
        self.op(mnemonic, operand);
    }

    pub(crate) fn jsr(&mut self, label: Label) {
        self.absolute(Mnemonic::Jsr, label);
    }

    pub(crate) fn jmp(&mut self, label: Label) {
        self.absolute(Mnemonic::Jmp, label);
    }

    pub(crate) fn jsr_abs(&mut self, at: u16, _back: Label) {
        self.op(Mnemonic::Jsr, Operand::Abs(at));
    }

    pub(crate) fn jmp_abs(&mut self, at: u16) {
        self.op(Mnemonic::Jmp, Operand::Abs(at));
    }

    /// Jumps to an address that ends the program.
    pub(crate) fn jmp_end(&mut self, at: u16) {
        if !self.ends.contains(&at) {
            self.ends.push(at);
        }
        self.jmp_abs(at);
    }

    pub(crate) fn rts(&mut self) {
        self.op(Mnemonic::Rts, Operand::Implied);
    }

    pub(crate) fn branch(&mut self, cc: Cc, label: Label) {
        if self.unreached {
            self.dead_at_branch.clear();
            return;
        }
        while let Some(at) = self.dead_at_branch.pop() {
            self.mark_dead(at);
        }
        match self.state.branch_taken(cc) {
            Some(false) => {}
            Some(true) => {
                self.record_edge(label, self.state);
                self.unreached = true;
                self.stored = [0; 4];
                self.code.push(Inst::Branch { cc, to: label });
            }
            None => {
                self.record_edge(label, self.state.after_branch(cc, Edge::Taken));
                self.state = self.state.after_branch(cc, Edge::NotTaken);
                self.stored = [0; 4];
                self.code.push(Inst::Branch { cc, to: label });
            }
        }
    }

    fn op(&mut self, mnemonic: Mnemonic, operand: Operand) {
        // Nothing can run this instruction until a label is bound.
        if self.unreached {
            return;
        }
        self.check_owned(mnemonic, operand);
        self.follow_stores(mnemonic, operand);
        self.state = self.after(mnemonic, operand);
        self.unreached |= matches!(mnemonic, Mnemonic::Jmp | Mnemonic::Rts);
        self.code.push(Inst::Op { mnemonic, operand });
    }

    /// Checks the rules of `owned_x` and `owned_y`.
    ///
    /// # Panics
    /// Panics if the instruction reads or writes a byte that `X` or `Y` holds
    /// for a loop, or changes that register.
    fn check_owned(&self, mnemonic: Mnemonic, operand: Operand) {
        use Mnemonic as M;
        let touches = |at: u8| match operand {
            Operand::Zero(byte) => byte == at,
            Operand::Indirect(pair) => pair == at || pair.wrapping_add(1) == at,
            Operand::Implied | Operand::Imm(_) | Operand::Abs(_) => false,
        };
        if let Some(at) = self.owned_x {
            assert!(
                !touches(at),
                "the byte X holds is read or written in its place: {mnemonic:?}"
            );
            assert!(
                !matches!(mnemonic, M::Ldx | M::Inx | M::Dex | M::Tsx | M::Jsr),
                "X is written while it holds a byte: {mnemonic:?}"
            );
        }
        if let Some((at, _)) = self.owned_y {
            assert!(
                !touches(at),
                "the byte Y holds is read or written in its place: {mnemonic:?}"
            );
            assert!(
                !matches!(mnemonic, M::Ldy | M::Iny | M::Dey | M::Jsr),
                "Y is written while it holds a byte: {mnemonic:?}"
            );
        }
    }

    /// Writes a `jmp` or `jsr`. Neither changes a register or a flag, so the
    /// current state also holds at the label.
    fn absolute(&mut self, mnemonic: Mnemonic, to: Label) {
        if self.unreached {
            return;
        }
        assert!(
            mnemonic != Mnemonic::Jsr || self.owned_x.is_none(),
            "a routine is called while X holds a byte"
        );
        assert!(
            mnemonic != Mnemonic::Jsr || self.owned_y.is_none(),
            "a routine is called while Y holds a byte"
        );
        self.record_edge(to, self.state);
        self.state = MachineState::UNKNOWN;
        self.unreached |= mnemonic == Mnemonic::Jmp;
        self.stored = [0; 4];
        self.stepped = None;
        self.dead_at_branch.clear();
        self.code.push(Inst::Absolute { mnemonic, to });
    }
}

/// An image in which the width of every branch is decided. Its runs haven't
/// been placed yet, but that doesn't change its size.
pub(crate) struct Settled {
    asm: Assembler,
    layout: Layout,
}

impl Settled {
    pub(crate) fn len(&self) -> usize {
        self.layout.offsets().last().copied().unwrap_or(0)
    }

    /// Places the runs so that fewer branches cross a page. Returns the bytes
    /// of the image and the offset of the program's first instruction.
    pub(crate) fn bytes(self) -> (Vec<u8>, usize) {
        let Self { mut asm, layout } = self;
        let (layout, entry) = asm.place_runs(layout);
        let at = layout.offsets();
        let mut bytes = Vec::with_capacity(at.last().copied().unwrap_or(0));
        for (id, inst) in asm.code.insts().iter().enumerate() {
            asm.write(*inst, id, &layout, &mut bytes);
        }
        (bytes, entry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_tracks_every_result_flag() {
        let mut asm = Assembler::new(0x200);
        asm.lda_imm(0x7F);
        asm.clc();
        asm.adc_imm(1);

        assert_eq!(asm.state.acc.number, Some(0x80));
        assert_eq!(asm.state.flags.carry, Some(false));
        assert_eq!(asm.state.flags.zero, Some(false));
        assert_eq!(asm.state.flags.negative, Some(true));
        assert_eq!(asm.state.flags.overflow, Some(true));

        // The addition left the carry clear, so this `clc` isn't written.
        asm.clc();
        assert_eq!(asm.finish(), [0xA9, 0x7F, 0x18, 0x69, 0x01]);
    }

    #[test]
    fn cpx_preserves_known_accumulator() {
        let mut asm = Assembler::new(0x200);
        asm.lda_imm(7);
        asm.sta_zp(0x20);
        asm.ldx_imm(0);
        asm.stx_zp(0x21);

        assert!(!asm.needs_load(ByteOperand::Zero(0x20)));
        assert!(asm.is_in_x(ByteOperand::Zero(0x21)));
        asm.cpx_imm(0);
        assert!(!asm.needs_load(ByteOperand::Zero(0x20)));
        assert_eq!(asm.state.flags.zero, Some(true));
        assert_eq!(asm.state.flags.carry, Some(true));

        // Nothing reads either byte from memory, so neither store is written.
        assert_eq!(asm.finish(), [0xA9, 0x07, 0xA2, 0x00, 0xE0, 0x00]);
    }

    #[test]
    fn stepped_byte_reflected_in_zero_flag() {
        let mut asm = Assembler::new(0x200);
        asm.lda_imm(1);
        asm.inc_zp(0x20);
        assert!(asm.is_reflected_in_z(ByteOperand::Zero(0x20)));
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x21)));
        // A store to another byte keeps the flags valid. A store to the same
        // byte doesn't.
        asm.sta_zp(0x21);
        assert!(asm.is_reflected_in_z(ByteOperand::Zero(0x20)));
        asm.sta_zp(0x20);
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x20)));
        asm.dec_zp(0x22);
        assert!(asm.is_reflected_in_z(ByteOperand::Zero(0x22)));
        asm.lda_zp(0x23);
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x22)));
    }

    #[test]
    fn drops_unread_store_when_dead_or_overwritten() {
        // The byte is marked dead after its value was used from `A`.
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.clc();
        asm.adc_zp(0x31);
        asm.mark_dead(0x20);
        asm.sta_zp(0x32);
        asm.ldx_zp(0x32);
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0x18, 0x65, 0x31, 0x85, 0x32, 0xA6, 0x32]
        );

        // The byte is written again before anything reads it.
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.lda_zp(0x31);
        asm.sta_zp(0x20);
        asm.ldx_zp(0x20);
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0xA5, 0x31, 0x85, 0x20, 0xA6, 0x20]
        );
    }

    #[test]
    fn skips_store_of_unchanged_byte() {
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x20);
        // `A` was loaded from this byte.
        asm.sta_zp(0x20);
        asm.sta_zp(0x21);
        // `A` was already stored here.
        asm.sta_zp(0x21);
        asm.inc_zp(0x21);
        // `inc` changed the byte, so it no longer equals `A`.
        asm.sta_zp(0x21);
        asm.ldx_zp(0x21);
        assert_eq!(
            asm.finish(),
            [0xA5, 0x20, 0x85, 0x21, 0xE6, 0x21, 0x85, 0x21, 0xA6, 0x21]
        );
    }

    #[test]
    fn loads_y_with_a_number_only_where_it_holds_another() {
        let mut asm = Assembler::new(0x200);
        asm.ldy_imm(0);
        asm.lda_ind_y(0x20);
        // `Y` is still zero, so nothing is written.
        asm.ldy_imm(0);
        asm.sta_ind_y(0x22);
        asm.iny();
        // `iny` made it one, so the first line writes nothing. The second
        // writes `dey`.
        asm.ldy_imm(1);
        asm.ldy_imm(0);
        asm.ldy_zp(0x24);
        // `Y` was loaded from memory, so its number isn't known.
        asm.ldy_imm(0);
        assert_eq!(
            asm.finish(),
            [
                0xA0, 0x00, 0xB1, 0x20, 0x91, 0x22, 0xC8, 0x88, 0xA4, 0x24, 0xA0, 0x00
            ]
        );
    }

    #[test]
    fn tracks_y_across_iny_and_dey() {
        let mut asm = Assembler::new(0x200);
        asm.ldy_zp(0x20);
        asm.record_y(7, 0);
        asm.iny();
        asm.iny();
        assert_eq!(asm.y_past(7), Some(2));
        asm.dey();
        assert_eq!(asm.y_past(7), Some(1));
        assert_eq!(asm.y_past(8), None);
        asm.ldy_imm(0);
        assert_eq!(asm.y_past(7), None);
        assert_eq!(asm.finish(), [0xA4, 0x20, 0xC8, 0xC8, 0x88, 0xA0, 0x00]);
    }

    #[test]
    fn keeps_store_that_may_be_read() {
        // One byte is read directly, and both are read as a pointer.
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.sta_zp(0x21);
        asm.ldx_zp(0x20);
        asm.sta_ind_y(0x20);
        asm.mark_dead(0x20);
        asm.mark_dead(0x21);
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0x85, 0x20, 0x85, 0x21, 0xA6, 0x20, 0x91, 0x20]
        );

        // The byte is read at the branch's target.
        let mut asm = Assembler::new(0x200);
        let elsewhere = asm.label();
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.branch(Cc::Equal, elsewhere);
        asm.mark_dead(0x20);
        asm.rts();
        asm.bind(elsewhere);
        asm.ldx_zp(0x20);
        asm.rts();
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0x85, 0x20, 0xF0, 0x01, 0x60, 0xA6, 0x20, 0x60]
        );
    }

    /// Assembles a program at `origin` that calls two functions. The first has
    /// a loop five bytes after its start, and the second is two bytes long.
    fn calls_a_loop(origin: u16) -> Vec<u8> {
        let mut asm = Assembler::new(origin);
        let (looping, short, head) = (asm.label(), asm.label(), asm.label());
        asm.jsr(looping);
        asm.jsr(short);
        asm.jmp_abs(0xFFF9);
        asm.bind_reentered(looping);
        asm.movable(looping);
        for _ in 0..5 {
            asm.iny();
        }
        asm.bind_reentered(head);
        asm.dex();
        asm.branch(Cc::NotEqual, head);
        asm.rts();
        asm.bind_reentered(short);
        asm.movable(short);
        asm.iny();
        asm.rts();
        asm.finish()
    }

    #[test]
    fn moves_code_so_a_loop_crosses_no_page() {
        // In the order written, the loop starts at 0x2FE and its branch ends at
        // 0x301. Placing the short function first moves the loop to 0x300.
        let iny = [0xC8; 5];
        let looping = [&iny[..], &[0xCA, 0xD0, 0xFD, 0x60]].concat();
        let expected = [
            &[
                0x20, 0xFB, 0x02, 0x20, 0xF9, 0x02, 0x4C, 0xF9, 0xFF, 0xC8, 0x60,
            ][..],
            &looping,
        ]
        .concat();
        assert_eq!(calls_a_loop(0x2F0), expected);
    }

    #[test]
    fn keeps_the_written_order_when_no_loop_crosses() {
        let iny = [0xC8; 5];
        let expected = [
            &[0x20, 0x09, 0x02, 0x20, 0x12, 0x02, 0x4C, 0xF9, 0xFF][..],
            &iny,
            &[0xCA, 0xD0, 0xFD, 0x60, 0xC8, 0x60],
        ]
        .concat();
        assert_eq!(calls_a_loop(0x200), expected);
    }

    #[test]
    fn drops_store_nothing_reads_before_the_end() {
        // The byte is read at the branch's target, but not on the path to the
        // end.
        let mut asm = Assembler::new(0x200);
        let elsewhere = asm.label();
        asm.lda_zp(0x30);
        asm.branch(Cc::Equal, elsewhere);
        asm.sta_zp(0x20);
        asm.jmp_end(0xFFF9);
        asm.bind(elsewhere);
        asm.ldx_zp(0x20);
        asm.rts();
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0xF0, 0x03, 0x4C, 0xF9, 0xFF, 0xA6, 0x20, 0x60]
        );
    }

    #[test]
    fn keeps_store_read_or_branched_past_before_the_end() {
        // The byte is read on the path to the end.
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.ldx_zp(0x20);
        asm.jmp_end(0xFFF9);
        assert_eq!(
            asm.finish(),
            [0xA5, 0x30, 0x85, 0x20, 0xA6, 0x20, 0x4C, 0xF9, 0xFF]
        );

        // The byte is read at the target of a branch after the store.
        let mut asm = Assembler::new(0x200);
        let elsewhere = asm.label();
        asm.lda_zp(0x30);
        asm.sta_zp(0x20);
        asm.branch(Cc::Equal, elsewhere);
        asm.jmp_end(0xFFF9);
        asm.bind(elsewhere);
        asm.ldx_zp(0x20);
        asm.rts();
        assert_eq!(
            asm.finish(),
            [
                0xA5, 0x30, 0x85, 0x20, 0xF0, 0x03, 0x4C, 0xF9, 0xFF, 0xA6, 0x20, 0x60
            ]
        );
    }

    #[test]
    fn zero_flag_tracks_last_written_register() {
        let mut asm = Assembler::new(0x200);
        asm.lda_zp(0x20);
        asm.clc();
        asm.adc_imm(1);
        asm.sta_zp(0x21);
        assert!(asm.is_reflected_in_z(ByteOperand::Zero(0x21)));
        asm.ldx_zp(0x22);
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x21)));
        assert!(asm.is_reflected_in_z(ByteOperand::Zero(0x22)));
        asm.cmp_imm(3);
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x21)));
        assert!(!asm.is_reflected_in_z(ByteOperand::Zero(0x22)));
    }

    #[test]
    fn threads_jump_to_jump() {
        let mut asm = Assembler::new(0x200);
        let over = asm.label();
        let tail = asm.label();
        asm.jmp(tail);
        asm.bind(over);
        asm.lda_imm(0);
        asm.bind(tail);
        asm.jmp_abs(0xFFF9);
        // This takes the address of the skipped code, so that code is kept.
        asm.address_word(over);

        assert_eq!(
            asm.finish(),
            [0x4C, 0xF9, 0xFF, 0xA9, 0x00, 0x4C, 0xF9, 0xFF, 0x03, 0x02]
        );
    }

    #[test]
    fn omits_unreachable_code() {
        // The code between the second jump and the label can't run.
        let mut asm = Assembler::new(0x200);
        let landing = asm.label();
        asm.lda_zp(0x20);
        asm.branch(Cc::Equal, landing);
        asm.jmp_abs(0xFFF9);
        asm.lda_imm(7);
        asm.sta_zp(0x21);
        asm.jmp_abs(0xFFF9);
        asm.bind(landing);
        asm.rts();
        assert_eq!(
            asm.finish(),
            [0xA5, 0x20, 0xF0, 0x03, 0x4C, 0xF9, 0xFF, 0x60]
        );
    }

    #[test]
    fn adjacent_equal_jumps_share_one_tail() {
        let mut asm = Assembler::new(0x200);
        let common = asm.label();
        asm.branch(Cc::Equal, common);
        asm.lda_imm(0);
        asm.jmp_abs(0xFFF9);
        asm.bind(common);
        asm.jmp_abs(0xFFF9);

        assert_eq!(asm.finish(), [0xF0, 0x02, 0xA9, 0x00, 0x4C, 0xF9, 0xFF]);
    }

    #[test]
    fn branch_refines_edges_and_labels_join_states() {
        let mut asm = Assembler::new(0x200);
        let target = asm.label();
        asm.branch(Cc::NoCarry, target);
        assert_eq!(asm.state.flags.carry, Some(true));
        let joined = asm.label();
        asm.branch(Cc::Carry, joined);
        // Only the first branch reaches `target`, and it is taken when the
        // carry is clear.
        asm.bind(target);
        assert_eq!(asm.state.flags.carry, Some(false));
        // `joined` is reached by falling into it with the carry clear, and by a
        // branch with the carry set.
        asm.bind(joined);
        assert_eq!(asm.state.flags.carry, None);
        assert_eq!(asm.finish(), [0x90, 0x02, 0xB0, 0x00]);
    }

    #[test]
    fn folds_branch_decided_by_known_flags() {
        let mut asm = Assembler::new(0x200);
        let target = asm.label();
        asm.sec();
        asm.branch(Cc::NoCarry, target);
        asm.branch(Cc::Carry, target);
        // The second branch is always taken, so the code after it can't run.
        assert!(asm.unreached);
        asm.bind(target);
        assert_eq!(asm.state.flags.carry, Some(true));
        assert_eq!(asm.finish(), [0x38, 0xB0, 0x00]);
    }

    #[test]
    fn steps_x_to_adjacent_value() {
        let mut asm = Assembler::new(0x200);
        asm.ldx_imm(0xFF);
        asm.ldx_imm(0xFE);
        asm.ldx_imm(0xFF);
        asm.ldx_imm(0x10);
        assert_eq!(asm.state.x.number, Some(0x10));
        assert!(asm.is_reflected_in_z(ByteOperand::Imm(0x10)));
        assert_eq!(asm.finish(), [0xA2, 0xFF, 0xCA, 0xE8, 0xA2, 0x10]);
    }

    #[test]
    fn jump_carries_state_to_target() {
        let mut asm = Assembler::new(0x200);
        let end = asm.label();
        let unreached = asm.label();
        asm.lda_imm(7);
        asm.sta_zp(0x20);
        asm.jmp(end);
        asm.lda_imm(9);
        // Only the jump reaches this label.
        asm.bind(end);
        assert!(!asm.needs_load(ByteOperand::Zero(0x20)));
        asm.rts();
        // Nothing reaches this label, so nothing is known here.
        asm.bind(unreached);
        assert!(asm.needs_load(ByteOperand::Zero(0x20)));
    }

    #[test]
    #[should_panic(expected = "the byte X holds is read or written in its place")]
    fn panics_on_reading_the_place_of_the_byte_x_holds() {
        let mut asm = Assembler::new(0x200);
        asm.own_x(0x20);
        asm.lda_zp(0x20);
    }

    #[test]
    #[should_panic(expected = "X is written while it holds a byte")]
    fn panics_on_loading_x_while_it_holds_a_byte() {
        let mut asm = Assembler::new(0x200);
        asm.own_x_from(0x20, ByteOperand::Imm(6));
        asm.ldx_imm(1);
    }

    #[test]
    fn a_byte_x_holds_is_known_after_a_store_through_a_pointer() {
        let mut asm = Assembler::new(0x200);
        asm.own_x(0x20);
        let head = asm.label();
        asm.bind_reentered(head);
        asm.step_x(true);
        asm.sta_ind_y(0x30);
        assert!(asm.is_in_x(ByteOperand::Zero(0x20)));
        asm.drop_x();
        asm.sta_ind_y(0x30);
        assert!(!asm.is_in_x(ByteOperand::Zero(0x20)));
    }

    #[test]
    fn a_byte_x_holds_is_known_at_a_label_nothing_reaches() {
        let mut asm = Assembler::new(0x200);
        let after = asm.label();
        asm.own_x(0x20);
        asm.rts();
        asm.bind(after);
        assert!(asm.is_in_x(ByteOperand::Zero(0x20)));
        asm.give_back_x();
        assert!(asm.is_in_x(ByteOperand::Zero(0x20)));
        asm.retake_x(0x20);
        asm.drop_x();
        assert!(!asm.is_in_x(ByteOperand::Zero(0x20)));
    }

    #[test]
    #[should_panic(expected = "the byte Y holds is read or written in its place")]
    fn panics_on_reading_the_place_of_the_byte_y_holds() {
        let mut asm = Assembler::new(0x200);
        asm.own_y(0x20, 8, None);
        asm.lda_zp(0x20);
    }

    #[test]
    #[should_panic(expected = "Y is written while it holds a byte")]
    fn panics_on_loading_y_while_it_holds_a_byte() {
        let mut asm = Assembler::new(0x200);
        asm.own_y(0x20, 8, Some(ByteOperand::Imm(1)));
        asm.ldy_imm(1);
    }

    #[test]
    #[should_panic(expected = "a routine is called while Y holds a byte")]
    fn panics_on_calling_while_y_holds_a_byte() {
        let mut asm = Assembler::new(0x200);
        let routine = asm.label();
        asm.own_y(0x20, 8, Some(ByteOperand::Zero(0x21)));
        asm.jsr(routine);
    }

    #[test]
    fn a_byte_y_holds_is_known_at_a_label_nothing_reaches() {
        let mut asm = Assembler::new(0x200);
        let after = asm.label();
        asm.own_y(0x20, 8, None);
        asm.step_y();
        assert_eq!(asm.y_past(8), Some(0), "Y holds the byte after a step");
        asm.rts();
        asm.bind(after);
        assert_eq!(asm.y_past(8), Some(0));
        asm.give_back_y();
        asm.lda_zp(0x20);
        asm.retake_y(0x20, 8);
        asm.drop_y();
        asm.ldy_imm(0);
        // ldy zp; iny; rts; sty zp; lda zp; ldy #
        assert_eq!(
            asm.finish(),
            [0xA4, 0x20, 0xC8, 0x60, 0x84, 0x20, 0xA5, 0x20, 0xA0, 0x00]
        );
    }

    #[test]
    #[should_panic(expected = "contradicts what it assumed")]
    fn panics_on_back_edge_contradicting_label() {
        let mut asm = Assembler::new(0x200);
        let head = asm.label();
        asm.lda_imm(7);
        asm.bind(head);
        asm.lda_imm(8);
        asm.jmp(head);
    }

    #[test]
    fn a_reentered_label_assumes_nothing() {
        let mut asm = Assembler::new(0x200);
        let head = asm.label();
        asm.lda_imm(7);
        asm.bind_reentered(head);
        assert!(asm.needs_load(ByteOperand::Imm(7)));
        asm.lda_imm(8);
        asm.jmp(head);
    }
}
