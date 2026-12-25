//! Builds the image for an Arduino MKR `WiFi` 1010. The board's chip is an
//! ATSAMD21G18 with 256 KiB of flash and 32 KiB of memory.
//!
//! The first 8 KiB of flash hold the board's loader. The loader starts the
//! program through the vectors at the start of the image. It has changed the
//! clock from its setting after a reset, so the program sets the clock again as
//! it starts.
//!
//! The stack is at the start of memory and grows down. The globals are above
//! it, and the heap is above them. A program that runs out of stack therefore
//! faults before it can overwrite the globals or the heap.

use crate::assembler::{
    Access, Alu, Assembler, Cond, Inst, Laid, Literal, Reg, Section, Size, Sum, THUMB,
};
use crate::lower::StackUse;
use crate::{Generated, generate};
use faun_machine::ir::Program;
use faun_machine::targets::bytes::Bytes;
use faun_machine::targets::code::Label;

const FLASH_END: u32 = 0x0004_0000;
const ORIGIN: u32 = 0x0000_2000;
const MEMORY: u32 = 0x2000_0000;

/// The processor's 16 vectors, followed by 28 for the chip's interrupts.
const VECTORS: u32 = 16 + 28;
const CODE: u32 = ORIGIN + 4 * VECTORS;

/// The last word of memory. If it holds [`STAY_IN_LOADER`] after a reset, the
/// loader keeps running and doesn't start the program. Pressing the reset
/// button twice has the same effect.
const LOADER_REQUEST: u32 = 0x2000_7FFC;
const STAY_IN_LOADER: u32 = 0x0773_8135;

/// A program that stops writes its status here and [`STOPPED`] in the next
/// word, then resets into the loader. Both words survive the reset.
const STATUS: u32 = 0x2000_4000;
const STOPPED: u32 = 0x4E55_4146;

/// `SCB_AIRCR`, where writing [`RESET`] resets the chip.
const RESET_CONTROL: u32 = 0xE000_ED0C;
const RESET: u32 = 0x05FA_0004;

/// `SYSCTRL_OSC8M`, the register of an 8 MHz oscillator. Its output is divided
/// by eight unless [`DIVIDED_BY_EIGHT`] is cleared.
const OSCILLATOR: u32 = 0x4000_0820;
const DIVIDED_BY_EIGHT: u32 = 0x0300;

/// `GCLK_CTRL`, the first register of the clock generators. The processor's
/// clock comes from generator 0, which the loader leaves on a 48 MHz
/// oscillator.
const GENERATORS: u32 = 0x4000_0C00;
/// The offsets of `GCLK_GENDIV` and `GCLK_GENCTRL`.
const GENERATOR_DIVISOR: u32 = 8;
const GENERATOR_CONTROL: u32 = 4;
/// Enables generator 0 with the 8 MHz oscillator as its source.
const FROM_OSCILLATOR: u32 = 0x0001_0600;
/// `GCLK_STATUS`, whose top bit is set while a generator changes.
const GENERATOR_STATUS: u32 = 1;
const GENERATOR_BUSY: u32 = 0x80;

/// Running out of stack is the only fault that a program can cause. The other
/// targets also exit with this status when that happens.
const FAULT_STATUS: u8 = 3;

const R0: Reg = Reg::low(0);
const R1: Reg = Reg::low(1);
const R2: Reg = Reg::low(2);
const R3: Reg = Reg::low(3);

struct Handlers {
    start: Label,
    fault: Label,
}

/// The layout of the memory that a program writes. The stack is lowest,
/// followed by the globals and then the heap.
#[derive(Clone, Copy)]
struct Memory {
    stack_top: u32,
    heap_start: u32,
    heap_bytes: u32,
}

impl Memory {
    /// Without a heap, the stack gets all the memory that the globals leave.
    /// With one, it gets the space that the deepest calls need, or a quarter of
    /// that memory if the program is recursive.
    ///
    /// A program has a heap if its code loads the heap's start or size.
    fn new(program: &Program, generated: &Generated) -> Result<Self, String> {
        let stack = generated.stack;
        let has_heap = [Literal::HeapStart, Literal::HeapBytes]
            .into_iter()
            .any(|literal| generated.asm.loads(literal));
        let room = (LOADER_REQUEST - MEMORY) / 8 * 8;
        let globals = globals_bytes(program)?;
        let left = room.checked_sub(globals).ok_or_else(|| {
            format!("the program's globals take {globals} bytes, and the board has {room}")
        })?;
        let kept = match stack {
            _ if !has_heap => left,
            StackUse::AtMost(bytes) => bytes.next_multiple_of(8),
            StackUse::Unbounded => left / 4 / 8 * 8,
        };
        let needed = match stack {
            StackUse::AtMost(bytes) => bytes,
            StackUse::Unbounded => 0,
        };
        if needed > left {
            return Err(format!(
                "the program's calls need {needed} bytes of stack, and the board has {left}"
            ));
        }
        let kept = kept.min(left);
        let heap_start = MEMORY + kept + globals;
        Ok(Self {
            stack_top: MEMORY + kept,
            heap_start,
            heap_bytes: MEMORY + room - heap_start,
        })
    }
}

fn globals_bytes(program: &Program) -> Result<u32, String> {
    u32::try_from(program.globals().len().next_multiple_of(8))
        .map_err(|_| "the program's globals do not fit the board's memory".to_owned())
}

/// Builds the image of `program`.
///
/// # Errors
/// Returns an error if the program doesn't fit on the board.
pub(crate) fn image(program: &Program) -> Result<Vec<u8>, String> {
    let mut generated = generate(program)?;
    let memory = Memory::new(program, &generated)?;
    let handlers = handlers(&mut generated, globals_bytes(program)?);
    let laid = generated.asm.lay_out(&[handlers.start, handlers.fault]);
    write(program, &laid, &handlers, memory)
}

fn write(
    program: &Program,
    laid: &Laid,
    handlers: &Handlers,
    memory: Memory,
) -> Result<Vec<u8>, String> {
    let too_large = || "the program does not fit the board's 248 KiB of flash".to_owned();
    let size = |len: usize| u32::try_from(len.next_multiple_of(8)).map_err(|_| too_large());
    let data = CODE + size(laid.size())?;
    let globals_image = data + size(program.data().len())?;
    let end = globals_image + size(program.globals().len())?;
    if end > FLASH_END {
        return Err(too_large());
    }
    let address = |literal| match literal {
        Literal::Number(number) => number,
        Literal::HeapStart => memory.heap_start,
        Literal::HeapBytes => memory.heap_bytes,
        Literal::Address { section, offset } => {
            offset
                + match section {
                    Section::Data => data,
                    Section::Globals => memory.stack_top,
                    Section::GlobalsImage => globals_image,
                }
        }
    };
    let handler =
        |label| CODE + u32::try_from(laid.offset(label)).expect("code within flash") + THUMB;
    let mut out = Bytes::default();
    out.le32(memory.stack_top);
    out.le32(handler(handlers.start));
    for _ in 2..VECTORS {
        out.le32(handler(handlers.fault));
    }
    out.bytes(&laid.encode(CODE, address));
    pad(&mut out, data);
    out.bytes(program.data());
    pad(&mut out, globals_image);
    out.bytes(program.globals());
    pad(&mut out, end);
    Ok(out.finish())
}

fn pad(out: &mut Bytes, address: u32) {
    while out.len() < usize::try_from(address - ORIGIN).expect("an offset in flash") {
        out.byte(0);
    }
}

fn handlers(generated: &mut Generated, globals: u32) -> Handlers {
    let asm = &mut generated.asm;
    let handlers = Handlers {
        start: asm.label(),
        fault: asm.label(),
    };
    asm.bind(handlers.start);
    asm.push(Inst::MaskInterrupts);
    set_clock(asm);
    if globals > 0 {
        copy_globals(asm, globals);
    }
    asm.push(Inst::Jump {
        target: generated.entry,
    });
    asm.bind(handlers.fault);
    asm.number(R0, u32::from(FAULT_STATUS));
    asm.bind(generated.stop);
    stop(asm);
    handlers
}

fn set_clock(asm: &mut Assembler) {
    asm.literal(R0, Literal::Number(OSCILLATOR));
    asm.push(word(Access::Load, R1, R0, 0));
    asm.number(R2, DIVIDED_BY_EIGHT);
    asm.alu(Alu::ClearBits, R1, R2);
    asm.push(word(Access::Store, R1, R0, 0));
    asm.literal(R0, Literal::Number(GENERATORS));
    asm.number(R1, 0);
    asm.push(word(Access::Store, R1, R0, GENERATOR_DIVISOR));
    asm.literal(R1, Literal::Number(FROM_OSCILLATOR));
    asm.push(word(Access::Store, R1, R0, GENERATOR_CONTROL));
    let wait = asm.label();
    asm.number(R2, GENERATOR_BUSY);
    asm.bind(wait);
    asm.push(Inst::Memory {
        access: Access::Load,
        size: Size::Byte,
        reg: R1,
        base: R0,
        offset: GENERATOR_STATUS,
    });
    asm.alu(Alu::And, R1, R2);
    asm.push(Inst::JumpIf {
        cond: Cond::NotEqual,
        target: wait,
    });
}

fn copy_globals(asm: &mut Assembler, globals: u32) {
    let at = |section, offset| Literal::Address { section, offset };
    asm.literal(R0, at(Section::GlobalsImage, 0));
    asm.literal(R1, at(Section::Globals, 0));
    asm.literal(R2, at(Section::Globals, globals));
    let again = asm.label();
    asm.bind(again);
    asm.push(word(Access::Load, R3, R0, 0));
    asm.push(word(Access::Store, R3, R1, 0));
    for reg in [R0, R1] {
        asm.push(sum_number(Sum::Add, reg, 4));
    }
    asm.alu(Alu::Compare, R1, R2);
    asm.push(Inst::JumpIf {
        cond: Cond::NotEqual,
        target: again,
    });
}

fn stop(asm: &mut Assembler) {
    for (address, number) in [(LOADER_REQUEST, STAY_IN_LOADER), (STATUS + 4, STOPPED)] {
        asm.literal(R1, Literal::Number(address));
        asm.literal(R2, Literal::Number(number));
        asm.push(word(Access::Store, R2, R1, 0));
    }
    asm.literal(R1, Literal::Number(STATUS));
    asm.push(word(Access::Store, R0, R1, 0));
    asm.literal(R1, Literal::Number(RESET_CONTROL));
    asm.literal(R2, Literal::Number(RESET));
    asm.push(Inst::SyncBarrier);
    asm.push(word(Access::Store, R2, R1, 0));
    let wait = asm.label();
    asm.bind(wait);
    asm.push(Inst::Jump { target: wait });
}

const fn word(access: Access, reg: Reg, base: Reg, offset: u32) -> Inst {
    Inst::Memory {
        access,
        size: Size::Word,
        reg,
        base,
        offset,
    }
}

const fn sum_number(op: Sum, reg: Reg, number: u8) -> Inst {
    Inst::SumNumber { op, reg, number }
}
