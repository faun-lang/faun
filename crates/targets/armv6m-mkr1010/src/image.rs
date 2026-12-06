//! The image an Arduino MKR `WiFi` 1010 runs: an ATSAMD21G18 with 256 KiB of
//! flash and 32 KiB of memory.
//!
//! The board's loader has the first 8 KiB of flash. It starts the program
//! through the vectors at the image's start, always just after a reset, so
//! every clock and register is as the chip's datasheet says.
//!
//! The stack grows down to the start of memory, with the globals above it.
//! A program that runs out of stack therefore faults rather than writing
//! over its globals.

use faun_core::ir::Program;
use faun_core::targets::bytes::Bytes;
use faun_core::targets::code::Label;
use faun_thumb::{
    Access, Alu, Assembler, Cond, Generated, Inst, Laid, Literal, Reg, Section, Size, StackUse,
    Sum, THUMB, generate,
};

const FLASH_END: u32 = 0x0004_0000;
const ORIGIN: u32 = 0x0000_2000;
const MEMORY: u32 = 0x2000_0000;

/// The processor's sixteen vectors, then the chip's 28 interrupts.
const VECTORS: u32 = 16 + 28;
const CODE: u32 = ORIGIN + 4 * VECTORS;

/// The loader keeps running after a reset that finds [`STAY_IN_LOADER`]
/// here, the last word of memory. Pressing the reset button twice leaves it
/// the same way.
const LOADER_REQUEST: u32 = 0x2000_7FFC;
const STAY_IN_LOADER: u32 = 0x0773_8135;

/// The program's status, which survives the reset into the loader, and
/// [`STOPPED`] after it.
const STATUS: u32 = 0x2000_4000;
const STOPPED: u32 = 0x4E55_4146;

/// `SCB_AIRCR`, where writing [`RESET`] resets the chip.
const RESET_CONTROL: u32 = 0xE000_ED0C;
const RESET: u32 = 0x05FA_0004;

/// `SYSCTRL_OSC8M`. The processor starts on this oscillator divided by
/// eight, and clearing [`DIVIDED_BY_EIGHT`] gives it all 8 MHz.
const OSCILLATOR: u32 = 0x4000_0820;
const DIVIDED_BY_EIGHT: u32 = 0x0300;

/// Running out of stack is the only fault a program can cause, so this is
/// the status the other targets give that.
const FAULT_STATUS: u8 = 3;

const R0: Reg = Reg::low(0);
const R1: Reg = Reg::low(1);
const R2: Reg = Reg::low(2);
const R3: Reg = Reg::low(3);

struct Handlers {
    start: Label,
    fault: Label,
}

/// # Errors
/// Reports a program too large for the board.
pub(crate) fn image(program: &Program) -> Result<Vec<u8>, String> {
    let globals = u32::try_from(program.globals().len().next_multiple_of(8))
        .map_err(|_| "the program's globals do not fit the board's memory")?;
    let stack_top = stack_top(globals)?;
    let mut generated = generate(program)?;
    if let StackUse::AtMost(bytes) = generated.stack
        && bytes > stack_top - MEMORY
    {
        return Err(format!(
            "the program's calls need {bytes} bytes of stack, and the board has {}",
            stack_top - MEMORY
        ));
    }
    let handlers = handlers(&mut generated, globals);
    let laid = generated.asm.lay_out(&[handlers.start, handlers.fault]);
    write(program, &laid, &handlers, stack_top)
}

fn stack_top(globals: u32) -> Result<u32, String> {
    let room = (LOADER_REQUEST - MEMORY) / 8 * 8;
    room.checked_sub(globals)
        .filter(|&stack| stack > 0)
        .map(|stack| MEMORY + stack)
        .ok_or_else(|| {
            format!("the program's globals take {globals} bytes, and the board has {room}")
        })
}

fn write(
    program: &Program,
    laid: &Laid,
    handlers: &Handlers,
    stack_top: u32,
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
        Literal::Address { section, offset } => {
            offset
                + match section {
                    Section::Data => data,
                    Section::Globals => stack_top,
                    Section::GlobalsImage => globals_image,
                }
        }
    };
    let handler =
        |label| CODE + u32::try_from(laid.offset(label)).expect("code within flash") + THUMB;
    let mut out = Bytes::default();
    out.le32(stack_top);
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
    raise_clock(asm);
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

fn raise_clock(asm: &mut Assembler) {
    asm.literal(R0, Literal::Number(OSCILLATOR));
    asm.push(word(Access::Load, R1, R0, 0));
    asm.number(R2, DIVIDED_BY_EIGHT);
    asm.alu(Alu::ClearBits, R1, R2);
    asm.push(word(Access::Store, R1, R0, 0));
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
