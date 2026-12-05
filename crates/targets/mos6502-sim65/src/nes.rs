//! The Nintendo Entertainment System, as a cartridge without a mapper.
//!
//! The cartridge is 32 KiB the console only reads, at `$8000`, and its
//! pictures are kept in memory the program fills, so a game is one file
//! built from one program. It opens with the routines the console has no
//! simulator to answer: what starts the machine, what answers the picture
//! being drawn, and the two a program reaches by a `jsr`. The program's
//! data follows, then what its globals start as, then its code, and the
//! last six bytes say where the machine starts and where an interrupt goes.
//!
//! The console has two kilobytes to write in. The first page is the code
//! generator's, the second the hardware stack's, and the third the sprites
//! as the program has last set them. The few bytes after are the
//! cartridge's own, which the host module reads and writes by address, so
//! the two say the same numbers: `READY` on are what `hosts/mos6502-nes.fn`
//! names. The globals, the heap and the frames have the rest.
//!
//! The picture may only be changed while it is not being drawn, a little
//! over two thousand cycles sixty times a second, and a program cannot
//! count cycles. So it never writes the picture: it writes memory, and
//! says when a frame is ready by waiting for the next. The routine
//! answering the picture's end then copies the sprites and the palette,
//! and reads the controllers, in a time that is always the same. A program
//! that takes longer than a frame shows the last one it finished.

use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};

use faun_core::ir::{Budget, Class, Program};
use faun_core::platform::{Returns, Routine, Routines, Takes};
use faun_core::targets::{Target, write_image};

use super::machine::Machine;
use super::{Code, T0, T1, WORD_BITS, budget, check_limits, lower};

/// Where the cartridge sits, and how much of it there is.
const PRG: u16 = 0x8000;
const PRG_SIZE: usize = 0x8000;

/// The routines a program reaches by a `jsr` or a `jmp`: a jump to each
/// stands at the cartridge's start, so that where they are does not move
/// with what is written after them.
pub(crate) const SHOW_FRAME: u16 = PRG;
pub(crate) const HALT: u16 = PRG + 3;

/// What the cartridge's own routines take, and so where a program's data
/// begins: on an even address, where every object's is.
const RUNTIME: u16 = 298;
pub(crate) const DATA: u16 = PRG + RUNTIME;

/// Where the machine reads the three addresses it starts and interrupts
/// at, which is where the code must have ended.
pub(crate) const VECTORS: usize = 0xFFFA;

/// The sprites as the program has last set them, a page copied whole to
/// the picture.
const SPRITES: u16 = 0x0200;

/// Nonzero while the program waits for a frame to be shown.
const READY: u16 = 0x0300;
/// Counts every frame the console draws, whether or not one was ready.
const FRAMES: u16 = 0x0301;
/// The controllers as last read: A, B, Select, Start, Up, Down, Left and
/// Right, from the top bit down.
const PAD_ONE: u16 = 0x0302;
const PAD_TWO: u16 = 0x0303;
/// What the picture shows, as the console's mask register reads it.
const MASK: u16 = 0x0304;
/// Nonzero once the program has ended, and the status it ended with.
const HALTED: u16 = 0x0305;
const STATUS: u16 = 0x0306;
/// Nonzero where the palette has changed since it was last copied.
const PALETTE_CHANGED: u16 = 0x0307;
/// How the picture is drawn, as the console's control register reads it.
const CONTROL: u16 = 0x0308;
/// The palette's 32 colours as the program has last set them.
const PALETTE: u16 = 0x0320;

/// Where the globals lie, past the cartridge's own memory, and where the
/// console's memory ends, which the frames grow down from.
pub(crate) const GLOBALS: u16 = 0x0340;
pub(crate) const RAM_END: u16 = 0x0800;

/// The bytes of hardware stack kept from a program: an interrupt pushes
/// where it was and three registers, on top of a call to a routine here.
pub(crate) const INTERRUPT_PUSHES: u32 = 8;

/// The console's registers the routines here write.
const PPU_CONTROL: u16 = 0x2000;
const PPU_MASK: u16 = 0x2001;
const PPU_STATUS: u16 = 0x2002;
const SPRITE_ADDRESS: u16 = 0x2003;
const PPU_SCROLL: u16 = 0x2005;
const PPU_ADDRESS: u16 = 0x2006;
const PPU_DATA: u16 = 0x2007;
const SAMPLE_CONTROL: u16 = 0x4010;
const SPRITE_COPY: u16 = 0x4014;
const SOUND: u16 = 0x4015;
const PAD_PORT_ONE: u16 = 0x4016;
const PAD_PORT_TWO: u16 = 0x4017;

/// Interrupt at each picture's end, and draw sprites from the second
/// table of pictures, leaving the first to the background.
const CONTROL_AT_START: u8 = 0x88;

/// This target, for whoever is choosing between them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mos6502Nes;

impl Target for Mos6502Nes {
    fn name(&self) -> &'static str {
        Machine::Nes.name()
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// Ending, which here is stopping where a debugger can read why, the
    /// heap, and the console's memory with the wait for a frame.
    fn provides(&self) -> &'static [&'static str] {
        &["exit!", "grow", "poke!", "peek!", "frame_shown!"]
    }

    fn routines(&self) -> Routines {
        let word = Takes::Scalar(Class::Word);
        // Each is asked with the authority the host module's own token
        // carries, which no program can make.
        let host_routine = |name: &str, takes: &[Takes], returns| Routine {
            name: name.to_owned(),
            offered: true,
            authority: true,
            takes: takes.to_vec(),
            returns,
            built: None,
            consumes: false,
        };
        let mut routines = Routines::builtin()
            .only(self.provides())
            .with_word(self.word())
            .with_address(self.address());
        // A byte written where an address names, and the byte read there.
        routines.push(host_routine("poke!", &[word, word], Returns::Unit));
        routines.push(host_routine(
            "peek!",
            &[word],
            Returns::Value(Class::fixed(8)),
        ));
        // Say the frame is ready, and come back once it has been shown.
        routines.push(host_routine("frame_shown!", &[], Returns::Unit));
        routines
    }

    fn budget(&self) -> Budget {
        budget()
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        // A console starts a program with nothing: no arguments to count.
        if let Some(name) = program.parameter_names(program.entry()).next() {
            return Err(format!(
                "{} cannot supply entry parameter 0 `{name}`",
                self.name()
            ));
        }
        check_limits(program, Machine::Nes)
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        let code =
            lower::lower(program, Machine::Nes).expect("an accepted program fits the machine");
        image(&code, program)
    }

    /// A cartridge named `output.nes`, for an emulator to run.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".nes", image, false)
    }
}

/// The cartridge as a file: a sixteen-byte header saying what it holds,
/// then the 32 KiB the console reads.
fn image(code: &Code, program: &Program) -> Vec<u8> {
    let data = usize::from(DATA - PRG);
    let globals = data + program.data().len();
    let begins = usize::from(code.reset - PRG);
    let copied = u16::try_from(usize::from(PRG) + globals).expect("before the code");
    let length = u16::try_from(program.globals().len()).expect("fewer than the memory");
    let runtime = runtime(code.reset, copied, length);

    let mut prg = vec![0xFF; PRG_SIZE];
    prg[..runtime.bytes.len()].copy_from_slice(&runtime.bytes);
    prg[data..globals].copy_from_slice(program.data());
    prg[globals..begins].copy_from_slice(program.globals());
    prg[begins..begins + code.bytes.len()].copy_from_slice(&code.bytes);
    let vectors = [runtime.interrupt, runtime.reset, runtime.ignored];
    for (at, address) in vectors.into_iter().enumerate() {
        let to = VECTORS - usize::from(PRG) + 2 * at;
        prg[to..to + 2].copy_from_slice(&address.to_le_bytes());
    }

    let mut out = Vec::with_capacity(16 + PRG_SIZE);
    out.extend_from_slice(b"NES\x1A");
    out.push(2); // two 16 KiB halves of program
    out.push(0); // no pictures of its own: they are memory the program fills
    out.extend_from_slice(&[0; 10]); // no mapper, and nothing else
    out.extend_from_slice(&prg);
    out
}

/// The cartridge's own routines, and where the machine enters them.
struct Runtime {
    bytes: Vec<u8>,
    /// Where the machine starts.
    reset: u16,
    /// Where it goes at each picture's end.
    interrupt: u16,
    /// Where it goes for an interrupt nothing here asks for.
    ignored: u16,
}

/// The routines, for a program whose code starts at `entry` and whose
/// globals start as the `length` bytes at `copied`.
///
/// They are as long whatever they are handed, so the data after them is
/// always in the same place.
#[expect(
    clippy::too_many_lines,
    reason = "one routine after another, an instruction to a line"
)]
fn runtime(entry: u16, copied: u16, length: u16) -> Runtime {
    let [length_low, length_high] = length.to_le_bytes();
    let [copied_low, copied_high] = copied.to_le_bytes();
    let [globals_low, globals_high] = GLOBALS.to_le_bytes();
    let mut asm = RuntimeAssembler::default();

    // The two a program reaches, each at the address it is known by.
    asm.abs_label(JMP, "wait");
    asm.abs_label(JMP, "halt");

    // Say the frame is ready, and come back once it has been shown.
    asm.label("wait");
    asm.imm(LDA_IMM, 1);
    asm.abs(STA, READY);
    asm.label("waiting");
    asm.abs(LDA, READY);
    asm.branch(BNE, "waiting");
    asm.op(RTS);

    // End the program with the status in `A`: keep it where a debugger or
    // a test reads it, and go nowhere. The picture stays as it was.
    asm.label("halt");
    asm.abs(STA, STATUS);
    asm.imm(LDA_IMM, 1);
    asm.abs(STA, HALTED);
    asm.label("halted");
    asm.abs_label(JMP, "halted");

    asm.label("ignored");
    asm.op(RTI);

    // The picture's end. Whatever the program was doing, it goes on with
    // every register as it was; where it was not waiting, the frame is
    // only counted, and nothing of the picture is touched under it.
    asm.label("interrupt");
    asm.op(PHA);
    asm.op(TXA);
    asm.op(PHA);
    asm.op(TYA);
    asm.op(PHA);
    asm.abs(INC, FRAMES);
    asm.abs(LDA, READY);
    asm.branch(BEQ, "shown");
    // The sprites, a page copied by the console itself.
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, SPRITE_ADDRESS);
    asm.imm(LDA_IMM, SPRITES.to_le_bytes()[1]);
    asm.abs(STA, SPRITE_COPY);
    // The palette, where it changed.
    asm.abs(LDA, PALETTE_CHANGED);
    asm.branch(BEQ, "coloured");
    asm.imm(LDA_IMM, 0x3F);
    asm.abs(STA, PPU_ADDRESS);
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, PPU_ADDRESS);
    asm.op(TAX);
    asm.label("colour");
    asm.abs(LDA_X, PALETTE);
    asm.abs(STA, PPU_DATA);
    asm.op(INX);
    asm.imm(CPX, 32);
    asm.branch(BNE, "colour");
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, PALETTE_CHANGED);
    asm.label("coloured");
    // Where the picture is drawn from, which writing the palette moved.
    asm.abs(LDA, CONTROL);
    asm.abs(STA, PPU_CONTROL);
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, PPU_SCROLL);
    asm.abs(STA, PPU_SCROLL);
    asm.abs(LDA, MASK);
    asm.abs(STA, PPU_MASK);
    // The controllers: latch what is held, then read a button at a time.
    asm.imm(LDA_IMM, 1);
    asm.abs(STA, PAD_PORT_ONE);
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, PAD_PORT_ONE);
    for (port, pad, each) in [
        (PAD_PORT_ONE, PAD_ONE, "one"),
        (PAD_PORT_TWO, PAD_TWO, "two"),
    ] {
        asm.imm(LDX, 8);
        asm.label(each);
        asm.abs(LDA, port);
        asm.op(LSR);
        asm.abs(ROL, pad);
        asm.op(DEX);
        asm.branch(BNE, each);
    }
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, READY);
    asm.label("shown");
    asm.op(PLA);
    asm.op(TAY);
    asm.op(PLA);
    asm.op(TAX);
    asm.op(PLA);
    asm.op(RTI);

    // Where the machine starts: nothing interrupting, no picture, no
    // sound, and a stack.
    asm.label("reset");
    asm.op(SEI);
    asm.op(CLD);
    asm.imm(LDX, 0x40);
    asm.abs(STX, PAD_PORT_TWO);
    asm.imm(LDX, 0xFF);
    asm.op(TXS);
    asm.op(INX);
    asm.abs(STX, PPU_CONTROL);
    asm.abs(STX, PPU_MASK);
    asm.abs(STX, SAMPLE_CONTROL);
    asm.abs(STX, SOUND);
    // The picture takes two frames to be ready to be written; memory is
    // cleared while the first goes by, and the sprites put off the screen.
    asm.abs(BIT, PPU_STATUS);
    asm.label("first");
    asm.abs(BIT, PPU_STATUS);
    asm.branch(BPL, "first");
    asm.op(TXA);
    asm.label("clear");
    for page in 0..RAM_END.to_le_bytes()[1] {
        asm.abs(STA_X, u16::from_le_bytes([0, page]));
    }
    asm.op(INX);
    asm.branch(BNE, "clear");
    asm.imm(LDA_IMM, 0xFF);
    asm.label("hide");
    asm.abs(STA_X, SPRITES);
    asm.op(INX);
    asm.branch(BNE, "hide");
    asm.label("second");
    asm.abs(BIT, PPU_STATUS);
    asm.branch(BPL, "second");
    // The pictures and the background are memory too, and start as
    // anything: 48 pages of nought, so nothing shows until it is drawn.
    asm.imm(LDA_IMM, 0);
    asm.abs(STA, PPU_ADDRESS);
    asm.abs(STA, PPU_ADDRESS);
    asm.imm(LDY, 0x30);
    asm.label("blank");
    asm.abs(STA, PPU_DATA);
    asm.op(INX);
    asm.branch(BNE, "blank");
    asm.op(DEY);
    asm.branch(BNE, "blank");
    // What the globals start as, copied out to where they are written:
    // whole pages first, then what is left of one.
    asm.imm(LDA_IMM, copied_low);
    asm.zero(STA_ZERO, T0);
    asm.imm(LDA_IMM, copied_high);
    asm.zero(STA_ZERO, T0 + 1);
    asm.imm(LDA_IMM, globals_low);
    asm.zero(STA_ZERO, T1);
    asm.imm(LDA_IMM, globals_high);
    asm.zero(STA_ZERO, T1 + 1);
    asm.imm(LDY, 0);
    asm.imm(LDX, length_high);
    asm.branch(BEQ, "rest");
    asm.label("page");
    asm.zero(LDA_INDIRECT_Y, T0);
    asm.zero(STA_INDIRECT_Y, T1);
    asm.op(INY);
    asm.branch(BNE, "page");
    asm.zero(INC_ZERO, T0 + 1);
    asm.zero(INC_ZERO, T1 + 1);
    asm.op(DEX);
    asm.branch(BNE, "page");
    asm.label("rest");
    asm.imm(CPY, length_low);
    asm.branch(BEQ, "copied");
    asm.zero(LDA_INDIRECT_Y, T0);
    asm.zero(STA_INDIRECT_Y, T1);
    asm.op(INY);
    asm.branch(BNE, "rest");
    asm.label("copied");
    // Answer each picture's end from here on, and run the program.
    asm.imm(LDA_IMM, CONTROL_AT_START);
    asm.abs(STA, CONTROL);
    asm.abs(STA, PPU_CONTROL);
    asm.abs(JMP, entry);

    let reset = asm.at("reset");
    let interrupt = asm.at("interrupt");
    let ignored = asm.at("ignored");
    let bytes = asm.finish();
    assert_eq!(
        bytes.len(),
        usize::from(RUNTIME),
        "the data begins where the routines end"
    );
    Runtime {
        bytes,
        reset,
        interrupt,
        ignored,
    }
}

// The instructions the routines are written in, by the byte each is.
const BIT: u8 = 0x2C;
const BEQ: u8 = 0xF0;
const BNE: u8 = 0xD0;
const BPL: u8 = 0x10;
const CLD: u8 = 0xD8;
const CPX: u8 = 0xE0;
const CPY: u8 = 0xC0;
const DEX: u8 = 0xCA;
const DEY: u8 = 0x88;
const INC: u8 = 0xEE;
const INC_ZERO: u8 = 0xE6;
const INX: u8 = 0xE8;
const INY: u8 = 0xC8;
const JMP: u8 = 0x4C;
const LDA: u8 = 0xAD;
const LDA_IMM: u8 = 0xA9;
const LDA_INDIRECT_Y: u8 = 0xB1;
const LDA_X: u8 = 0xBD;
const LDX: u8 = 0xA2;
const LDY: u8 = 0xA0;
const LSR: u8 = 0x4A;
const PHA: u8 = 0x48;
const PLA: u8 = 0x68;
const ROL: u8 = 0x2E;
const RTI: u8 = 0x40;
const RTS: u8 = 0x60;
const SEI: u8 = 0x78;
const STA: u8 = 0x8D;
const STA_INDIRECT_Y: u8 = 0x91;
const STA_X: u8 = 0x9D;
const STA_ZERO: u8 = 0x85;
const STX: u8 = 0x8E;
const TAX: u8 = 0xAA;
const TAY: u8 = 0xA8;
const TXA: u8 = 0x8A;
const TXS: u8 = 0x9A;
const TYA: u8 = 0x98;

/// The routines as they are written out, which is all an assembler for
/// them has to be: each instruction is a byte and what it names, and a
/// place in them is named where it stands and found once all are written.
#[derive(Default)]
struct RuntimeAssembler {
    bytes: Vec<u8>,
    places: HashMap<&'static str, u16>,
    /// Where a step to a place is still to be written, and to which.
    steps: Vec<Hole>,
    /// Where an address of a place is still to be written, and of which.
    addresses: Vec<Hole>,
}

/// Where something naming a place is still to be written, and which place.
#[derive(Clone, Copy, Debug)]
struct Hole {
    at: usize,
    name: &'static str,
}

impl RuntimeAssembler {
    /// Where the next byte written will sit.
    fn here(&self) -> u16 {
        PRG + u16::try_from(self.bytes.len()).expect("a few routines")
    }

    fn label(&mut self, name: &'static str) {
        let here = self.here();
        let before = self.places.insert(name, here);
        assert!(before.is_none(), "`{name}` stands in one place");
    }

    fn at(&self, name: &str) -> u16 {
        self.places[name]
    }

    /// An instruction that names nothing.
    fn op(&mut self, instruction: u8) {
        self.bytes.push(instruction);
    }

    /// One naming a number.
    fn imm(&mut self, instruction: u8, value: u8) {
        self.bytes.extend_from_slice(&[instruction, value]);
    }

    /// One naming a byte of the first page.
    fn zero(&mut self, instruction: u8, at: u8) {
        self.bytes.extend_from_slice(&[instruction, at]);
    }

    /// One naming an address.
    fn abs(&mut self, instruction: u8, at: u16) {
        let [low, high] = at.to_le_bytes();
        self.bytes.extend_from_slice(&[instruction, low, high]);
    }

    /// One naming a place here by its address.
    fn abs_label(&mut self, instruction: u8, name: &'static str) {
        self.addresses.push(Hole {
            at: self.bytes.len() + 1,
            name,
        });
        self.bytes.extend_from_slice(&[instruction, 0, 0]);
    }

    /// One stepping to a place here, or running on.
    fn branch(&mut self, instruction: u8, name: &'static str) {
        self.steps.push(Hole {
            at: self.bytes.len() + 1,
            name,
        });
        self.bytes.extend_from_slice(&[instruction, 0]);
    }

    /// The bytes, every place now known.
    fn finish(mut self) -> Vec<u8> {
        for &Hole { at, name } in &self.addresses {
            let to = self.places[name];
            self.bytes[at..at + 2].copy_from_slice(&to.to_le_bytes());
        }
        for &Hole { at, name } in &self.steps {
            let to = i32::from(self.places[name]);
            let from = i32::from(PRG) + i32::try_from(at + 1).expect("a few routines");
            let step = i8::try_from(to - from).expect("a step that reaches");
            self.bytes[at] = step.to_le_bytes()[0];
        }
        self.bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_routines_a_program_reaches_are_where_it_is_told() {
        let runtime = runtime(DATA, DATA, 0);
        let jump = |at: u16| {
            let at = usize::from(at - PRG);
            assert_eq!(runtime.bytes[at], JMP);
            u16::from_le_bytes([runtime.bytes[at + 1], runtime.bytes[at + 2]])
        };
        // Each jump lands inside the routines, past the two jumps.
        for known in [SHOW_FRAME, HALT] {
            let to = jump(known);
            assert!((PRG + 6..DATA).contains(&to), "{to:#X}");
        }
    }

    #[test]
    fn the_routines_are_as_long_whatever_they_are_handed() {
        let short = runtime(DATA, DATA, 0);
        let long = runtime(0xC123, 0x9ABC, 0x0456);
        assert_eq!(short.bytes.len(), long.bytes.len());
        assert_eq!(short.reset, long.reset);
        assert_eq!(short.interrupt, long.interrupt);
    }

    #[test]
    fn a_step_back_lands_on_the_place_it_names() {
        let mut asm = RuntimeAssembler::default();
        asm.label("again");
        asm.op(INX);
        asm.branch(BNE, "again");
        // The step is counted from the byte after it: three back.
        assert_eq!(asm.finish(), [INX, BNE, 0xFD]);
    }
}
