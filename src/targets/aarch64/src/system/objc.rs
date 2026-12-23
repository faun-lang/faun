//! Messages to Objective-C objects and pictures drawn by Core Graphics,
//! which `AppKit`'s windows are made of. Every object is passed as its
//! address, a word, which only the target's Faun package holds.

use super::Builder;
use crate::import::Import;
use crate::select::Opcode;
use faun_regalloc::registers::VReg;

/// `kCGBitmapByteOrder32Little | kCGImageAlphaNoneSkipFirst`: a pixel is
/// blue, green, red and an ignored byte, in that order in memory.
const BGRX: u64 = 0x2006;
const PIXEL_BYTES: u64 = 4;

/// The class named by the bytes, which end in a zero, or zero where there
/// is none.
pub(super) fn class(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcGetClass, &[args[0]], &[])
}

/// The selector named by the bytes, which end in a zero.
pub(super) fn selector(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::SelRegisterName, &[args[0]], &[])
}

/// Sends the selector to the receiver with four words, of which the method
/// reads those it takes.
pub(super) fn send(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcMsgSend, &args[..6], &[])
}

/// Sends the selector to the receiver with a rectangle, four floats, then
/// three words.
pub(super) fn send_rect(builder: &mut Builder, args: &[VReg]) -> VReg {
    let integers = [args[0], args[1], args[6], args[7], args[8]];
    builder.foreign(Import::ObjcMsgSend, &integers, &args[2..6])
}

/// Sends the selector to the receiver with the bytes' address and length,
/// then a word.
pub(super) fn send_bytes(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcMsgSend, &args[..5], &[])
}

/// Sends the selector to the receiver and writes the four floats a
/// rectangle returns, 32 bytes, to the room after the bytes it is passed.
pub(super) fn measure(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (receiver, selector, room) = (args[0], args[1], args[2]);
    builder.foreign_storing(
        Import::ObjcMsgSend,
        &[receiver, selector],
        &[],
        Some((4, room)),
    );
    builder.word(32)
}

/// Copies the text at an address, which ends in a zero, to the room, as
/// much as fits.
pub(super) fn copy_text(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (text, room, space) = (args[0], args[1], args[2]);
    let length = builder.foreign(Import::Strlen, &[text], &[]);
    let fits = builder.binary(Opcode::Below, length, space);
    let copied = builder.select(fits, length, space);
    builder.foreign(Import::Memcpy, &[room, text, copied], &[]);
    copied
}

/// A pool that the objects autoreleased from now on are released with.
pub(super) fn pool(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcAutoreleasePoolPush, &[], &[])
}

pub(super) fn drain(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcAutoreleasePoolPop, &[args[0]], &[])
}

/// Gives up a claim on an object, or does nothing where it is zero. Core
/// Graphics's objects are Objective-C's too.
pub(super) fn release(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcRelease, &[args[0]], &[])
}

/// A picture of the width and height in pixels, in the order [`BGRX`]
/// says, to draw into.
pub(super) fn bitmap(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (width, height) = (args[0], args[1]);
    let space = builder.foreign(Import::CgColorSpaceCreateDeviceRgb, &[], &[]);
    let anywhere = builder.word(0);
    let bits = builder.word(8);
    let row = builder.multiply_by(width, PIXEL_BYTES);
    let order = builder.word(BGRX);
    let context = builder.foreign(
        Import::CgBitmapContextCreate,
        &[anywhere, width, height, bits, row, space, order],
        &[],
    );
    builder.foreign(Import::ObjcRelease, &[space], &[]);
    context
}

/// Copies the bytes into the picture, whose size they must be, and
/// returns an image of it.
pub(super) fn draw(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (context, pixels, length) = (args[0], args[1], args[2]);
    let data = builder.foreign(Import::CgBitmapContextGetData, &[context], &[]);
    builder.foreign(Import::Memcpy, &[data, pixels, length], &[]);
    builder.foreign(Import::CgBitmapContextCreateImage, &[context], &[])
}

/// `kCFFileDescriptorReadCallBack`.
const READABLE: u64 = 1;

/// What ends a wait of the current run loop in the mode it is passed once
/// the descriptor has something to read. It must be armed again after each
/// time.
///
/// A run loop's wait ends once it has called back, so nothing is left for
/// the callback to do. `CFFileDescriptorDisableCallBacks` takes what a
/// callback is passed first, and does what was already done.
pub(super) fn waker(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (descriptor, mode) = (args[0], args[1]);
    let none = builder.word(0);
    let callback = builder.foreign_address(Import::CfFileDescriptorDisableCallBacks);
    let waker = builder.foreign(
        Import::CfFileDescriptorCreate,
        &[none, descriptor, none, callback, none],
        &[],
    );
    let source = builder.foreign(
        Import::CfFileDescriptorCreateRunLoopSource,
        &[none, waker, none],
        &[],
    );
    let run_loop = builder.foreign(Import::CfRunLoopGetCurrent, &[], &[]);
    builder.foreign(Import::CfRunLoopAddSource, &[run_loop, source, mode], &[]);
    builder.foreign(Import::ObjcRelease, &[source], &[]);
    waker
}

pub(super) fn arm(builder: &mut Builder, args: &[VReg]) -> VReg {
    let readable = builder.word(READABLE);
    builder.foreign(
        Import::CfFileDescriptorEnableCallBacks,
        &[args[0], readable],
        &[],
    )
}

/// Takes the waker out of its run loop.
pub(super) fn invalidate(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::CfFileDescriptorInvalidate, &[args[0]], &[])
}
