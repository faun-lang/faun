//! Routines that send messages to Objective-C objects and draw pictures with
//! Core Graphics.
//!
//! `AppKit`'s windows need both. An object is passed as its address in a word,
//! and only the target's Faun package uses these addresses.

use super::Builder;
use crate::import::Import;
use crate::select::Opcode;
use faun_regalloc::registers::VReg;

/// `kCGBitmapByteOrder32Little | kCGImageAlphaNoneSkipFirst`. The bytes of a
/// pixel in memory are blue, green, red and one that is ignored.
const BGRX: u64 = 0x2006;
const PIXEL_BYTES: u64 = 4;

/// Returns the class with this name, or zero if there is none. The name ends in
/// a zero byte.
pub(super) fn class(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcGetClass, &[args[0]], &[])
}

/// Returns the selector with this name, which ends in a zero byte.
pub(super) fn selector(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::SelRegisterName, &[args[0]], &[])
}

/// Sends a message with four words. A method that takes fewer ignores the rest.
pub(super) fn send(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcMsgSend, &args[..6], &[])
}

/// Sends a message with a rectangle, which is four floats, followed by three
/// words.
pub(super) fn send_rect(builder: &mut Builder, args: &[VReg]) -> VReg {
    let integers = [args[0], args[1], args[6], args[7], args[8]];
    builder.foreign(Import::ObjcMsgSend, &integers, &args[2..6])
}

/// Sends a message with the address and length of some bytes, followed by a
/// word.
pub(super) fn send_bytes(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcMsgSend, &args[..5], &[])
}

/// Sends a message that returns a rectangle. Its four floats, 32 bytes in all,
/// are written at the address in the third operand.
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

/// Copies a string that ends in a zero byte. Copies at most `space` bytes to
/// `room` and returns how many it copied.
pub(super) fn copy_text(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (text, room, space) = (args[0], args[1], args[2]);
    let length = builder.foreign(Import::Strlen, &[text], &[]);
    let fits = builder.binary(Opcode::Below, length, space);
    let copied = builder.select(fits, length, space);
    builder.foreign(Import::Memcpy, &[room, text, copied], &[]);
    copied
}

/// Starts an autorelease pool. Objects that are autoreleased after this are
/// released by [`drain`].
pub(super) fn pool(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcAutoreleasePoolPush, &[], &[])
}

pub(super) fn drain(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcAutoreleasePoolPop, &[args[0]], &[])
}

/// Releases an object, or does nothing if its address is zero. This also works
/// for Core Graphics's objects.
pub(super) fn release(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::ObjcRelease, &[args[0]], &[])
}

/// Creates a picture to draw into, with a width and height in pixels. [`BGRX`]
/// gives the order of a pixel's bytes.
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

/// Copies pixels into the picture and returns an image of it. The bytes must
/// have exactly the picture's size.
pub(super) fn draw(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (context, pixels, length) = (args[0], args[1], args[2]);
    let data = builder.foreign(Import::CgBitmapContextGetData, &[context], &[]);
    builder.foreign(Import::Memcpy, &[data, pixels, length], &[]);
    builder.foreign(Import::CgBitmapContextCreateImage, &[context], &[])
}

/// `kCFFileDescriptorReadCallBack`.
const READABLE: u64 = 1;

/// Creates an object that ends a wait of the current run loop when the
/// descriptor has something to read. The second operand is the run loop's mode.
/// The object works once each time it's armed.
///
/// A wait ends as soon as the run loop has called any callback, so this
/// callback has nothing to do. `CFFileDescriptorDisableCallBacks` can serve as
/// the callback because its first parameter is the same. The callbacks it
/// disables are already disabled by then.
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

/// Takes the object that [`waker`] made out of its run loop.
pub(super) fn invalidate(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.foreign(Import::CfFileDescriptorInvalidate, &[args[0]], &[])
}
