//! Test-only independent color snapshots through the window draw path.
use super::{Window, ERROR};
use crate::render_abi::{TextureInfo, TextureRegion, TextureTransfer, RGBA8};
use crate::sdl::{Handle, DOWNLOAD};

const SIZE: u32 = 64; // 256-byte download row, including on Metal.
const BGRA8: i32 = 12;

#[derive(Default)]
pub(super) struct Capture {
    color: Handle,
    format: i32,
    armed: Option<usize>,
    snapshots: [Snapshot; 3],
}

#[derive(Default)]
struct Snapshot {
    transfer: Handle,
    serial: u64,
}

impl Window {
    pub(super) fn capture_control(&mut self, mode: u8, id: usize) -> Result<u64, String> {
        match mode {
            b'c' if self.capture.armed.is_none()
                && self
                    .capture
                    .snapshots
                    .get(id)
                    .is_some_and(|s| s.serial == 0) =>
            {
                if self.capture.color.is_null() {
                    let sdl = &self.gpu.sdl;
                    let format = unsafe { (sdl.swapchain_format)(self.gpu.device, self.window) };
                    if !matches!(format, RGBA8 | BGRA8) {
                        return Err("expected an SDR swapchain for the capture fixture".into());
                    }
                    self.capture.color = sdl.handle(
                        unsafe {
                            (sdl.create_texture)(
                                self.gpu.device,
                                &TextureInfo {
                                    kind: 0,
                                    format,
                                    usage: 2,
                                    width: SIZE,
                                    height: SIZE,
                                    layers: 1,
                                    levels: 1,
                                    samples: 0,
                                    props: 0,
                                },
                            )
                        },
                        "create test capture target",
                    )?;
                    self.capture.format = format;
                }
                let snapshot = &mut self.capture.snapshots[id];
                if snapshot.transfer.is_null() {
                    snapshot.transfer = self.gpu.transfer(DOWNLOAD, SIZE * SIZE * 4)?;
                }
                self.capture.armed = Some(id);
                Ok(1)
            }
            b'g' | b'j' => self.take_capture(id, mode == b'j'),
            b'p' => {
                self.gpu
                    .poll_through((self.gpu.completed + 1).min(self.gpu.submitted));
                Ok(self.gpu.completed)
            }
            _ => Ok(ERROR),
        }
    }

    fn take_capture(&mut self, id: usize, digest: bool) -> Result<u64, String> {
        let Some(slot) = self.capture.snapshots.get_mut(id) else {
            return Ok(ERROR);
        };
        if slot.serial == 0 || slot.serial > self.gpu.completed {
            return Ok(0); // No CPU read of storage still in use by the GPU.
        }
        let sdl = &self.gpu.sdl;
        let mapped = sdl.handle(
            unsafe { (sdl.map)(self.gpu.device, slot.transfer, false) },
            "map completed texture snapshot",
        )?;
        let value = unsafe {
            if digest {
                let bytes =
                    std::slice::from_raw_parts(mapped.cast::<u8>(), (SIZE * SIZE * 4) as usize);
                // A whole-image parity check, independent of swapchain channel order.
                bytes.iter().fold(0xcbf29ce484222325u64, |hash, b| {
                    (hash ^ u64::from(*b)).wrapping_mul(0x100000001b3)
                }) & 0x7fff_ffff_ffff_ffff
            } else {
                let mut rgba = *mapped
                    .cast::<[u8; 4]>()
                    .add((SIZE * (SIZE / 2) + SIZE / 2) as usize);
                if self.capture.format == BGRA8 {
                    rgba.swap(0, 2);
                }
                u32::from_le_bytes(rgba).into()
            }
        };
        unsafe { (sdl.unmap)(self.gpu.device, slot.transfer) };
        slot.serial = 0;
        Ok(value)
    }

    pub(super) fn sample_capture(&self, id: usize, x: u32, y: u32) -> Result<u64, String> {
        let Some(slot) = self.capture.snapshots.get(id) else {
            return Ok(ERROR);
        };
        if x >= SIZE || y >= SIZE {
            return Ok(ERROR);
        }
        if slot.serial == 0 || slot.serial > self.gpu.completed {
            return Ok(0);
        }
        let sdl = &self.gpu.sdl;
        let mapped = sdl.handle(
            unsafe { (sdl.map)(self.gpu.device, slot.transfer, false) },
            "map completed texture snapshot",
        )?;
        let mut rgba = unsafe { *mapped.cast::<[u8; 4]>().add((y * SIZE + x) as usize) };
        unsafe { (sdl.unmap)(self.gpu.device, slot.transfer) };
        if self.capture.format == BGRA8 {
            rgba.swap(0, 2);
        }
        Ok(u64::from(u32::from_le_bytes(rgba)))
    }

    pub(super) fn compare_captures(&self, left: usize, right: usize) -> Result<u64, String> {
        let available = |i: usize| {
            self.capture
                .snapshots
                .get(i)
                .filter(|slot| slot.serial != 0 && slot.serial <= self.gpu.completed)
        };
        let (Some(left), Some(right)) = (available(left), available(right)) else {
            return Ok(ERROR);
        };
        if left.transfer == right.transfer {
            return Ok(ERROR);
        }
        let sdl = &self.gpu.sdl;
        let device = self.gpu.device;
        let a = sdl.handle(
            unsafe { (sdl.map)(device, left.transfer, false) },
            "map left snapshot",
        )?;
        let result = sdl
            .handle(
                unsafe { (sdl.map)(device, right.transfer, false) },
                "map right snapshot",
            )
            .map(|b| unsafe {
                let size = (SIZE * SIZE * 4) as usize;
                let equal = std::slice::from_raw_parts(a.cast::<u8>(), size)
                    == std::slice::from_raw_parts(b.cast::<u8>(), size);
                (sdl.unmap)(device, right.transfer);
                u64::from(equal)
            });
        unsafe { (sdl.unmap)(device, left.transfer) };
        result
    }

    pub(super) fn capture_target(&self) -> Option<(Handle, u32, u32)> {
        self.capture.armed.map(|_| (self.capture.color, SIZE, SIZE))
    }

    pub(super) fn record_capture(&self, commands: Handle) -> Result<(), String> {
        let Some(id) = self.capture.armed else {
            return Ok(());
        };
        let sdl = &self.gpu.sdl;
        unsafe {
            let pass = (sdl.begin_copy)(commands);
            if pass.is_null() {
                return Err(sdl.fail("begin texture snapshot"));
            }
            (sdl.download_texture)(
                pass,
                &TextureRegion {
                    texture: self.capture.color,
                    level: 0,
                    layer: 0,
                    x: 0,
                    y: 0,
                    z: 0,
                    width: SIZE,
                    height: SIZE,
                    depth: 1,
                },
                &TextureTransfer {
                    transfer: self.capture.snapshots[id].transfer,
                    offset: 0,
                    pixels_per_row: SIZE,
                    rows_per_layer: SIZE,
                },
            );
            (sdl.end_copy)(pass);
        }
        Ok(())
    }

    pub(super) fn submitted_capture(&mut self, serial: u64) {
        if let Some(id) = self.capture.armed.take() {
            self.capture.snapshots[id].serial = serial;
        }
    }

    pub(super) fn release_captures(&self) {
        let sdl = &self.gpu.sdl;
        unsafe {
            for snapshot in &self.capture.snapshots {
                if !snapshot.transfer.is_null() {
                    (sdl.release_transfer)(self.gpu.device, snapshot.transfer);
                }
            }
            if !self.capture.color.is_null() {
                (sdl.release_texture)(self.gpu.device, self.capture.color);
            }
        }
    }
}
