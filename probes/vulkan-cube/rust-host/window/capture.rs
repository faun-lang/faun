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
                    snapshot.transfer = self.gpu.transfer(DOWNLOAD, SIZE * 4)?;
                }
                self.capture.armed = Some(id);
                Ok(1)
            }
            b'g' => self.take_capture(id),
            b'p' => {
                self.gpu
                    .poll_through((self.gpu.completed + 1).min(self.gpu.submitted));
                Ok(self.gpu.completed)
            }
            _ => Ok(ERROR),
        }
    }

    fn take_capture(&mut self, id: usize) -> Result<u64, String> {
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
        let mut rgba: [u8; 4] = unsafe { *mapped.cast::<[u8; 4]>().add((SIZE / 2) as usize) };
        unsafe { (sdl.unmap)(self.gpu.device, slot.transfer) };
        if self.capture.format == BGRA8 {
            rgba.swap(0, 2);
        }
        slot.serial = 0;
        Ok(u32::from_le_bytes(rgba).into())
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
                    y: SIZE / 2,
                    z: 0,
                    width: SIZE,
                    height: 1,
                    depth: 1,
                },
                &TextureTransfer {
                    transfer: self.capture.snapshots[id].transfer,
                    offset: 0,
                    pixels_per_row: SIZE,
                    rows_per_layer: 1,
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
