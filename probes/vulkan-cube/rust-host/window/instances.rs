//! Immutable per-instance vertex streams, retained to their last draw fence.
use super::{finite_floats, Window, ERROR, FRAME_LIMIT, RESOURCE_LIMIT};
use crate::render_abi::UPLOAD;
use crate::sdl::{Handle, Region, TransferLocation};
use std::{cell::Cell, ptr};

pub(super) const STRIDE: u32 = 64; // three affine rows and one linear RGBA tint
const MAX_COUNT: u32 = 16_384;
const MAX_STAGING: usize = 2 * 1024 * 1024;

thread_local! {
    static NEXT_STREAM: Cell<u32> = const { Cell::new(1) };
}

pub(super) struct Stream {
    id: u32,
    count: u32,
    pub(super) state: Storage,
}

pub(super) enum Storage {
    Cpu(Vec<u8>),
    Gpu { buffer: Handle, last_use: u64 },
}

#[derive(Clone, Copy)]
pub(super) struct Range {
    pub(super) slot: usize,
    pub(super) buffer: Handle,
    pub(super) offset: u32,
    pub(super) count: u32,
}

impl Window {
    fn stream_slot(&self, id: [u8; 4]) -> Option<usize> {
        let id = u32::from_le_bytes(id);
        self.streams
            .iter()
            .position(|slot| slot.as_ref().is_some_and(|s| s.id == id))
    }

    pub(super) fn stream_range(&self, id: [u8; 4], first: u32, count: u32) -> Option<Range> {
        let slot = self.stream_slot(id)?;
        let stream = self.streams[slot].as_ref()?;
        let Storage::Gpu { buffer, .. } = stream.state else {
            return None;
        };
        if count == 0 || first.checked_add(count)? > stream.count {
            return None;
        }
        Some(Range {
            slot,
            buffer,
            offset: first * STRIDE,
            count,
        })
    }

    pub(super) fn new_stream(&mut self, count: u16) -> Result<u64, String> {
        let count = u32::from(count);
        let slot = self.streams.iter().position(Option::is_none);
        if !(1..=MAX_COUNT).contains(&count)
            || (slot.is_none() && self.streams.len() == RESOURCE_LIMIT)
        {
            return Ok(ERROR);
        }
        let bytes = (count * STRIDE) as usize;
        let staged: usize = self
            .streams
            .iter()
            .flatten()
            .filter_map(|s| match &s.state {
                Storage::Cpu(buffer) => Some(buffer.capacity()),
                Storage::Gpu { .. } => None,
            })
            .sum();
        if staged + bytes > MAX_STAGING {
            return Ok(ERROR);
        }
        let id = NEXT_STREAM
            .with(|next| {
                let id = next.get();
                next.set(id.checked_add(1)?);
                Some(id)
            })
            .ok_or("instance stream identities exhausted")?;
        let stream = Some(Stream {
            id,
            count,
            state: Storage::Cpu(Vec::with_capacity(bytes)),
        });
        if let Some(slot) = slot {
            self.streams[slot] = stream;
        } else {
            self.streams.push(stream);
        }
        Ok(id.into())
    }

    pub(super) fn append_stream(&mut self, id: [u8; 4], chunk: &[u8]) -> Result<u64, String> {
        let Some(slot) = self.stream_slot(id) else {
            return Ok(ERROR);
        };
        let stream = self.streams[slot].as_mut().expect("validated stream");
        let Storage::Cpu(bytes) = &mut stream.state else {
            return Ok(ERROR);
        };
        if chunk.is_empty()
            || chunk.len() % STRIDE as usize != 0
            || bytes.len() + chunk.len() > (stream.count * STRIDE) as usize
            || !finite_floats(chunk)
        {
            return Ok(ERROR);
        }
        bytes.extend_from_slice(chunk);
        Ok(1)
    }

    pub(super) fn seal_stream(&mut self, id: [u8; 4]) -> Result<u64, String> {
        let Some(slot) = self.stream_slot(id) else {
            return Ok(ERROR);
        };
        let stream = self.streams[slot].as_ref().expect("validated stream");
        let Storage::Cpu(bytes) = &stream.state else {
            return Ok(ERROR);
        };
        let size = stream.count * STRIDE;
        if bytes.len() != size as usize {
            return Ok(ERROR);
        }
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT {
            return Ok(0);
        }
        let sdl = &self.gpu.sdl.clone();
        let buffer = self.gpu.buffer(1, size)?; // VERTEX
        let upload = (|| {
            let staging = self.gpu.transfer(UPLOAD, size)?;
            let submitted = (|| {
                let mapped = sdl.handle(
                    unsafe { (sdl.map)(self.gpu.device, staging, false) },
                    "map instance upload",
                )?;
                unsafe {
                    ptr::copy_nonoverlapping(bytes.as_ptr(), mapped.cast::<u8>(), bytes.len());
                    (sdl.unmap)(self.gpu.device, staging);
                }
                let commands = self.gpu.commands()?;
                unsafe {
                    let pass = (sdl.begin_copy)(commands);
                    if pass.is_null() {
                        (sdl.cancel_commands)(commands);
                        return Err(sdl.fail("begin instance upload"));
                    }
                    (sdl.upload)(
                        pass,
                        &TransferLocation {
                            buffer: staging,
                            offset: 0,
                        },
                        &Region {
                            buffer,
                            offset: 0,
                            size,
                        },
                        false,
                    );
                    (sdl.end_copy)(pass);
                }
                self.gpu.enqueue(commands)
            })();
            unsafe { (sdl.release_transfer)(self.gpu.device, staging) };
            submitted
        })();
        let serial = match upload {
            Ok(serial) => serial,
            Err(error) => {
                unsafe { (sdl.release_buffer)(self.gpu.device, buffer) };
                return Err(error);
            }
        };
        self.streams[slot].as_mut().expect("validated stream").state = Storage::Gpu {
            buffer,
            last_use: serial,
        };
        Ok(serial)
    }

    pub(super) fn drop_stream(&mut self, id: [u8; 4], staging: bool) -> Result<u64, String> {
        let Some(slot) = self.stream_slot(id) else {
            return Ok(ERROR);
        };
        let stream = self.streams[slot].as_ref().expect("validated stream");
        match stream.state {
            Storage::Gpu { last_use, .. } if !staging && last_use > self.gpu.completed => {
                return Ok(0)
            }
            Storage::Gpu { buffer, .. } if !staging => unsafe {
                (self.gpu.sdl.release_buffer)(self.gpu.device, buffer);
            },
            Storage::Cpu(_) if staging => {}
            _ => return Ok(ERROR),
        }
        self.streams[slot] = None;
        Ok(1)
    }
}
