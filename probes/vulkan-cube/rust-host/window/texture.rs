//! Bounded sRGB staging and sampler creation for the native window.
use super::{Window, ERROR, FRAME_LIMIT, RESOURCE_LIMIT};
use crate::render_abi::{SamplerInfo, TextureInfo, TextureRegion, TextureTransfer, UPLOAD};
use crate::sdl::Handle;
use std::{cell::Cell, ptr};

thread_local! {
    // Never recycle a token, even when a slot or entire window is replaced.
    // Reject exhaustion instead of wrapping into an old drawable handle.
    static NEXT_TEXTURE: Cell<u32> = const { Cell::new(1) };
}

pub(super) const TEXTURE_LIMIT: usize = RESOURCE_LIMIT * 2;

pub(super) struct TextureEntry {
    token: u32,
    pub(super) state: Texture,
}

pub(super) enum Texture {
    Staging {
        width: u32,
        height: u32,
        mips: bool,
        bytes: Vec<u8>,
    },
    Resident {
        handle: Handle,
        last_use: u64,
    },
}

impl Window {
    pub(super) fn new_texture(
        &mut self,
        width: u32,
        height: u32,
        mips: bool,
    ) -> Result<u64, String> {
        if !(1..=1024).contains(&width) || !(1..=1024).contains(&height) {
            return Ok(ERROR);
        }
        let slot = self.textures.iter().position(Option::is_none);
        if slot.is_none() && self.textures.len() == TEXTURE_LIMIT {
            return Ok(ERROR);
        }
        // Bound aggregate CPU staging, not just a single allocation.
        let bytes = (width * height * 4) as usize;
        let staged: usize = self
            .textures
            .iter()
            .flatten()
            .map(|t| match &t.state {
                Texture::Staging { width, height, .. } => (width * height * 4) as usize,
                Texture::Resident { .. } => 0,
            })
            .sum();
        if staged + bytes > 8 * 1024 * 1024 {
            return Ok(ERROR);
        }
        let token = NEXT_TEXTURE
            .with(|next| {
                let token = next.get();
                next.set(token.checked_add(1)?);
                Some(token)
            })
            .ok_or("texture tokens exhausted")?;
        let entry = Some(TextureEntry {
            token,
            state: Texture::Staging {
                width,
                height,
                mips,
                bytes: Vec::with_capacity(bytes),
            },
        });
        if let Some(i) = slot {
            self.textures[i] = entry;
        } else {
            self.textures.push(entry);
        }
        Ok(u64::from(token))
    }

    pub(super) fn texture_slot(&self, id: [u8; 4]) -> Option<usize> {
        let token = u32::from_le_bytes(id);
        self.textures
            .iter()
            .position(|slot| slot.as_ref().is_some_and(|entry| entry.token == token))
    }

    pub(super) fn append_texture(&mut self, id: [u8; 4], chunk: &[u8]) -> Result<u64, String> {
        let Some(Texture::Staging {
            width,
            height,
            bytes,
            ..
        }) = self
            .texture_slot(id)
            .and_then(|i| self.textures[i].as_mut())
            .map(|entry| &mut entry.state)
        else {
            return Ok(ERROR);
        };
        if chunk.is_empty() || chunk.len() + bytes.len() > (*width * *height * 4) as usize {
            return Ok(ERROR);
        }
        bytes.extend_from_slice(chunk);
        Ok(1)
    }

    pub(super) fn seal_texture(&mut self, id: [u8; 4]) -> Result<u64, String> {
        let Some(index) = self.texture_slot(id) else {
            return Ok(ERROR);
        };
        let Some(Texture::Staging {
            width,
            height,
            mips,
            bytes,
        }) = self.textures[index].as_ref().map(|entry| &entry.state)
        else {
            return Ok(ERROR);
        };
        let (width, height) = (*width, *height);
        let levels = if *mips {
            width.max(height).ilog2() + 1
        } else {
            1
        };
        if bytes.len() != (width * height * 4) as usize {
            return Ok(ERROR);
        }
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT {
            return Ok(0);
        }
        let sdl = self.gpu.sdl.clone();
        let staging = self.gpu.transfer(UPLOAD, bytes.len() as u32)?;
        let uploaded = (|| {
            let mapped = sdl.handle(
                unsafe { (sdl.map)(self.gpu.device, staging, false) },
                "map texture upload",
            )?;
            unsafe {
                ptr::copy_nonoverlapping(bytes.as_ptr(), mapped.cast::<u8>(), bytes.len());
                (sdl.unmap)(self.gpu.device, staging);
            }
            let handle = sdl.handle(
                unsafe {
                    (sdl.create_texture)(
                        self.gpu.device,
                        &TextureInfo {
                            kind: 0,
                            format: 52,                            // R8G8B8A8_UNORM_SRGB
                            usage: if levels > 1 { 3 } else { 1 }, // SAMPLER | COLOR_TARGET for mip generation
                            width,
                            height,
                            layers: 1,
                            levels,
                            samples: 0,
                            props: 0,
                        },
                    )
                },
                "create sampled sRGB texture",
            )?;
            let submitted = (|| {
                let commands = self.gpu.commands()?;
                unsafe {
                    let pass = (sdl.begin_copy)(commands);
                    if pass.is_null() {
                        (sdl.cancel_commands)(commands);
                        return Err(sdl.fail("begin texture upload"));
                    }
                    (sdl.upload_texture)(
                        pass,
                        &TextureTransfer {
                            transfer: staging,
                            offset: 0,
                            pixels_per_row: 0,
                            rows_per_layer: 0,
                        },
                        &TextureRegion {
                            texture: handle,
                            level: 0,
                            layer: 0,
                            x: 0,
                            y: 0,
                            z: 0,
                            width,
                            height,
                            depth: 1,
                        },
                        false,
                    );
                    (sdl.end_copy)(pass);
                    if levels > 1 {
                        (sdl.mipmaps)(commands, handle);
                    }
                }
                self.gpu.enqueue(commands)
            })();
            match submitted {
                Ok(serial) => Ok((handle, serial)),
                Err(error) => {
                    unsafe { (sdl.release_texture)(self.gpu.device, handle) };
                    Err(error)
                }
            }
        })();
        unsafe { (sdl.release_transfer)(self.gpu.device, staging) };
        let (handle, serial) = uploaded?;
        self.textures[index]
            .as_mut()
            .expect("validated texture")
            .state = Texture::Resident {
            handle,
            last_use: serial,
        };
        Ok(serial)
    }

    pub(super) fn retire_texture(&mut self, id: [u8; 4], staging: bool) -> Result<u64, String> {
        let Some(index) = self.texture_slot(id) else {
            return Ok(ERROR);
        };
        let entry = self.textures[index].as_ref().expect("validated texture");
        match &entry.state {
            Texture::Resident { last_use, .. } if !staging && *last_use > self.gpu.completed => {
                return Ok(0)
            }
            Texture::Resident { handle, .. } if !staging => unsafe {
                (self.gpu.sdl.release_texture)(self.gpu.device, *handle)
            },
            Texture::Staging { .. } if staging => {}
            _ => return Ok(ERROR),
        }
        self.textures[index] = None;
        Ok(1)
    }

    pub(super) fn sampler(
        &mut self,
        u: u8,
        v: u8,
        min: u8,
        mag: u8,
        mip: u8,
    ) -> Result<u64, String> {
        if self.samplers.len() == RESOURCE_LIMIT * 2
            || u > 2
            || v > 2
            || min > 1
            || mag > 1
            || mip > 2
        {
            return Ok(ERROR);
        }
        let wrap = [0, 2, 1]; // repeat, clamp to edge, mirror
        let info = SamplerInfo {
            min: min.into(),
            mag: mag.into(),
            mipmap: i32::from(mip == 2),
            address: [wrap[u as usize], wrap[v as usize], 2],
            bias: 0.0,
            anisotropy: 0.0,
            compare: 0,
            min_lod: 0.0,
            max_lod: if mip == 0 { 0.0 } else { 16.0 },
            flags: [0; 4],
            props: 0,
        };
        let sdl = &self.gpu.sdl;
        let sampler = sdl.handle(
            unsafe { (sdl.create_sampler)(self.gpu.device, &info) },
            "create sampler",
        )?;
        let id = self.id(self.samplers.len());
        self.samplers.push(sampler);
        Ok(id)
    }
}
