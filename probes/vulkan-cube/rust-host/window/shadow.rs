//! The sampled output is local to a submission, not a texture handle that can escape it.
use super::{finite_floats, DepthSlot, Window, ERROR, FRAME_LIMIT, RESOURCE_LIMIT};
use crate::render_abi::{
    BufferBinding, DepthTarget, SampleBinding, SamplerInfo, TextureInfo, D16_UNORM,
};
use crate::{sdl::Handle, Gpu};
use std::ptr;

const SIZE: u32 = 1024;
const USAGE: u32 = 1 | 4; // SAMPLER | DEPTH_STENCIL_TARGET

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ShadowStage {
    None,
    Write,
    Read,
}

pub(super) struct DepthPass {
    pipeline: Handle,
    pub(super) view: [u8; 32],
    pub(super) meshes: Vec<usize>,
}

#[derive(Default)]
pub(super) struct ShadowTargets {
    pub(super) maps: [DepthSlot; FRAME_LIMIT as usize],
    sampler: Handle,
}

impl Window {
    pub(super) fn shadow_supported(&self) -> bool {
        unsafe { (self.gpu.sdl.texture_supports_format)(self.gpu.device, D16_UNORM, 0, USAGE) }
    }

    pub(super) fn draw_shadowed(&mut self, color: [u8; 3], data: &[u8]) -> Result<u64, String> {
        let Some((producer, rest)) = data.split_at_checked(37) else {
            return Ok(ERROR);
        };
        let (id, view) = producer[..36].split_at(4);
        let count = usize::from(producer[36]);
        let Some(pipeline) = self
            .slot(id.try_into().unwrap())
            .and_then(|i| self.pipelines.get(i))
            .filter(|p| p.shadow == ShadowStage::Write)
        else {
            return Ok(ERROR);
        };
        let Some((casters, consumer)) = rest.split_at_checked(count * 4) else {
            return Ok(ERROR);
        };
        if !(1..=RESOURCE_LIMIT).contains(&count) || !finite_floats(view) {
            return Ok(ERROR);
        }
        let mut meshes = Vec::with_capacity(count);
        for caster in casters.chunks_exact(4) {
            let Some(index) = self.slot(caster.try_into().unwrap()) else {
                return Ok(ERROR);
            };
            if !self
                .meshes
                .get(index)
                .and_then(Option::as_ref)
                .is_some_and(|mesh| mesh.textured && mesh.index.is_some())
            {
                return Ok(ERROR);
            }
            meshes.push(index);
        }
        let Some(draw) = self.textured_draw(consumer, false, ShadowStage::Read) else {
            return Ok(ERROR);
        };
        let depth = DepthPass {
            pipeline: pipeline.handle,
            view: view.try_into().unwrap(),
            meshes,
        };
        self.present_with_depth(color, Some(draw), Some(depth))
    }

    pub(super) fn shadow_binding(&mut self, index: usize) -> Result<SampleBinding, String> {
        let slot = &mut self.shadows.maps[index];
        if slot.last_use > self.gpu.completed {
            return Err("shadow attachment still in use".into());
        }
        let sdl = &self.gpu.sdl;
        let device = self.gpu.device;
        if slot.handle.is_null() {
            let info = TextureInfo {
                kind: 0,
                format: D16_UNORM,
                usage: USAGE,
                width: SIZE,
                height: SIZE,
                layers: 1,
                levels: 1,
                samples: 0,
                props: 0,
            };
            slot.handle = sdl.handle(
                unsafe { (sdl.create_texture)(device, &info) },
                "create shadow attachment",
            )?;
        }
        if self.shadows.sampler.is_null() {
            let info = SamplerInfo {
                min: 0,
                mag: 0,
                mipmap: 0,
                address: [2; 3],
                bias: 0.0,
                anisotropy: 0.0,
                compare: 4,
                min_lod: 0.0,
                max_lod: 0.0,
                flags: [0, 1, 0, 0],
                props: 0,
            }; // nearest, clamp, LESS_OR_EQUAL with comparison enabled
            self.shadows.sampler = sdl.handle(
                unsafe { (sdl.create_sampler)(device, &info) },
                "create shadow sampler",
            )?;
        }
        Ok(SampleBinding {
            texture: slot.handle,
            sampler: self.shadows.sampler,
        })
    }

    pub(super) fn record_depth(
        &self,
        commands: Handle,
        depth: &DepthPass,
        texture: Handle,
    ) -> Result<(), String> {
        let sdl = &self.gpu.sdl;
        let target = DepthTarget {
            texture,
            clear_depth: 1.0,
            load: 1,
            store: 0, // clear then STORE for the consumer
            stencil_load: 2,
            stencil_store: 1,
            flags: [0; 4],
        };
        unsafe {
            (sdl.vertex_uniform)(commands, 0, depth.view.as_ptr().cast(), 32);
            let pass = (sdl.begin_render)(commands, ptr::null(), 0, ptr::from_ref(&target).cast());
            if pass.is_null() {
                return Err(sdl.fail("begin shadow depth pass"));
            }
            (sdl.bind_graphics)(pass, depth.pipeline);
            for &i in &depth.meshes {
                let mesh = self.meshes[i].as_ref().expect("preflight caster");
                let (index, count) = mesh.index.expect("indexed caster");
                (sdl.bind_vertex_buffer)(
                    pass,
                    0,
                    &BufferBinding {
                        buffer: mesh.buffer,
                        offset: 0,
                    },
                    1,
                );
                (sdl.bind_index_buffer)(
                    pass,
                    &BufferBinding {
                        buffer: index,
                        offset: 0,
                    },
                    0,
                );
                (sdl.draw_indexed)(pass, count, 1, 0, 0, 0);
            }
            (sdl.end_render)(pass);
        }
        Ok(())
    }

    #[cfg(faun_window_test)]
    pub(super) fn two_live_shadows(&self) -> bool {
        let [a, b] = &self.shadows.maps;
        !a.handle.is_null()
            && !b.handle.is_null()
            && a.handle != b.handle
            && a.last_use > self.gpu.completed
            && b.last_use > self.gpu.completed
            && a.last_use != b.last_use
    }

    pub(super) fn submitted_depth(&mut self, index: usize, pass: &DepthPass, serial: u64) {
        self.shadows.maps[index].last_use = serial;
        for &mesh in &pass.meshes {
            self.meshes[mesh]
                .as_mut()
                .expect("submitted caster")
                .last_use = serial;
        }
    }
}

impl ShadowTargets {
    pub(super) unsafe fn release(&self, gpu: &Gpu) {
        unsafe {
            if !self.sampler.is_null() {
                (gpu.sdl.release_sampler)(gpu.device, self.sampler);
            }
            for slot in &self.maps {
                if !slot.handle.is_null() {
                    (gpu.sdl.release_texture)(gpu.device, slot.handle);
                }
            }
        }
    }
}
