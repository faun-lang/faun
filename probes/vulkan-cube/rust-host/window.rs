//! Same-thread SDL window lifecycle and a bounded, nonblocking frame queue.
use crate::{render_abi::ColorTarget, Gpu, Sdl};
use crate::sdl::{self, Handle, TransferLocation, Region};
use crate::render_abi::{
    BufferBinding, ColorDescription, DepthTarget, GraphicsInfo, ShaderInfo, TextureInfo,
    VertexAttribute, VertexBufferDesc, D32_FLOAT, SampleBinding,
};
use std::{
    cell::{Cell, RefCell},
    ptr,
    rc::Rc,
};

#[cfg(faun_window_test)]
mod capture;
mod instances;
mod shadow;
mod texture;
use shadow::{DepthPass, ShadowStage, ShadowTargets};
use texture::{Texture, TextureEntry};

const FRAME_LIMIT: u64 = 2;
const RESOURCE_LIMIT: usize = 16; // bounded spike, handles are never reused
const UV_VERTEX_SIZE: usize = 20;
const VERTEX_SIZE: usize = 12; // three little-endian F32 components

const ERROR: u64 = u64::MAX;
const HIDDEN_OR_MINIMIZED: u64 = 0x08 | 0x40;
const WINDOW_FLAGS: u64 = 0x20 | 0x2000; // resizable, high pixel density
const QUIT: u32 = 0x100;
const EXPOSED: u32 = 0x204;
const RESTORED: u32 = 0x20b;
const RESIZED: u32 = 0x206;
const PIXEL_SIZE_CHANGED: u32 = 0x207;
const CLOSE_REQUESTED: u32 = 0x210;
const KEY_DOWN: u32 = 0x300;

// SDL 3.2's event union has fixed 128-byte storage and 8-byte alignment.
// Read only common/window/keyboard fields transcribed from SDL_events.h.
#[repr(C, align(8))]
struct Event([u8; 128]);

impl Event {
    fn get(&self, offset: usize) -> u32 {
        u32::from_ne_bytes(self.0[offset..offset + 4].try_into().unwrap())
    }
    #[cfg(faun_window_test)]
    fn put(&mut self, offset: usize, value: u32) {
        self.0[offset..offset + 4].copy_from_slice(&value.to_ne_bytes());
    }
}

thread_local! {
    static WINDOW: RefCell<Option<Window>> = const { RefCell::new(None) };
    static NEXT_WINDOW: Cell<u32> = const { Cell::new(1) };
}

pub(crate) fn active() -> bool {
    WINDOW.with(|state| state.try_borrow().map_or(true, |s| s.is_some()))
}

pub(crate) fn call(packet: &[u8]) -> Result<u64, String> {
    WINDOW.with(|cell| {
        let mut state = cell
            .try_borrow_mut()
            .map_err(|_| "reentrant window effect")?;
        match packet {
            [b'o', w0, w1, h0, h1] if state.is_none() => {
                let width = u16::from_le_bytes([*w0, *w1]);
                let height = u16::from_le_bytes([*h0, *h1]);
                *state = Some(Window::open(width, height)?);
                Ok(1)
            }
            [b'q'] => {
                let window = state.as_ref().ok_or("no open window")?;
                if window.gpu.completed != window.gpu.submitted {
                    return Ok(0); // caller has not polled outstanding fences
                }
                let frames = window.gpu.submitted;
                *state = None;
                Ok(frames + 1)
            }
            [b'a'] => {
                // Failure path: explicitly tear down an incomplete frame loop.
                *state = None;
                Ok(1)
            }
            _ => state.as_mut().ok_or("no open window")?.dispatch(packet),
        }
    })
}

struct Mesh {
    buffer: Handle,
    vertices: u32,
    index: Option<(Handle, u32)>,
    last_use: u64,
    textured: bool,
}

#[derive(Clone, Copy)]
struct Pipeline {
    handle: Handle,
    depth: bool,
    textured: bool,
    instanced: bool,
    shadow: ShadowStage,
}

struct DrawItem {
    pipeline: Pipeline,
    mesh: usize,
    sample: Option<Sample>,
    instances: Option<instances::Range>,
}
struct Sample {
    texture: usize,
    sampler: usize,
    factor: [u8; 16],
}
struct Draw {
    items: Vec<DrawItem>,
    uniform: Option<[u8; 32]>,
}

#[derive(Default)]
struct DepthSlot {
    handle: Handle,
    extent: (u32, u32),
    last_use: u64,
}

struct Window {
    gpu: Gpu,
    window: Handle,
    id: u32,
    generation: u32,
    extent: (u32, u32),
    meshes: Vec<Option<Mesh>>,
    pipelines: Vec<Pipeline>,
    textures: Vec<Option<TextureEntry>>,
    streams: Vec<Option<instances::Stream>>,
    #[cfg(faun_window_test)]
    frame_draws: u64,
    samplers: Vec<Handle>,
    depth: [DepthSlot; FRAME_LIMIT as usize],
    shadows: ShadowTargets,
    #[cfg(faun_window_test)]
    capture: capture::Capture,
}

impl Window {
    fn open(width: u16, height: u16) -> Result<Self, String> {
        if !(64..=8192).contains(&width) || !(64..=8192).contains(&height) {
            return Err("invalid window dimensions".into());
        }
        let generation = NEXT_WINDOW.with(|next| {
            let value = next.get();
            if value >= (1 << 24) {
                return Err("window generations exhausted");
            }
            next.set(value + 1);
            Ok(value)
        })?;
        let sdl = Rc::new(Sdl::load()?);
        // Leave an explicitly selected environment driver alone. Clear any
        // offscreen hint left behind by a prior headless session on Linux.
        #[cfg(target_os = "linux")]
        unsafe {
            (sdl.reset_hint)(c"SDL_VIDEO_DRIVER".as_ptr());
        }
        let gpu = Gpu::open_video(sdl, true)?;
        let sdl = &gpu.sdl;
        let window = sdl.handle(
            unsafe {
                (sdl.create_window)(
                    c"Faun NoGFX".as_ptr(),
                    width.into(),
                    height.into(),
                    WINDOW_FLAGS,
                )
            },
            "create window",
        )?;
        if !unsafe { (sdl.window_claim)(gpu.device, window) } {
            let error = sdl.fail("claim window for presentation");
            unsafe { (sdl.destroy_window)(window) };
            return Err(error);
        }
        let id = unsafe { (sdl.window_id)(window) };
        let result = Self {
            gpu,
            window,
            id,
            generation,
            extent: (0, 0),
            meshes: Vec::new(),
            pipelines: Vec::new(),
            textures: Vec::new(),
            streams: Vec::new(),
            #[cfg(faun_window_test)]
            frame_draws: 0,
            samplers: Vec::new(),
            depth: Default::default(),
            shadows: Default::default(),
            #[cfg(faun_window_test)]
            capture: Default::default(),
        };
        if id == 0
            || !unsafe { (result.gpu.sdl.frames_in_flight)(result.gpu.device, FRAME_LIMIT as u32) }
        {
            return Err(result.gpu.sdl.fail("configure window frame queue"));
        }
        Ok(result)
    }

    fn dispatch(&mut self, packet: &[u8]) -> Result<u64, String> {
        match packet {
            [b'e'] => Ok(self.event()),
            [b'z'] => self.pixels(),
            [b'x'] => Ok(pack_extent(self.extent)),
            [b'f', r, g, b] => self.present([*r, *g, *b], None),
            [b'm', r, g, b, p0, p1, p2, p3, m0, m1, m2, m3] => {
                let pipeline = self.slot([*p0, *p1, *p2, *p3]);
                let mesh = self.slot([*m0, *m1, *m2, *m3]);
                let Some((&pipeline, index)) =
                    pipeline.and_then(|i| self.pipelines.get(i)).zip(mesh)
                else {
                    return Ok(ERROR);
                };
                if pipeline.depth
                    || !self
                        .meshes
                        .get(index)
                        .and_then(Option::as_ref)
                        .is_some_and(|mesh| mesh.index.is_none())
                {
                    return Ok(ERROR);
                }
                self.present(
                    [*r, *g, *b],
                    Some(Draw {
                        items: vec![DrawItem {
                            pipeline,
                            mesh: index,
                            sample: None,
                            instances: None,
                        }],
                        uniform: None,
                    }),
                )
            }
            [b'd', r, g, b, p0, p1, p2, p3, data @ ..] => {
                self.draw_indexed([*r, *g, *b], [*p0, *p1, *p2, *p3], data)
            }
            [kind @ (b'D' | b'Y'), r, g, b, data @ ..] => {
                self.draw_textured([*r, *g, *b], data, *kind == b'Y')
            }
            [b'K', r, g, b, data @ ..] => self.draw_shadowed([*r, *g, *b], data),
            [b'n', a, b] => self.new_stream(u16::from_le_bytes([*a, *b])),
            [b'N', a, b, c, d, bytes @ ..] => self.append_stream([*a, *b, *c, *d], bytes),
            [b'F', a, b, c, d] => self.seal_stream([*a, *b, *c, *d]),
            [kind @ (b'g' | b'G'), a, b, c, d] => self.drop_stream([*a, *b, *c, *d], *kind == b'G'),
            [b'T', wa, wb, ha, hb, mips @ (0 | 1)] => self.new_texture(
                u16::from_le_bytes([*wa, *wb]).into(),
                u16::from_le_bytes([*ha, *hb]).into(),
                *mips != 0,
            ),
            [b'U', a, b, c, d, bytes @ ..] => self.append_texture([*a, *b, *c, *d], bytes),
            [b'S', a, b, c, d] => self.seal_texture([*a, *b, *c, *d]),
            [kind @ (b'R' | b'X'), a, b, c, d] => {
                self.retire_texture([*a, *b, *c, *d], *kind == b'X')
            }
            [b'P', u, v, min, mag, mip] => self.sampler(*u, *v, *min, *mag, *mip),
            [b'v', bytes @ ..] => self.upload_mesh(bytes, &[], false),
            [kind @ (b'j' | b'J'), lo, hi, bytes @ ..] => {
                let split = usize::from(u16::from_le_bytes([*lo, *hi]));
                match bytes.split_at_checked(split) {
                    Some((vertices, indices)) if !indices.is_empty() => {
                        self.upload_mesh(vertices, indices, *kind == b'J')
                    }
                    _ => Ok(ERROR),
                }
            }
            [kind @ (b'l' | b'L' | b'C' | b'B' | b'H' | b'A' | b'V' | b'W' | b'I'), lo, hi, shaders @ ..] =>
            {
                let len = usize::from(u16::from_le_bytes([*lo, *hi]));
                let Some((vertex, fragment)) = shaders.split_at_checked(len) else {
                    return Ok(ERROR);
                };
                self.pipeline(
                    vertex,
                    fragment,
                    *kind != b'l',
                    matches!(kind, b'C' | b'B' | b'H' | b'A' | b'V' | b'W' | b'I'),
                    matches!(kind, b'C' | b'A' | b'W'),
                    matches!(kind, b'H' | b'A'),
                    match kind {
                        b'I' => ShadowStage::Write,
                        b'V' | b'W' => ShadowStage::Read,
                        _ => ShadowStage::None,
                    },
                )
            }
            [b'r', a, b, c, d] => match self.slot([*a, *b, *c, *d]) {
                Some(index) => self.retire_mesh(index),
                None => Ok(ERROR),
            },
            [b'p'] => {
                self.gpu.poll_through(self.gpu.submitted);
                Ok(self.gpu.completed)
            }
            // A separate build-time fixture control, never part of the Faun window API.
            #[cfg(faun_window_test)]
            [b't', b'v', id, x, y] => self.sample_capture((*id).into(), (*x).into(), (*y).into()),
            #[cfg(faun_window_test)]
            [b't', b'w', 0, 0] => Ok(u64::from(self.two_live_shadows())),
            #[cfg(faun_window_test)]
            [b't', b'd', 0, 0] => Ok(self.frame_draws),
            #[cfg(faun_window_test)]
            [b't', b'm', a, b] => self.compare_captures(usize::from(*a), usize::from(*b)),
            #[cfg(faun_window_test)]
            [b't', command @ (b'c' | b'g' | b'p' | b'j'), id, 0] => {
                self.capture_control(*command, usize::from(*id))
            }
            #[cfg(faun_window_test)]
            [b't', command, a, b] => self.test_control(*command, *a, *b),
            _ => Ok(ERROR),
        }
    }

    fn slot(&self, bytes: [u8; 4]) -> Option<usize> {
        let id = u32::from_le_bytes(bytes);
        (id >> 8 == self.generation).then_some((id & 255) as usize)
    }

    fn id(&self, slot: usize) -> u64 {
        (u64::from(self.generation) << 8) | slot as u64
    }

    fn event(&self) -> u64 {
        let mut event = Event([0; 128]);
        while unsafe { (self.gpu.sdl.poll_event)(event.0.as_mut_ptr().cast()) } {
            let kind = event.get(0);
            if kind == QUIT {
                return 1;
            }
            if event.get(16) != self.id {
                continue;
            }
            match kind {
                CLOSE_REQUESTED => return 1,
                RESIZED | PIXEL_SIZE_CHANGED => return 2,
                EXPOSED | RESTORED => return 4,
                KEY_DOWN => return 3 | (u64::from(event.get(24)) << 8),
                _ => {}
            }
        }
        0
    }

    fn pixels(&self) -> Result<u64, String> {
        let (mut width, mut height) = (0, 0);
        if !unsafe { (self.gpu.sdl.window_pixels)(self.window, &mut width, &mut height) } {
            return Err(self.gpu.sdl.fail("get pixel extent"));
        }
        Ok(pack_extent((width.max(0) as u32, height.max(0) as u32)))
    }

    fn draw_indexed(
        &mut self,
        color: [u8; 3],
        pipeline: [u8; 4],
        data: &[u8],
    ) -> Result<u64, String> {
        let Some(&pipeline) = self
            .slot(pipeline)
            .and_then(|index| self.pipelines.get(index))
        else {
            return Ok(ERROR);
        };
        let Some((uniform, meshes)) = data.split_at_checked(32) else {
            return Ok(ERROR);
        };
        if !pipeline.depth
            || pipeline.textured
            || !uniform
                .chunks_exact(4)
                .all(|value| f32::from_le_bytes(value.try_into().unwrap()).is_finite())
            || meshes.is_empty()
            || meshes.len() % 4 != 0
            || meshes.len() > RESOURCE_LIMIT * 4
        {
            return Ok(ERROR);
        }
        let mut indices = Vec::with_capacity(meshes.len() / 4);
        for raw in meshes.chunks_exact(4) {
            let Some(index) = self.slot(raw.try_into().unwrap()) else {
                return Ok(ERROR);
            };
            if !self
                .meshes
                .get(index)
                .and_then(Option::as_ref)
                .is_some_and(|mesh| mesh.index.is_some() && !mesh.textured)
            {
                return Ok(ERROR);
            }
            indices.push(DrawItem {
                pipeline,
                mesh: index,
                sample: None,
                instances: None,
            });
        }
        self.present(
            color,
            Some(Draw {
                items: indices,
                uniform: Some(uniform.try_into().unwrap()),
            }),
        )
    }

    fn draw_textured(
        &mut self,
        color: [u8; 3],
        data: &[u8],
        instanced: bool,
    ) -> Result<u64, String> {
        let Some(draw) = self.textured_draw(data, instanced, ShadowStage::None) else {
            return Ok(ERROR);
        };
        self.present(color, Some(draw))
    }

    fn textured_draw(&self, data: &[u8], instanced: bool, shadow: ShadowStage) -> Option<Draw> {
        let (uniform, draws) = data.split_at_checked(32)?;
        let stride = if instanced { 44 } else { 32 };
        if draws.is_empty()
            || draws.len() % stride != 0
            || draws.len() > RESOURCE_LIMIT * stride
            || !finite_floats(uniform)
        {
            return None;
        }
        let mut items = Vec::with_capacity(draws.len() / stride);
        for entry in draws.chunks_exact(stride) {
            let [Some(pipeline), Some(mesh), Some(sampler)] =
                [0, 4, 12].map(|i| self.slot(entry[i..i + 4].try_into().unwrap()))
            else {
                return None;
            };
            let Some(texture) = self.texture_slot(entry[8..12].try_into().unwrap()) else {
                return None;
            };
            let Some(&pipeline) = self
                .pipelines
                .get(pipeline)
                .filter(|p| p.textured && p.instanced == instanced && p.shadow == shadow)
            else {
                return None;
            };
            if !self
                .meshes
                .get(mesh)
                .and_then(Option::as_ref)
                .is_some_and(|mesh| mesh.textured)
                || !matches!(
                    self.textures[texture].as_ref().map(|entry| &entry.state),
                    Some(Texture::Resident { .. })
                )
                || sampler >= self.samplers.len()
                || !finite_floats(&entry[16..32])
            {
                return None;
            }
            let instances = if instanced {
                let Some(range) = self.stream_range(
                    entry[32..36].try_into().unwrap(),
                    u32::from_le_bytes(entry[36..40].try_into().unwrap()),
                    u32::from_le_bytes(entry[40..44].try_into().unwrap()),
                ) else {
                    return None;
                };
                Some(range)
            } else {
                None
            };
            items.push(DrawItem {
                instances,
                pipeline,
                mesh,
                sample: Some(Sample {
                    texture,
                    sampler,
                    factor: entry[16..32].try_into().unwrap(),
                }),
            });
        }
        Some(Draw {
            items,
            uniform: Some(uniform.try_into().unwrap()),
        })
    }

    fn depth_target(&mut self, index: usize, extent: (u32, u32)) -> Result<Handle, String> {
        let slot = &mut self.depth[index];
        if slot.last_use > self.gpu.completed {
            return Err("depth slot still in use".into());
        }
        if slot.extent != extent || slot.handle.is_null() {
            let sdl = &self.gpu.sdl;
            let new = sdl.handle(
                unsafe {
                    (sdl.create_texture)(
                        self.gpu.device,
                        &TextureInfo {
                            kind: 0,
                            format: D32_FLOAT,
                            usage: 4, // DEPTH_STENCIL_TARGET
                            width: extent.0,
                            height: extent.1,
                            layers: 1,
                            levels: 1,
                            samples: 0,
                            props: 0,
                        },
                    )
                },
                "create frame depth buffer",
            )?;
            if !slot.handle.is_null() {
                unsafe {
                    (sdl.release_texture)(self.gpu.device, slot.handle);
                }
            }
            slot.handle = new;
            slot.extent = extent;
        }
        Ok(slot.handle)
    }

    fn acquire_target(&self, commands: Handle) -> Result<Option<(Handle, u32, u32)>, String> {
        let sdl = &self.gpu.sdl;
        let (mut texture, mut width, mut height) = (ptr::null_mut(), 0, 0);
        let acquired = unsafe {
            (sdl.acquire_swapchain)(commands, self.window, &mut texture, &mut width, &mut height)
        };
        if !acquired || texture.is_null() {
            let error = (!acquired).then(|| sdl.fail("acquire swapchain"));
            if !unsafe { (sdl.cancel_commands)(commands) } {
                return Err(sdl.fail("cancel unused frame"));
            }
            return error.map_or(Ok(None), Err);
        }
        Ok(Some((texture, width, height)))
    }

    fn present(&mut self, color: [u8; 3], draw: Option<Draw>) -> Result<u64, String> {
        self.present_with_depth(color, draw, None)
    }

    fn present_with_depth(
        &mut self,
        color: [u8; 3],
        draw: Option<Draw>,
        prepass: Option<DepthPass>,
    ) -> Result<u64, String> {
        let sdl = self.gpu.sdl.clone();
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT
            || unsafe { (sdl.window_flags)(self.window) } & HIDDEN_OR_MINIMIZED != 0
        {
            return Ok(0);
        }
        let depth_index = (self.gpu.submitted % FRAME_LIMIT) as usize;
        let shadow = prepass
            .as_ref()
            .map(|_| self.shadow_binding(depth_index))
            .transpose()?;
        let commands = self.gpu.commands()?;
        #[cfg(faun_window_test)]
        let capture = self.capture_target();
        #[cfg(not(faun_window_test))]
        let capture = None;
        let (texture, width, height) = match capture {
            Some(target) => target,
            None => match self.acquire_target(commands)? {
                Some(target) => target,
                None => return Ok(0),
            },
        };
        let [r, g, b] = color.map(|c| f32::from(c) / 255.0);
        let target = ColorTarget {
            texture,
            level: 0,
            layer: 0,
            clear: [r, g, b, 1.0],
            load: 1,
            store: 0,
            resolve: ptr::null_mut(),
            resolve_level: 0,
            resolve_layer: 0,
            flags: [0; 4],
        };
        let depth = if draw
            .as_ref()
            .is_some_and(|draw| draw.items[0].pipeline.depth)
        {
            let handle = match self.depth_target(depth_index, (width, height)) {
                Ok(handle) => handle,
                Err(error) => {
                    self.gpu.enqueue(commands)?;
                    return Err(error);
                }
            };
            Some(DepthTarget {
                texture: handle,
                clear_depth: 1.0,
                load: 1,
                store: 1,
                stencil_load: 2,
                stencil_store: 1,
                flags: [0; 4],
            })
        } else {
            None
        };
        if let Some((producer, binding)) = prepass.as_ref().zip(shadow.as_ref()) {
            if let Err(error) = self.record_depth(commands, producer, binding.texture) {
                self.gpu.enqueue(commands)?;
                return Err(error);
            }
        }
        if let Some(uniform) = draw.as_ref().and_then(|d| d.uniform.as_ref()) {
            let mut combined = [0; 64];
            let bytes = if let Some(producer) = &prepass {
                combined[..32].copy_from_slice(uniform);
                combined[32..].copy_from_slice(&producer.view);
                &combined[..]
            } else {
                &uniform[..]
            };
            unsafe {
                (sdl.vertex_uniform)(commands, 0, bytes.as_ptr().cast(), bytes.len() as u32);
            }
        }
        let depth_ptr = depth
            .as_ref()
            .map_or(ptr::null(), |d| ptr::from_ref(d).cast());
        let pass = unsafe { (sdl.begin_render)(commands, &target, 1, depth_ptr) };
        if pass.is_null() {
            let error = sdl.fail("begin window render pass");
            let serial = self.gpu.enqueue(commands)?;
            if let Some(producer) = &prepass {
                self.submitted_depth(depth_index, producer, serial);
            }
            return Err(error);
        }
        #[cfg(faun_window_test)]
        let mut draws_and_instances = (0u32, 0u32);
        if let Some(draw) = &draw {
            let mut previous = ptr::null_mut();
            for item in &draw.items {
                let mesh = self.meshes[item.mesh].as_ref().expect("preflight mesh");
                if previous != item.pipeline.handle {
                    unsafe { (sdl.bind_graphics)(pass, item.pipeline.handle) };
                    previous = item.pipeline.handle;
                }
                if let Some(sample) = &item.sample {
                    let Some(Texture::Resident { handle, .. }) = self.textures[sample.texture]
                        .as_ref()
                        .map(|entry| &entry.state)
                    else {
                        unreachable!("preflight texture");
                    };
                    let binding = SampleBinding {
                        texture: *handle,
                        sampler: self.samplers[sample.sampler],
                    };
                    unsafe {
                        (sdl.fragment_uniform)(commands, 0, sample.factor.as_ptr().cast(), 16);
                        if let Some(depth) = &shadow {
                            let bindings = [binding, *depth];
                            (sdl.bind_fragment_samples)(pass, 0, bindings.as_ptr(), 2);
                        } else {
                            (sdl.bind_fragment_samples)(pass, 0, &binding, 1);
                        }
                    }
                }
                let count = if let Some(range) = item.instances {
                    unsafe {
                        (sdl.bind_vertex_buffer)(
                            pass,
                            1,
                            &BufferBinding {
                                buffer: range.buffer,
                                offset: range.offset,
                            },
                            1,
                        );
                    }
                    range.count
                } else {
                    1
                };
                #[cfg(faun_window_test)]
                {
                    draws_and_instances.0 += 1;
                    draws_and_instances.1 += count;
                }
                unsafe {
                    (sdl.bind_vertex_buffer)(
                        pass,
                        0,
                        &BufferBinding {
                            buffer: mesh.buffer,
                            offset: 0,
                        },
                        1,
                    );
                    match mesh.index {
                        Some((buffer, index_count)) => {
                            (sdl.bind_index_buffer)(pass, &BufferBinding { buffer, offset: 0 }, 0);
                            (sdl.draw_indexed)(pass, index_count, count, 0, 0, 0);
                        }
                        None => (sdl.draw)(pass, mesh.vertices, 1, 0, 0),
                    }
                }
            }
        }
        unsafe {
            (sdl.end_render)(pass);
        }
        #[cfg(faun_window_test)]
        if let Err(error) = self.record_capture(commands) {
            // No swapchain was acquired for a test snapshot.
            unsafe { (sdl.cancel_commands)(commands) };
            return Err(error);
        }
        let serial = self.gpu.enqueue(commands)?;
        #[cfg(faun_window_test)]
        {
            self.submitted_capture(serial);
            self.frame_draws =
                u64::from(draws_and_instances.0) | (u64::from(draws_and_instances.1) << 32);
        }
        if depth.is_some() {
            self.depth[depth_index].last_use = serial;
        }
        if let Some(producer) = &prepass {
            self.submitted_depth(depth_index, producer, serial);
        }
        if let Some(draw) = draw {
            for item in draw.items {
                if let Some(range) = item.instances {
                    let stream = self.streams[range.slot]
                        .as_mut()
                        .expect("submitted instance stream");
                    if let instances::Storage::Gpu { last_use, .. } = &mut stream.state {
                        *last_use = serial;
                    }
                }
                if let Some(sample) = item.sample {
                    if let Some(Texture::Resident { last_use, .. }) = self.textures[sample.texture]
                        .as_mut()
                        .map(|entry| &mut entry.state)
                    {
                        *last_use = serial;
                    }
                }
                self.meshes[item.mesh]
                    .as_mut()
                    .expect("submitted mesh")
                    .last_use = serial;
            }
        }
        self.extent = (width, height);
        Ok(serial)
    }

    fn upload_mesh(
        &mut self,
        vertices: &[u8],
        indices: &[u8],
        textured: bool,
    ) -> Result<u64, String> {
        let stride = if textured {
            UV_VERTEX_SIZE
        } else {
            VERTEX_SIZE
        };
        let vertex_count = vertices.len() / stride;
        if self.meshes.len() == RESOURCE_LIMIT
            || self.gpu.submitted >= u64::from(u32::MAX)
            || vertices.is_empty()
            || vertices.len() % stride != 0
            || indices.is_empty() && vertex_count % 3 != 0
            || indices.len() % 6 != 0
            || !vertices
                .chunks_exact(4)
                .all(|bits| f32::from_le_bytes(bits.try_into().unwrap()).is_finite())
            || !indices.chunks_exact(2).all(|bits| {
                usize::from(u16::from_le_bytes(bits.try_into().unwrap())) < vertex_count
            })
        {
            return Ok(ERROR);
        }
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT {
            return Ok(0);
        }
        let sdl = self.gpu.sdl.clone();
        let size = vertices.len() as u32;
        let buffer = self.gpu.buffer(1, size)?; // VERTEX
        let index_size = indices.len().next_multiple_of(4) as u32;
        let mut index = None;
        let upload = (|| {
            if !indices.is_empty() {
                index = Some((self.gpu.buffer(2, index_size)?, (indices.len() / 2) as u32));
            }
            let staging = self
                .gpu
                .transfer(crate::render_abi::UPLOAD, size + index_size)?;
            let staged = (|| {
                let mapped = sdl.handle(
                    unsafe { (sdl.map)(self.gpu.device, staging, false) },
                    "map mesh upload",
                )?;
                unsafe {
                    let mapped = mapped.cast::<u8>();
                    ptr::copy_nonoverlapping(vertices.as_ptr(), mapped, vertices.len());
                    if index_size != 0 {
                        ptr::write_bytes(mapped.add(vertices.len()), 0, index_size as usize);
                        ptr::copy_nonoverlapping(
                            indices.as_ptr(),
                            mapped.add(vertices.len()),
                            indices.len(),
                        );
                    }
                    (sdl.unmap)(self.gpu.device, staging);
                }
                let commands = self.gpu.commands()?;
                unsafe {
                    let pass = (sdl.begin_copy)(commands);
                    if pass.is_null() {
                        (sdl.cancel_commands)(commands);
                        return Err(sdl.fail("begin mesh upload"));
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
                    if let Some((buffer, _)) = index {
                        (sdl.upload)(
                            pass,
                            &TransferLocation {
                                buffer: staging,
                                offset: size,
                            },
                            &Region {
                                buffer,
                                offset: 0,
                                size: index_size,
                            },
                            false,
                        );
                    }
                    (sdl.end_copy)(pass);
                }
                self.gpu.enqueue(commands)
            })();
            // SDL retains staging storage for commands that refer to it.
            unsafe {
                (sdl.release_transfer)(self.gpu.device, staging);
            }
            staged
        })();
        let serial = match upload {
            Ok(serial) => serial,
            Err(error) => {
                unsafe {
                    (sdl.release_buffer)(self.gpu.device, buffer);
                    if let Some((buffer, _)) = index {
                        (sdl.release_buffer)(self.gpu.device, buffer);
                    }
                }
                return Err(error);
            }
        };
        let id = self.id(self.meshes.len());
        self.meshes.push(Some(Mesh {
            buffer,
            vertices: vertex_count as u32,
            index,
            last_use: serial,
            textured,
        }));
        Ok(id | (serial << 32))
    }

    fn retire_mesh(&mut self, index: usize) -> Result<u64, String> {
        let Some(entry) = self.meshes.get_mut(index) else {
            return Ok(ERROR);
        };
        let Some(mesh) = entry else { return Ok(ERROR) };
        if self.gpu.completed < mesh.last_use {
            return Ok(0);
        }
        unsafe {
            (self.gpu.sdl.release_buffer)(self.gpu.device, mesh.buffer);
            if let Some((buffer, _)) = mesh.index {
                (self.gpu.sdl.release_buffer)(self.gpu.device, buffer);
            }
        }
        *entry = None;
        Ok(1)
    }

    fn pipeline(
        &mut self,
        vertex: &[u8],
        fragment: &[u8],
        depth: bool,
        textured: bool,
        cull: bool,
        instanced: bool,
        shadow: ShadowStage,
    ) -> Result<u64, String> {
        if self.pipelines.len() == RESOURCE_LIMIT || vertex.is_empty() || fragment.is_empty() {
            return Ok(ERROR);
        }
        if shadow == ShadowStage::Write && !self.shadow_supported() {
            return Err("device does not support D16 sampled depth attachments".into());
        }
        let sdl = &self.gpu.sdl;
        let vertex = self.shader(vertex, 0, u32::from(depth), 0)?;
        let material_uniforms = u32::from(textured && shadow != ShadowStage::Write);
        let samplers = if shadow == ShadowStage::Read {
            2
        } else {
            material_uniforms
        };
        let pipeline = self
            .shader(fragment, 1, material_uniforms, samplers)
            .and_then(|fragment| {
                let color = ColorDescription::with_format(unsafe {
                    (sdl.swapchain_format)(self.gpu.device, self.window)
                });
                let binding = VertexBufferDesc {
                    slot: 0,
                    pitch: if textured {
                        UV_VERTEX_SIZE
                    } else {
                        VERTEX_SIZE
                    } as u32,
                    rate: 0,
                    step: 0,
                };
                let bindings = [
                    binding,
                    VertexBufferDesc {
                        slot: 1,
                        pitch: instances::STRIDE,
                        rate: 1,
                        step: 0,
                    },
                ];
                let mut attrs = vec![
                    VertexAttribute {
                        location: 0,
                        slot: 0,
                        format: 11,
                        offset: 0,
                    },
                    VertexAttribute {
                        location: 1,
                        slot: 0,
                        format: 10,
                        offset: 12,
                    },
                ]; // FLOAT3, FLOAT2
                if instanced {
                    for i in 0..4 {
                        attrs.push(VertexAttribute {
                            location: i + 2,
                            slot: 1,
                            format: 12,
                            offset: 16 * i, // FLOAT4
                        });
                    }
                }
                let info = GraphicsInfo::triangles(vertex, fragment, &color).with_vertices(
                    &bindings[..if instanced { 2 } else { 1 }],
                    &attrs[..if textured && shadow != ShadowStage::Write {
                        attrs.len()
                    } else {
                        1
                    }],
                );
                let info = if shadow == ShadowStage::Write {
                    info.depth_only(crate::render_abi::D16_UNORM)
                } else if depth {
                    info.with_depth()
                } else {
                    info
                };
                let info = if cull { info.cull_back() } else { info };
                let result = sdl.handle(
                    unsafe { (sdl.create_graphics)(self.gpu.device, &info) },
                    "create mesh pipeline",
                );
                unsafe {
                    (sdl.release_shader)(self.gpu.device, fragment);
                }
                result
            });
        unsafe {
            (sdl.release_shader)(self.gpu.device, vertex);
        }
        let index = self.id(self.pipelines.len());
        self.pipelines.push(Pipeline {
            handle: pipeline?,
            depth,
            textured,
            instanced,
            shadow,
        });
        Ok(index)
    }

    fn shader(
        &self,
        bytes: &[u8],
        stage: i32,
        uniforms: u32,
        samplers: u32,
    ) -> Result<Handle, String> {
        #[cfg(target_os = "linux")]
        let words = crate::spirv_words(bytes)?;
        #[cfg(target_os = "linux")]
        let (code, code_size, entrypoint, format) =
            (words.as_ptr().cast(), bytes.len(), c"main", sdl::SPIRV);
        #[cfg(target_os = "macos")]
        let (code, code_size, entrypoint, format) =
            (bytes.as_ptr(), bytes.len(), c"main0", sdl::MSL);
        let info = ShaderInfo {
            code_size,
            code,
            entrypoint: entrypoint.as_ptr(),
            format,
            stage,
            samplers,
            storage_textures: 0,
            storage_buffers: 0,
            uniforms,
            props: 0,
        };
        let sdl = &self.gpu.sdl;
        sdl.handle(
            unsafe { (sdl.create_shader)(self.gpu.device, &info) },
            "create mesh shader",
        )
    }

    #[cfg(faun_window_test)]
    fn test_control(&self, command: u8, a: u8, b: u8) -> Result<u64, String> {
        let sdl = &self.gpu.sdl;
        let ok = match command {
            b'r' => unsafe {
                (sdl.window_resize)(self.window, i32::from(a) * 4, i32::from(b) * 4)
                    && (sdl.window_sync)(self.window)
            },
            b'h' => unsafe { (sdl.window_hide)(self.window) },
            b's' => unsafe { (sdl.window_show)(self.window) && (sdl.window_sync)(self.window) },
            b'k' => {
                let mut event = Event([0; 128]);
                event.put(0, KEY_DOWN);
                event.put(16, self.id);
                event.put(24, u32::from(a));
                event.0[36] = 1;
                unsafe { (sdl.push_event)(event.0.as_mut_ptr().cast()) }
            }
            _ => false,
        };
        if ok {
            Ok(1)
        } else {
            Err(sdl.fail("window test control"))
        }
    }
}

impl Drop for Window {
    fn drop(&mut self) {
        let sdl = &self.gpu.sdl;
        unsafe {
            if self.gpu.completed != self.gpu.submitted {
                (sdl.idle)(self.gpu.device);
            }
            #[cfg(faun_window_test)]
            self.release_captures();
            for mesh in self.meshes.iter().flatten() {
                (sdl.release_buffer)(self.gpu.device, mesh.buffer);
                if let Some((buffer, _)) = mesh.index {
                    (sdl.release_buffer)(self.gpu.device, buffer);
                }
            }
            for pipeline in &self.pipelines {
                (sdl.release_graphics)(self.gpu.device, pipeline.handle);
            }
            for texture in self.textures.iter().flatten() {
                if let Texture::Resident { handle, .. } = &texture.state {
                    (sdl.release_texture)(self.gpu.device, *handle);
                }
            }
            for stream in self.streams.iter().flatten() {
                if let instances::Storage::Gpu { buffer, .. } = stream.state {
                    (sdl.release_buffer)(self.gpu.device, buffer);
                }
            }
            for &sampler in &self.samplers {
                (sdl.release_sampler)(self.gpu.device, sampler);
            }
            for depth in &self.depth {
                if !depth.handle.is_null() {
                    (sdl.release_texture)(self.gpu.device, depth.handle);
                }
            }
            self.shadows.release(&self.gpu);
            (sdl.window_release)(self.gpu.device, self.window);
            (sdl.destroy_window)(self.window);
        }
    }
}

fn pack_extent((width, height): (u32, u32)) -> u64 {
    u64::from(width) | (u64::from(height) << 32)
}

fn finite_floats(bytes: &[u8]) -> bool {
    bytes
        .chunks_exact(4)
        .all(|value| f32::from_le_bytes(value.try_into().unwrap()).is_finite())
}
