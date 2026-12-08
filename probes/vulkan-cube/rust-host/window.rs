//! Same-thread SDL window lifecycle and a bounded, nonblocking frame queue.
use crate::{render_abi::ColorTarget, Gpu, Sdl};
use crate::sdl::{self, Handle, TransferLocation, Region};
use crate::render_abi::{
    BufferBinding, ColorDescription, GraphicsInfo, ShaderInfo, VertexAttribute, VertexBufferDesc,
};
use std::{
    cell::{Cell, RefCell},
    ptr,
    rc::Rc,
};

const FRAME_LIMIT: u64 = 2;
const RESOURCE_LIMIT: usize = 16; // bounded spike, handles are never reused
const VERTEX_SIZE: usize = 12; // three little-endian F32 components

const ERROR: u64 = u64::MAX;
const HIDDEN_OR_MINIMIZED: u64 = 0x08 | 0x40;
const WINDOW_FLAGS: u64 = 0x20 | 0x2000; // resizable, high pixel density
const QUIT: u32 = 0x100;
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
    last_use: u64,
}

struct Window {
    gpu: Gpu,
    window: Handle,
    id: u32,
    generation: u32,
    extent: (u32, u32),
    meshes: Vec<Option<Mesh>>,
    pipelines: Vec<Handle>,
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
                if self.meshes.get(index).and_then(Option::as_ref).is_none() {
                    return Ok(ERROR);
                }
                self.present([*r, *g, *b], Some((pipeline, index)))
            }
            [b'v', bytes @ ..] => self.upload_mesh(bytes),
            [b'l', lo, hi, shaders @ ..] => {
                let len = usize::from(u16::from_le_bytes([*lo, *hi]));
                let Some((vertex, fragment)) = shaders.split_at_checked(len) else {
                    return Ok(ERROR);
                };
                self.pipeline(vertex, fragment)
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

    fn present(&mut self, color: [u8; 3], draw: Option<(Handle, usize)>) -> Result<u64, String> {
        let sdl = &self.gpu.sdl;
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT
            || unsafe { (sdl.window_flags)(self.window) } & HIDDEN_OR_MINIMIZED != 0
        {
            return Ok(0);
        }
        let commands = self.gpu.commands()?;
        let (mut texture, mut width, mut height) = (ptr::null_mut(), 0, 0);
        let acquired = unsafe {
            (sdl.acquire_swapchain)(commands, self.window, &mut texture, &mut width, &mut height)
        };
        if !acquired || texture.is_null() {
            let error = (!acquired).then(|| sdl.fail("acquire swapchain"));
            if !unsafe { (sdl.cancel_commands)(commands) } {
                return Err(sdl.fail("cancel unused frame"));
            }
            return error.map_or(Ok(0), Err);
        }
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
        let pass = unsafe { (sdl.begin_render)(commands, &target, 1, ptr::null()) };
        if pass.is_null() {
            let error = sdl.fail("begin window render pass");
            // Acquiring a swapchain texture commits us to submitting the buffer.
            self.gpu.enqueue(commands)?;
            return Err(error);
        }
        if let Some((pipeline, index)) = draw {
            let mesh = self.meshes[index].as_ref().expect("preflight mesh");
            unsafe {
                (sdl.bind_graphics)(pass, pipeline);
                (sdl.bind_vertex_buffer)(
                    pass,
                    0,
                    &BufferBinding {
                        buffer: mesh.buffer,
                        offset: 0,
                    },
                    1,
                );
                (sdl.draw)(pass, mesh.vertices, 1, 0, 0);
            }
        }
        unsafe {
            (sdl.end_render)(pass);
        }
        let serial = self.gpu.enqueue(commands)?;
        if let Some((_, index)) = draw {
            self.meshes[index]
                .as_mut()
                .expect("submitted mesh")
                .last_use = serial;
        }
        self.extent = (width, height);
        Ok(serial)
    }

    fn upload_mesh(&mut self, bytes: &[u8]) -> Result<u64, String> {
        if self.meshes.len() == RESOURCE_LIMIT
            || self.gpu.submitted >= u64::from(u32::MAX)
            || bytes.is_empty()
            || bytes.len() % (3 * VERTEX_SIZE) != 0
            || !bytes
                .chunks_exact(4)
                .all(|bits| f32::from_le_bytes(bits.try_into().unwrap()).is_finite())
        {
            return Ok(ERROR);
        }
        if self.gpu.submitted - self.gpu.completed >= FRAME_LIMIT {
            return Ok(0);
        }
        let size = bytes.len() as u32; // bounded by ingress
        let sdl = self.gpu.sdl.clone();
        let buffer = self.gpu.buffer(1, size)?; // SDL_GPU_BUFFERUSAGE_VERTEX
        let upload = (|| {
            let staging = self.gpu.transfer(crate::render_abi::UPLOAD, size)?;
            let staged = (|| {
                let mapped = sdl.handle(
                    unsafe { (sdl.map)(self.gpu.device, staging, false) },
                    "map vertex upload",
                )?;
                unsafe {
                    ptr::copy_nonoverlapping(bytes.as_ptr(), mapped.cast(), bytes.len());
                    (sdl.unmap)(self.gpu.device, staging);
                }
                let commands = self.gpu.commands()?;
                unsafe {
                    let pass = (sdl.begin_copy)(commands);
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
            // SDL retains staging storage for commands that refer to it.
            unsafe {
                (self.gpu.sdl.release_transfer)(self.gpu.device, staging);
            }
            staged
        })();
        let serial = match upload {
            Ok(serial) => serial,
            Err(error) => {
                unsafe {
                    (self.gpu.sdl.release_buffer)(self.gpu.device, buffer);
                }
                return Err(error);
            }
        };
        let id = self.id(self.meshes.len());
        self.meshes.push(Some(Mesh {
            buffer,
            vertices: size / VERTEX_SIZE as u32,
            last_use: serial,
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
        }
        *entry = None;
        Ok(1)
    }

    fn pipeline(&mut self, vertex: &[u8], fragment: &[u8]) -> Result<u64, String> {
        if self.pipelines.len() == RESOURCE_LIMIT || vertex.is_empty() || fragment.is_empty() {
            return Ok(ERROR);
        }
        let sdl = &self.gpu.sdl;
        let vertex = self.shader(vertex, 0)?;
        let pipeline = self.shader(fragment, 1).and_then(|fragment| {
            let color = ColorDescription::with_format(unsafe {
                (sdl.swapchain_format)(self.gpu.device, self.window)
            });
            let binding = VertexBufferDesc {
                slot: 0,
                pitch: VERTEX_SIZE as u32,
                rate: 0,
                step: 0,
            };
            let attr = VertexAttribute {
                location: 0,
                slot: 0,
                format: 11,
                offset: 0,
            }; // FLOAT3
            let info =
                GraphicsInfo::triangles(vertex, fragment, &color).with_vertices(&binding, &attr);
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
        self.pipelines.push(pipeline?);
        Ok(index)
    }

    fn shader(&self, bytes: &[u8], stage: i32) -> Result<Handle, String> {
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
            samplers: 0,
            storage_textures: 0,
            storage_buffers: 0,
            uniforms: 0,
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
            for mesh in self.meshes.iter().flatten() {
                (sdl.release_buffer)(self.gpu.device, mesh.buffer);
            }
            for &pipeline in &self.pipelines {
                (sdl.release_graphics)(self.gpu.device, pipeline);
            }
            (sdl.window_release)(self.gpu.device, self.window);
            (sdl.destroy_window)(self.window);
        }
    }
}

fn pack_extent((width, height): (u32, u32)) -> u64 {
    u64::from(width) | (u64::from(height) << 32)
}
