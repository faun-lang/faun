//! Exercise the terrain controller on the same device, queue and pass executor as picking.
use crate::graph::Pass;
use crate::render_abi as abi;
use crate::sdl::{self, Handle, Sdl};
use crate::{word, Controller, Gpu, Issue, Stamp, ANSWER_BYTES};
use std::path::Path;
use std::ptr;
use std::rc::Rc;
use std::io::Read;

const WIDTH: u32 = 640;
const HEIGHT: u32 = 384;
const TILES: u32 = 1024;
pub(crate) const CHUNK: usize = TILES as usize * 4;
const PIXELS: u32 = WIDTH * HEIGHT * 4;
pub(crate) const QUEUE: u64 = 8;
pub(crate) const CHUNKS: u8 = 8;
const CLEAR: [f32; 4] = [0.035, 0.047, 0.065, 1.0];

#[derive(Default)]
pub(crate) struct Slot {
    pub(crate) chunk: Option<u8>,
    pub(crate) last: u64,
}

pub(crate) struct Frame {
    pub(crate) left: u8,
    pub(crate) right: u8,
    pub(crate) offset: u8,
    pub(crate) retire: u8,
    pub(crate) upload: Option<(usize, u8)>,
    pub(crate) draw: u8,
}

pub(crate) struct Pick {
    pub(crate) slot: usize,
    pub(crate) chunk: u8,
    pub(crate) tile: u32,
    pub(crate) stamp: Stamp,
    pub(crate) graph: Vec<Pass>,
}

#[derive(Default)]
pub(crate) struct Counts {
    pub(crate) copies: u32,
    pub(crate) bindings: u32,
    pub(crate) gates: u32,
}

pub(crate) struct Terrain {
    pub(crate) gpu: Gpu,
    pub(crate) slots: [Slot; 2],
    upload: Handle,
    pub(crate) upload_use: u64,
    color: Handle,
    pipeline: Handle,
    pub(crate) captures: [Handle; 3],
    pub(crate) stats: Counts,
}

impl Terrain {
    pub(crate) fn new(sdl: Rc<Sdl>, dir: &Path) -> Result<Self, String> {
        let gpu = Gpu::open(sdl.clone())?;
        let mut terrain = Self {
            gpu,
            slots: Default::default(),
            upload: ptr::null_mut(),
            upload_use: 0,
            color: ptr::null_mut(),
            pipeline: ptr::null_mut(),
            captures: [ptr::null_mut(); 3],
            stats: Counts::default(),
        };
        for slot in 1..=2 {
            terrain.gpu.install_buffer(
                slot,
                abi::GRAPHICS_READ | sdl::COMPUTE_READ,
                CHUNK as u32,
            )?;
        }
        terrain
            .gpu
            .install_buffer(3, sdl::COMPUTE_WRITE, ANSWER_BYTES)?;
        #[cfg(not(all(target_os = "macos", faun_native_terrain)))]
        terrain.gpu.register(
            3,
            &dir.join("terrain.comp.spv"),
            1,
            [1, CHUNK as u32, ANSWER_BYTES],
        )?;
        #[cfg(all(target_os = "macos", faun_native_terrain))]
        terrain.gpu.register_shader(
            3,
            crate::Shader::Msl(include_bytes!("../terrain/terrain.comp.msl")),
            1,
            [1, CHUNK as u32, ANSWER_BYTES],
        )?;
        terrain.gpu.staging = terrain.gpu.transfer(sdl::DOWNLOAD, ANSWER_BYTES)?;
        terrain.upload = terrain.gpu.transfer(abi::UPLOAD, CHUNK as u32)?;
        terrain.color = sdl.handle(
            unsafe {
                (sdl.create_texture)(
                    terrain.gpu.device,
                    &abi::TextureInfo {
                        kind: 0,
                        format: abi::RGBA8,
                        usage: 3,
                        width: WIDTH,
                        height: HEIGHT,
                        layers: 1,
                        levels: 1,
                        samples: 0,
                        props: 0,
                    },
                )
            },
            "create terrain color target",
        )?;
        terrain.pipeline = graphics(&terrain.gpu, dir)?;
        for capture in &mut terrain.captures {
            *capture = terrain.gpu.transfer(sdl::DOWNLOAD, PIXELS)?;
        }
        Ok(terrain)
    }

    pub(crate) fn full(&self) -> bool {
        self.gpu.submitted - self.gpu.completed >= QUEUE
    }

    fn wait(&mut self, serial: u64) -> Result<(), String> {
        self.stats.gates += 1;
        self.gpu.wait_test(serial)
    }

    fn frame(&self, controller: &mut Controller) -> Result<Frame, String> {
        let [a, b, reusable, free] = self.feedback();
        controller.send(&[b'g', a, b, reusable, free])?;
        Self::decode_frame(controller)
    }

    pub(crate) fn feedback(&self) -> [u8; 4] {
        let a = self.slots[0].chunk.unwrap_or(255);
        let b = self.slots[1].chunk.unwrap_or(255);
        let reusable = u8::from(self.slots[0].last <= self.gpu.completed)
            | u8::from(self.slots[1].last <= self.gpu.completed) << 1;
        let free = !self.full() && self.upload_use <= self.gpu.completed;
        [a, b, reusable, u8::from(free)]
    }

    pub(crate) fn decode_frame(reader: &mut impl Read) -> Result<Frame, String> {
        let mut head = [0; 6];
        reader.read_exact(&mut head).map_err(|e| e.to_string())?;
        let [left, right, offset, retire, slot, chunk] = head;
        if right >= CHUNKS
            || usize::from(right) != usize::from(left) + 1
            || offset >= 16
            || retire > 3
        {
            return Err("invalid terrain frame header".into());
        }
        let plan = crate::graph::decode(reader)?;
        let (upload, draw) = match plan.as_slice() {
            [Pass::Draw { access }] if slot == 255 && chunk == 255 => (None, *access),
            [Pass::Upload { output }, Pass::Draw { access }]
                if slot < 2
                    && chunk < CHUNKS
                    && *output == slot + 1
                    && *access & (1 << output) != 0 =>
            {
                (Some((usize::from(slot), chunk)), *access)
            }
            _ => return Err("terrain plan must be a draw with at most one matching upload".into()),
        };
        if draw & !6 != 0 {
            return Err("draw names a nonterrain buffer".into());
        }
        Ok(Frame {
            left,
            right,
            offset,
            retire,
            upload,
            draw,
        })
    }

    pub(crate) fn can_apply(&self, frame: &Frame, render: bool) -> bool {
        let mut prospective = self.slots.each_ref().map(|slot| slot.chunk);
        for (i, chunk) in prospective.iter_mut().enumerate() {
            if frame.retire & (1 << i) != 0 {
                *chunk = None;
            }
        }
        let needed = u64::from(frame.upload.is_some()) + u64::from(render);
        if self.gpu.submitted - self.gpu.completed + needed > QUEUE {
            return false;
        }
        if let Some((slot, chunk)) = frame.upload {
            if prospective[slot].is_some()
                || self.upload_use > self.gpu.completed
                || self.slots[slot].last > self.gpu.completed
            {
                return false;
            }
            prospective[slot] = Some(chunk);
        }
        !render
            || (0..2).all(|i| {
                frame.draw & (2 << i) == 0
                    || prospective[i]
                        .is_some_and(|chunk| chunk == frame.left || chunk == frame.right)
            })
    }

    pub(crate) fn apply(&mut self, frame: &Frame, chunks: &[u8]) -> Result<(), String> {
        if !self.can_apply(frame, false) {
            return Err("upload would overwrite resident or in-flight storage".into());
        }
        if let Some((slot, chunk)) = frame.upload {
            self.submit_upload(slot, chunk, chunks)?;
        }
        for (i, slot) in self.slots.iter_mut().enumerate() {
            if frame.retire & (1 << i) != 0 && !frame.upload.is_some_and(|(target, _)| target == i)
            {
                slot.chunk = None;
            }
        }
        Ok(())
    }

    fn upload(&mut self, slot: usize, chunk: u8, chunks: &[u8]) -> Result<(), String> {
        if self.full()
            || self.upload_use > self.gpu.completed
            || self.slots[slot].last > self.gpu.completed
            || self.slots[slot].chunk.is_some()
        {
            return Err("upload would overwrite resident or in-flight storage".into());
        }
        self.submit_upload(slot, chunk, chunks)
    }

    fn submit_upload(&mut self, slot: usize, chunk: u8, chunks: &[u8]) -> Result<(), String> {
        let sdl = &self.gpu.sdl;
        let data = sdl.handle(
            unsafe { (sdl.map)(self.gpu.device, self.upload, false) },
            "map upload",
        )?;
        let bytes = &chunks[usize::from(chunk) * CHUNK..(usize::from(chunk) + 1) * CHUNK];
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), data.cast::<u8>(), CHUNK);
            (sdl.unmap)(self.gpu.device, self.upload);
        }
        let commands = self.gpu.commands()?;
        unsafe {
            let copy = (sdl.begin_copy)(commands);
            (sdl.upload)(
                copy,
                &sdl::TransferLocation {
                    buffer: self.upload,
                    offset: 0,
                },
                &sdl::Region {
                    buffer: self.gpu.buffers[slot + 1],
                    offset: 0,
                    size: CHUNK as u32,
                },
                false,
            );
            (sdl.end_copy)(copy);
        }
        let serial = self.gpu.enqueue(commands)?;
        self.gpu.initialized[slot + 1] = CHUNK as u32;
        self.slots[slot] = Slot {
            chunk: Some(chunk),
            last: serial,
        };
        self.upload_use = serial;
        self.stats.copies += 1;
        Ok(())
    }

    pub(crate) fn render(
        &mut self,
        frame: &Frame,
        capture: usize,
        repeats: u32,
    ) -> Result<u64, String> {
        if self.full() {
            return Err("render queue unexpectedly full".into());
        }
        let mut panes = [None; 2];
        for (i, slot) in self.slots.iter().enumerate() {
            if frame.draw & (2 << i) == 0 {
                continue;
            }
            match slot.chunk {
                Some(chunk) if chunk == frame.left => panes[0] = Some((i, chunk)),
                Some(chunk) if chunk == frame.right => panes[1] = Some((i, chunk)),
                _ => return Err("draw names an unmapped slot".into()),
            }
        }
        let sdl = &self.gpu.sdl;
        let commands = self.gpu.commands()?;
        unsafe {
            let pass = (sdl.begin_render)(
                commands,
                &abi::ColorTarget {
                    texture: self.color,
                    level: 0,
                    layer: 0,
                    clear: CLEAR,
                    load: 1,
                    store: 0,
                    resolve: ptr::null_mut(),
                    resolve_level: 0,
                    resolve_layer: 0,
                    flags: [0; 4],
                },
                1,
                ptr::null(),
            );
            (sdl.bind_graphics)(pass, self.pipeline);
            for (pane, drawn) in panes.into_iter().enumerate() {
                let Some((slot, chunk)) = drawn else { continue };
                let uniform = [
                    (pane as f32).to_bits(),
                    (f32::from(frame.offset) / 16.0).to_bits(),
                    chunk.into(),
                    0,
                ];
                (sdl.vertex_uniform)(commands, 0, uniform.as_ptr().cast(), 16);
                (sdl.bind_vertex_reads)(pass, 0, &self.gpu.buffers[slot + 1], 1);
                for _ in 0..repeats {
                    (sdl.draw)(pass, 6, TILES, 0, 0);
                }
                self.stats.bindings += 1;
            }
            (sdl.end_render)(pass);
            let copy = (sdl.begin_copy)(commands);
            (sdl.download_texture)(
                copy,
                &abi::TextureRegion {
                    texture: self.color,
                    level: 0,
                    layer: 0,
                    x: 0,
                    y: 0,
                    z: 0,
                    width: WIDTH,
                    height: HEIGHT,
                    depth: 1,
                },
                &abi::TextureTransfer {
                    transfer: self.captures[capture],
                    offset: 0,
                    pixels_per_row: 0,
                    rows_per_layer: 0,
                },
            );
            (sdl.end_copy)(copy);
        }
        let serial = self.gpu.enqueue(commands)?;
        self.stats.copies += 1;
        for (slot, _) in panes.into_iter().flatten() {
            self.slots[slot].last = serial;
        }
        Ok(serial)
    }

    fn pick(&self, controller: &mut Controller, x: u8, ticket: u8) -> Result<Option<Pick>, String> {
        let a = self.slots[0].chunk.unwrap_or(255);
        let b = self.slots[1].chunk.unwrap_or(255);
        controller.send(&[
            b'p',
            x,
            5,
            a,
            b,
            u8::from(self.gpu.pending.is_none() && !self.full()),
            ticket,
        ])?;
        self.decode_pick(controller, ticket)
    }

    pub(crate) fn decode_pick(
        &self,
        reader: &mut impl Read,
        ticket: u8,
    ) -> Result<Option<Pick>, String> {
        let mut status = [0; 1];
        reader.read_exact(&mut status).map_err(|e| e.to_string())?;
        if status[0] == 0 {
            return Ok(None);
        }
        let mut head = [0; 9];
        reader.read_exact(&mut head).map_err(|e| e.to_string())?;
        let [slot, chunk, lo, hi, a, b, c, d, returned] = head;
        let revision = u32::from_le_bytes([a, b, c, d]);
        let tile = u32::from(u16::from_le_bytes([lo, hi]));
        let graph = crate::graph::decode(reader)?;
        let [Pass::Compute {
            ordered_inputs,
            output: 3,
            ..
        }, Pass::Download { input: 3 }] = graph.as_slice()
        else {
            return Err("invalid terrain pick graph".into());
        };
        if status[0] != 1
            || slot >= 2
            || chunk >= CHUNKS
            || tile >= TILES
            || returned != ticket
            || ordered_inputs.as_slice() != [slot + 1]
            || self.slots[usize::from(slot)].chunk != Some(chunk)
        {
            return Err("pick names an invalid terrain cell or binding".into());
        }
        Ok(Some(Pick {
            slot: slot.into(),
            chunk,
            tile,
            stamp: Stamp {
                scene: revision,
                ticket: ticket.into(),
            },
            graph,
        }))
    }

    pub(crate) fn issue(&mut self, pick: &Pick) -> Result<u64, String> {
        let constants = [
            pick.tile,
            pick.chunk.into(),
            pick.stamp.scene,
            pick.stamp.ticket,
        ];
        if !matches!(
            self.gpu.run_readback(pick.stamp, constants, &pick.graph)?,
            Issue::Submitted
        ) {
            return Err("ready terrain pick was not submitted".into());
        }
        let serial = self.gpu.submitted;
        self.slots[pick.slot].last = serial;
        self.stats.bindings += 1;
        self.stats.copies += 1;
        Ok(serial)
    }

    fn complete(
        &mut self,
        controller: &mut Controller,
        pick: &Pick,
        serial: u64,
        chunks: &[u8],
        accepted: bool,
    ) -> Result<u32, String> {
        let (scene, height) = self.answer(pick, serial, chunks)?;
        let [a, b, c, d] = scene.to_le_bytes();
        controller.send(&[b'd', a, b, c, d, height as u8])?;
        let mut bytes = [0; 2];
        controller.receive(&mut bytes)?;
        if bytes != [u8::from(accepted), if accepted { height as u8 } else { 0 }] {
            return Err("unexpected Faun selection decision".into());
        }
        Ok(height)
    }

    pub(crate) fn answer(
        &mut self,
        pick: &Pick,
        serial: u64,
        chunks: &[u8],
    ) -> Result<(u32, u32), String> {
        let bytes = self.gpu.take_readback(serial)?;
        let [chunk, scene, ticket, height] = [
            word(&bytes, 0),
            word(&bytes, 4),
            word(&bytes, 8),
            word(&bytes, 12),
        ];
        let expected = chunks[(usize::from(pick.chunk) * TILES as usize + pick.tile as usize) * 4];
        if chunk != u32::from(pick.chunk)
            || scene != pick.stamp.scene
            || ticket != pick.stamp.ticket
            || height != u32::from(expected)
        {
            return Err("pick readback did not retain its original chunk data".into());
        }
        Ok((scene, height))
    }
}

impl Drop for Terrain {
    fn drop(&mut self) {
        let sdl = &self.gpu.sdl;
        unsafe {
            // SDL defers release of referenced resources; Gpu drains the device at teardown.
            for buffer in self.captures.into_iter().chain([self.upload]) {
                if !buffer.is_null() {
                    (sdl.release_transfer)(self.gpu.device, buffer);
                }
            }
            if !self.pipeline.is_null() {
                (sdl.release_graphics)(self.gpu.device, self.pipeline);
            }
            if !self.color.is_null() {
                (sdl.release_texture)(self.gpu.device, self.color);
            }
        }
    }
}

fn shader(gpu: &Gpu, path: &Path, vertex: bool) -> Result<Handle, String> {
    #[cfg(not(all(target_os = "macos", faun_native_terrain)))]
    let shader = crate::shader_words(path)?;
    #[cfg(not(all(target_os = "macos", faun_native_terrain)))]
    let (code, code_size, entrypoint, format) = (
        shader.as_ptr().cast(),
        shader.len() * 4,
        c"main",
        sdl::SPIRV,
    );
    #[cfg(all(target_os = "macos", faun_native_terrain))]
    let shader = std::fs::read(path.with_extension("msl")).map_err(|e| e.to_string())?;
    #[cfg(all(target_os = "macos", faun_native_terrain))]
    let (code, code_size, entrypoint, format) = (shader.as_ptr(), shader.len(), c"main0", sdl::MSL);
    let sdl = &gpu.sdl;
    let info = abi::ShaderInfo {
        code_size,
        code,
        entrypoint: entrypoint.as_ptr(),
        format,
        stage: i32::from(!vertex),
        samplers: 0,
        storage_textures: 0,
        storage_buffers: u32::from(vertex),
        uniforms: u32::from(vertex),
        props: 0,
    };
    sdl.handle(
        unsafe { (sdl.create_shader)(gpu.device, &info) },
        "create render shader",
    )
}

fn graphics(gpu: &Gpu, dir: &Path) -> Result<Handle, String> {
    let sdl = &gpu.sdl;
    let vertex = shader(gpu, &dir.join("terrain.vert.spv"), true)?;
    let result = shader(gpu, &dir.join("terrain.frag.spv"), false).and_then(|fragment| {
        let color = abi::ColorDescription::rgba();
        let info = abi::GraphicsInfo::triangles(vertex, fragment, &color);
        let pipeline = unsafe { (sdl.create_graphics)(gpu.device, &info) };
        unsafe { (sdl.release_shader)(gpu.device, fragment) };
        sdl.handle(pipeline, "create terrain pipeline")
    });
    unsafe { (sdl.release_shader)(gpu.device, vertex) };
    result
}

pub(crate) fn image(
    gpu: &Gpu,
    capture: Handle,
    chunks: &[u8],
    pair: [Option<u8>; 2],
) -> Result<u64, String> {
    let mut bytes = vec![0; PIXELS as usize];
    gpu.read_bytes(capture, &mut bytes)?;
    let colors = [[0.16, 0.78, 0.35], [0.95, 0.62, 0.18], [0.2, 0.56, 0.95]];
    for y in 0..32 {
        for x in 0..32 {
            let px = x * WIDTH as usize / 32 + WIDTH as usize / 64;
            let py = y * HEIGHT as usize / 32 + HEIGHT as usize / 64;
            let offset = (py * WIDTH as usize + px) * 4;
            let expected = match pair[x / 16] {
                Some(chunk) => {
                    let tile = (usize::from(chunk) * TILES as usize + y * 32 + (x + 16) % 32) * 4;
                    let h = bytes_per_height(chunks[tile]);
                    colors[usize::from(chunk) % 3].map(|c| c * h)
                }
                None => [CLEAR[0], CLEAR[1], CLEAR[2]],
            };
            for channel in 0..3 {
                if (f32::from(bytes[offset + channel]) - 255.0 * expected[channel]).abs() > 1.5 {
                    return Err(format!("incorrect terrain color at tile {x},{y}"));
                }
            }
        }
    }
    Ok(bytes
        .into_iter()
        .fold(14695981039346656037u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(1099511628211)
        }))
}

fn bytes_per_height(height: u8) -> f32 {
    let shade = 0.42 + f32::from(height) / 510.0;
    if height % 44 < 4 {
        shade * 0.7
    } else {
        shade
    }
}

pub fn verify(sdl: Rc<Sdl>, dir: &Path, controller: &mut Controller) -> Result<(), String> {
    let mut seed = vec![0; 4 + CHUNK * usize::from(CHUNKS)];
    controller.receive(&mut seed)?;
    if &seed[..4] != b"NGT1" {
        return Err("invalid Faun terrain seed".into());
    }
    let chunks = &seed[4..];
    let mut terrain = Terrain::new(sdl.clone(), dir)?;
    let first = terrain.frame(controller)?;
    terrain.apply(&first, chunks)?;
    if terrain.frame(controller)?.upload.is_some() {
        return Err("Faun did not defer an upload while staging was busy".into());
    }
    terrain.wait(terrain.gpu.submitted)?;
    let old = terrain.frame(controller)?;
    terrain.apply(&old, chunks)?;
    let old_draw = terrain.render(&old, 0, 97)?;
    let before = terrain
        .pick(controller, 4, 7)?
        .ok_or("old pick was not admitted")?;
    let old_pick = terrain.issue(&before)?;

    if terrain.pick(controller, 4, 8)?.is_some() {
        return Err("Faun did not skip the occupied readback".into());
    }
    controller.send(b"R")?;
    let mut moved = [0; 4];
    controller.receive(&mut moved)?;
    if moved != [b'F', 1, 2, 8] {
        return Err("unexpected camera move".into());
    }
    terrain.wait(terrain.upload_use)?;
    let partial = terrain.frame(controller)?;
    if partial.upload.is_some() || partial.retire != 1 || partial.draw != 4 {
        return Err("Faun did not plan partial terrain while the pick held the old slot".into());
    }
    terrain.apply(&partial, chunks)?;
    let partial_draw = terrain.render(&partial, 1, 1)?;
    let gpu = &terrain.gpu;
    let fence = gpu.fences[(old_pick - gpu.completed - 1) as usize];
    let pending = !unsafe { (sdl.ready)(gpu.device, fence) };
    terrain.wait(old_draw)?;
    if terrain.frame(controller)?.upload.is_some()
        || terrain.slots[0].last != old_pick
        || terrain.upload(0, 2, chunks).is_ok()
    {
        return Err("old draw incorrectly released the slot still used by the query".into());
    }

    terrain.wait(old_pick)?;
    let settled = terrain.frame(controller)?;
    if settled.upload != Some((0, 2)) {
        return Err("Faun did not reuse the released terrain slot".into());
    }
    terrain.apply(&settled, chunks)?;
    let new_draw = terrain.render(&settled, 2, 1)?;
    terrain.wait(terrain.upload_use)?;
    let stale = terrain.complete(controller, &before, old_pick, chunks, false)?;

    let after = terrain
        .pick(controller, 20, 9)?
        .ok_or("current pick was not admitted")?;
    let new_pick = terrain.issue(&after)?;
    terrain.wait(new_pick)?;
    let current = terrain.complete(controller, &after, new_pick, chunks, true)?;
    if !(old_draw < partial_draw && partial_draw < new_draw && new_draw < new_pick) {
        return Err("terrain submissions were not ordered".into());
    }

    let signature = [
        image(
            &terrain.gpu,
            terrain.captures[0],
            chunks,
            [Some(0), Some(1)],
        )?,
        image(&terrain.gpu, terrain.captures[1], chunks, [Some(1), None])?,
        image(
            &terrain.gpu,
            terrain.captures[2],
            chunks,
            [Some(1), Some(2)],
        )?,
    ];
    println!(
        "old pick fence {} after partial frame submitted",
        if pending { "pending" } else { "signaled" }
    );
    println!("selection: stale chunk 0 height {stale} ignored, current chunk 2 height {current} accepted");
    println!(
        "work: {} submissions, {} copies, {} input buffer bindings, {} scripted fence gates, 0 device-wide waits",
        terrain.gpu.submitted, terrain.stats.copies, terrain.stats.bindings, terrain.stats.gates,
    );
    println!(
        "image signatures: {:016x} {:016x} {:016x}",
        signature[0], signature[1], signature[2]
    );
    println!("3,072 tile-center samples match");
    Ok(())
}
