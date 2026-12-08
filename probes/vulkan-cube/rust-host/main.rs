mod graph;
#[cfg(faun_native_import)]
mod native;
#[cfg(faun_native_terrain)]
mod native_terrain;
mod render_abi;
mod sdl;
mod terrain;
#[cfg(faun_native_window)]
mod window;

use graph::Pass;

use sdl::{Handle, Sdl};
use std::collections::VecDeque;
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::ptr;
use std::rc::Rc;
use std::thread;
use std::time::{Duration, Instant};

const OBJECTS: u32 = 64;
const ANSWER_BYTES: u32 = 16;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Stamp {
    scene: u32,
    ticket: u32,
}

#[derive(Copy, Clone)]
struct Plan {
    stamp: Stamp,
    selected: u32,
}

#[derive(Copy, Clone)]
struct Point {
    x: u8,
    y: u8,
}

struct Answer {
    stamp: Stamp,
    hit: u32,
    visited: u32,
}

struct Pending {
    stamp: Stamp,
    serial: u64,
}

enum Issue {
    Submitted,
    Busy,
}

#[derive(Clone, Copy)]
struct Kernel {
    handle: Handle,
    arity: usize,
    read_bytes: u32,
    write_bytes: u32,
}

struct Compute<'a> {
    kernel: Kernel,
    inputs: &'a [u8],
    output: u8,
}

struct Gpu {
    sdl: Rc<Sdl>,
    device: Handle,
    buffers: [Handle; 7],
    capacity: [u32; 7],
    initialized: [u32; 7],
    staging: Handle,
    kernels: [Option<Kernel>; 6],
    scene: Option<u32>,
    pending: Option<Pending>,
    submitted: u64,
    completed: u64,
    fences: VecDeque<Handle>,
}

enum Shader<'a> {
    Spirv(&'a [u32]),
    #[cfg(all(target_os = "macos", faun_native_import))]
    Msl(&'a [u8]),
}

impl Gpu {
    fn open(sdl: Rc<Sdl>) -> Result<Self, String> {
        Self::open_video(sdl, false)
    }

    fn open_video(sdl: Rc<Sdl>, windowed: bool) -> Result<Self, String> {
        unsafe {
            #[cfg(not(all(target_os = "macos", faun_native_import)))]
            if !windowed {
                (sdl.hint)(c"SDL_VIDEO_DRIVER".as_ptr(), c"offscreen".as_ptr());
            }
            #[cfg(all(target_os = "macos", faun_native_import))]
            let _ = windowed;
            if !(sdl.init)(sdl::VIDEO) {
                return Err(sdl.fail("init video"));
            }
        }
        let mut gpu = Self {
            sdl: sdl.clone(),
            device: ptr::null_mut(),
            buffers: [ptr::null_mut(); 7],
            capacity: [0; 7],
            initialized: [0; 7],
            staging: ptr::null_mut(),
            kernels: [None; 6],
            scene: None,
            pending: None,
            submitted: 0,
            completed: 0,
            fences: VecDeque::new(),
        };
        #[cfg(all(target_os = "macos", faun_native_import))]
        let (format, driver) = (sdl::MSL, c"metal");
        #[cfg(not(all(target_os = "macos", faun_native_import)))]
        let (format, driver) = (sdl::SPIRV, c"vulkan");
        gpu.device = sdl.handle(
            unsafe { (sdl.create)(format, true, driver.as_ptr()) },
            "open GPU device",
        )?;
        Ok(gpu)
    }

    fn new(sdl: Rc<Sdl>, dir: &Path) -> Result<Self, String> {
        let mut gpu = Self::open(sdl)?;
        let tree_bytes = OBJECTS * 2 * 16;
        for (slot, size) in [(1, tree_bytes), (2, ANSWER_BYTES), (3, 16), (4, 16)] {
            gpu.install_buffer(slot, sdl::COMPUTE_READ | sdl::COMPUTE_WRITE, size)?;
        }
        gpu.staging = gpu.transfer(sdl::DOWNLOAD, ANSWER_BYTES)?;
        for (id, path, threads, arity, read_bytes, write_bytes) in [
            (1, "build.comp.spv", 64, 0, 0, tree_bytes),
            (2, "query.comp.spv", 1, 1, tree_bytes, ANSWER_BYTES),
            (4, "mix.comp.spv", 1, 2, 16, ANSWER_BYTES),
            (5, "fill.comp.spv", 1, 0, 0, 16),
        ] {
            gpu.register(
                id,
                &dir.join(path),
                threads,
                [arity as u32, read_bytes, write_bytes],
            )?;
        }
        Ok(gpu)
    }

    fn install_buffer(&mut self, slot: usize, usage: u32, size: u32) -> Result<(), String> {
        if slot == 0 || slot >= self.buffers.len() || !self.buffers[slot].is_null() {
            return Err("invalid or live buffer slot".into());
        }
        self.buffers[slot] = self.buffer(usage, size)?;
        self.capacity[slot] = size;
        Ok(())
    }

    fn register(
        &mut self,
        id: usize,
        shader: &Path,
        threads: u32,
        layout: [u32; 3],
    ) -> Result<(), String> {
        self.register_words(id, &shader_words(shader)?, threads, layout)
    }

    fn register_words(
        &mut self,
        id: usize,
        code: &[u32],
        threads: u32,
        layout: [u32; 3],
    ) -> Result<(), String> {
        self.register_shader(id, Shader::Spirv(code), threads, layout)
    }

    fn register_shader(
        &mut self,
        id: usize,
        code: Shader<'_>,
        threads: u32,
        layout: [u32; 3],
    ) -> Result<(), String> {
        if id == 0 || id >= self.kernels.len() || self.kernels[id].is_some() {
            return Err("invalid or registered pipeline".into());
        }
        let [arity, read_bytes, write_bytes] = layout;
        self.kernels[id] = Some(Kernel {
            handle: self.pipeline(code, threads, arity)?,
            arity: arity as usize,
            read_bytes,
            write_bytes,
        });
        Ok(())
    }

    fn transfer(&self, usage: i32, size: u32) -> Result<Handle, String> {
        self.sdl.handle(
            unsafe {
                (self.sdl.create_transfer)(
                    self.device,
                    &sdl::TransferInfo {
                        usage,
                        size,
                        props: 0,
                    },
                )
            },
            "create transfer buffer",
        )
    }

    fn buffer(&self, usage: u32, size: u32) -> Result<Handle, String> {
        let sdl = &self.sdl;
        sdl.handle(
            unsafe {
                (sdl.create_buffer)(
                    self.device,
                    &sdl::BufferInfo {
                        usage,
                        size,
                        props: 0,
                    },
                )
            },
            "create GPU buffer",
        )
    }

    fn commands(&self) -> Result<Handle, String> {
        self.sdl
            .handle(unsafe { (self.sdl.commands)(self.device) }, "get commands")
    }

    fn enqueue(&mut self, commands: Handle) -> Result<u64, String> {
        let fence = self.sdl.handle(
            unsafe { (self.sdl.submit_fenced)(commands) },
            "submit GPU commands",
        )?;
        self.fences.push_back(fence);
        self.submitted += 1;
        Ok(self.submitted)
    }

    fn poll_through(&mut self, limit: u64) {
        while self.completed < limit {
            let Some(&fence) = self.fences.front() else {
                break;
            };
            unsafe {
                if !(self.sdl.ready)(self.device, fence) {
                    break;
                }
                (self.sdl.release_fence)(self.device, fence);
            }
            self.fences.pop_front();
            self.completed += 1;
        }
    }

    fn wait_test(&mut self, until: u64) -> Result<(), String> {
        let deadline = Instant::now() + Duration::from_secs(5);
        while self.completed < until {
            self.poll_through(until);
            if self.completed >= until {
                break;
            }
            if Instant::now() >= deadline {
                return Err("GPU test submission did not complete".into());
            }
            thread::sleep(Duration::from_millis(1));
        }
        Ok(())
    }

    fn read_bytes(&self, transfer: Handle, output: &mut [u8]) -> Result<(), String> {
        let sdl = &self.sdl;
        let data = sdl.handle(
            unsafe { (sdl.map)(self.device, transfer, false) },
            "map readback",
        )?;
        unsafe {
            ptr::copy_nonoverlapping(data.cast::<u8>(), output.as_mut_ptr(), output.len());
            (sdl.unmap)(self.device, transfer);
        }
        Ok(())
    }

    fn pipeline(&self, shader: Shader<'_>, threads: u32, reads: u32) -> Result<Handle, String> {
        let (code, code_size, entrypoint, format) = match shader {
            Shader::Spirv(code) => (code.as_ptr().cast(), code.len() * 4, c"main", sdl::SPIRV),
            #[cfg(all(target_os = "macos", faun_native_import))]
            Shader::Msl(code) => (code.as_ptr(), code.len(), c"main0", sdl::MSL),
        };
        let info = sdl::PipelineInfo {
            code_size,
            code,
            entrypoint: entrypoint.as_ptr(),
            format,
            samplers: 0,
            read_textures: 0,
            read_buffers: reads,
            write_textures: 0,
            write_buffers: 1,
            uniforms: 1,
            threads_x: threads,
            threads_y: 1,
            threads_z: 1,
            props: 0,
        };
        self.sdl.handle(
            unsafe { (self.sdl.create_pipeline)(self.device, &info) },
            "create compute pipeline",
        )
    }

    fn resolve<'p>(&self, pass: &'p Pass) -> Result<Compute<'p>, String> {
        let Pass::Compute {
            pipeline,
            ordered_inputs,
            output,
        } = pass
        else {
            return Err("expected compute operation".into());
        };
        let Some(kernel) = self.kernels.get(usize::from(*pipeline)).copied().flatten() else {
            return Err("unregistered compute pipeline".into());
        };
        if ordered_inputs.len() != kernel.arity
            || self
                .capacity
                .get(usize::from(*output))
                .copied()
                .unwrap_or(0)
                < kernel.write_bytes
        {
            return Err(
                "compute binding count or output capacity disagrees with registration".into(),
            );
        }
        for &slot in ordered_inputs {
            let ready = self
                .initialized
                .get(usize::from(slot))
                .copied()
                .unwrap_or(0);
            if slot == *output || ready < kernel.read_bytes {
                return Err("uninitialized input, undersized input, or output alias".into());
            }
        }
        Ok(Compute {
            kernel,
            inputs: ordered_inputs,
            output: *output,
        })
    }

    fn dispatch(&self, commands: Handle, pass: &Compute<'_>, uniform: [u32; 4]) {
        let bindings: Vec<_> = pass
            .inputs
            .iter()
            .map(|&slot| self.buffers[usize::from(slot)])
            .collect();
        unsafe {
            sdl::compute(
                &self.sdl,
                commands,
                pass.kernel.handle,
                &bindings,
                self.buffers[usize::from(pass.output)],
                uniform,
            );
        }
    }

    fn produce(&mut self, graph: &[Pass], uniform: [u32; 4]) -> Result<(), String> {
        let [compute] = graph else {
            return Err("expected one compute pass".into());
        };
        let pass = self.resolve(compute)?;
        let commands = self.commands()?;
        self.dispatch(commands, &pass, uniform);
        self.enqueue(commands)?;
        self.initialized[usize::from(pass.output)] = pass.kernel.write_bytes;
        Ok(())
    }

    fn build(&mut self, scene: u32, graph: &[Pass]) -> Result<(), String> {
        self.produce(graph, [scene, 0, 0, 0])?;
        self.scene = Some(scene);
        Ok(())
    }

    fn submit(&mut self, stamp: Stamp, point: Point, graph: &[Pass]) -> Result<Issue, String> {
        if !graph.is_empty() && self.scene != Some(stamp.scene) {
            return Err("query does not name the built scene".into());
        }
        self.run_readback(
            stamp,
            [stamp.scene, stamp.ticket, point.x.into(), point.y.into()],
            graph,
        )
    }

    fn run_readback(
        &mut self,
        stamp: Stamp,
        uniform: [u32; 4],
        graph: &[Pass],
    ) -> Result<Issue, String> {
        if graph.is_empty() {
            return Ok(Issue::Busy);
        }
        if self.pending.is_some() {
            return Err("query plan tried to reuse an occupied readback slot".into());
        }
        let [compute, Pass::Download { input }] = graph else {
            return Err("expected a compute pass followed by a readback".into());
        };
        let pass = self.resolve(compute)?;
        if pass.output != *input || pass.kernel.write_bytes < ANSWER_BYTES {
            return Err("readback does not name this pass's result".into());
        }
        let sdl = &self.sdl;
        let commands = self.commands()?;
        self.dispatch(commands, &pass, uniform);
        unsafe {
            let copy = (sdl.begin_copy)(commands);
            (sdl.download)(
                copy,
                &sdl::Region {
                    buffer: self.buffers[usize::from(*input)],
                    offset: 0,
                    size: ANSWER_BYTES,
                },
                &sdl::TransferLocation {
                    buffer: self.staging,
                    offset: 0,
                },
            );
            (sdl.end_copy)(copy);
        }
        let serial = self.enqueue(commands)?;
        self.initialized[usize::from(pass.output)] = pass.kernel.write_bytes;
        self.pending = Some(Pending { stamp, serial });
        Ok(Issue::Submitted)
    }

    fn collect(&mut self) -> Result<Option<Answer>, String> {
        let Some((stamp, serial)) = self
            .pending
            .as_ref()
            .map(|pending| (pending.stamp, pending.serial))
        else {
            return Ok(None);
        };
        self.poll_through(serial);
        if self.completed < serial {
            return Ok(None);
        }
        let bytes = self.take_readback(serial)?;
        let result = Answer {
            stamp: Stamp {
                scene: word(&bytes, 0),
                ticket: word(&bytes, 4),
            },
            hit: word(&bytes, 8),
            visited: word(&bytes, 12),
        };
        if result.stamp != stamp
            || result.hit > OBJECTS
            || !(1..OBJECTS * 2).contains(&result.visited)
        {
            return Err("invalid GPU readback envelope".into());
        }
        Ok(Some(result))
    }
    fn take_readback(&mut self, serial: u64) -> Result<[u8; ANSWER_BYTES as usize], String> {
        if self.pending.as_ref().map(|p| p.serial) != Some(serial) || self.completed < serial {
            return Err("readback is not complete or is not the slot's current ticket".into());
        }
        let mut bytes = [0; ANSWER_BYTES as usize];
        self.read_bytes(self.staging, &mut bytes)?;
        self.pending = None;
        Ok(bytes)
    }
}

impl Drop for Gpu {
    fn drop(&mut self) {
        let sdl = &self.sdl;
        unsafe {
            if !self.device.is_null() {
                (sdl.idle)(self.device); // Teardown only.
                for fence in self.fences.drain(..) {
                    (sdl.release_fence)(self.device, fence);
                }
                for pipeline in self.kernels.iter().flatten() {
                    (sdl.release_pipeline)(self.device, pipeline.handle);
                }
                for resource in self.buffers {
                    if !resource.is_null() {
                        (sdl.release_buffer)(self.device, resource);
                    }
                }
                if !self.staging.is_null() {
                    (sdl.release_transfer)(self.device, self.staging);
                }
                (sdl.destroy)(self.device);
            }
            (sdl.quit)();
        }
    }
}

fn shader_words(path: &Path) -> Result<Vec<u32>, String> {
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    spirv_words(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn spirv_words(bytes: &[u8]) -> Result<Vec<u32>, String> {
    if bytes.len() < 20 || bytes.len() % 4 != 0 {
        return Err("invalid SPIR-V length".into());
    }
    Ok(bytes
        .chunks_exact(4)
        .map(|word| u32::from_le_bytes(word.try_into().unwrap()))
        .collect())
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

struct Controller(Child);

impl Controller {
    fn start(path: &Path) -> Result<Self, String> {
        Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map(Self)
            .map_err(|error| format!("start Faun controller: {error}"))
    }

    fn send(&mut self, message: &[u8]) -> Result<(), String> {
        self.0
            .stdin
            .as_mut()
            .unwrap()
            .write_all(message)
            .map_err(|e| e.to_string())
    }

    fn receive(&mut self, output: &mut [u8]) -> Result<(), String> {
        self.0
            .stdout
            .as_mut()
            .unwrap()
            .read_exact(output)
            .map_err(|e| e.to_string())
    }

    fn receive_graph(&mut self) -> Result<Vec<Pass>, String> {
        graph::decode(self.0.stdout.as_mut().unwrap())
    }

    fn exchange(&mut self, input: [u8; 13]) -> Result<Plan, String> {
        self.send(&input)?;
        let mut output = [0; 12];
        self.receive(&mut output)?;
        let plan = Plan {
            stamp: Stamp {
                scene: word(&output, 0),
                ticket: word(&output, 4),
            },
            selected: word(&output, 8),
        };
        if plan.stamp.scene == 0 || plan.selected > OBJECTS {
            return Err("invalid plan from Faun".into());
        }
        Ok(plan)
    }

    fn graph(&mut self, kind: u8, parameter: u8) -> Result<Vec<Pass>, String> {
        let mut message = [0; 13];
        message[..2].copy_from_slice(&[kind, parameter]);
        self.send(&message)?;
        self.receive_graph()
    }

    fn move_scene(&mut self) -> Result<Plan, String> {
        let mut message = [0; 13];
        message[0] = b'm';
        self.exchange(message)
    }

    fn pick(&mut self, point: Point) -> Result<Plan, String> {
        let mut message = [0; 13];
        message[..3].copy_from_slice(&[b'p', point.x, point.y]);
        self.exchange(message)
    }

    fn complete(&mut self, answer: &Answer) -> Result<Plan, String> {
        let mut message = [0; 13];
        message[0] = b'd';
        for (i, word) in [answer.stamp.scene, answer.stamp.ticket, answer.hit]
            .into_iter()
            .enumerate()
        {
            message[1 + i * 4..5 + i * 4].copy_from_slice(&word.to_le_bytes());
        }
        self.exchange(message)
    }
}

impl Drop for Controller {
    fn drop(&mut self) {
        drop(self.0.stdin.take());
        let _ = self.0.wait();
    }
}

fn await_test_result(gpu: &mut Gpu) -> Result<Answer, String> {
    let until = Instant::now() + Duration::from_secs(5);
    loop {
        if let Some(answer) = gpu.collect()? {
            return Ok(answer);
        }
        if Instant::now() >= until {
            return Err("readback did not complete".into());
        }
        thread::sleep(Duration::from_millis(1));
    }
}

fn reference(scene: u32, point: Point) -> u32 {
    let (x, y) = (u32::from(point.x), u32::from(point.y));
    (0..OBJECTS)
        .rev()
        .find(|id| {
            let cell = id / 2;
            let layer = id % 2;
            let left = 3 + cell % 8 * 16 + layer * 3;
            let top = 8 + cell / 8 * 30 + layer * 2 + scene % 2 * 3;
            (left..left + 9).contains(&x) && (top..top + 12).contains(&y)
        })
        .unwrap_or(OBJECTS)
}

fn verify(gpu: &mut Gpu, controller: &mut Controller) -> Result<(), String> {
    let point = Point { x: 7, y: 14 };
    let old = controller.pick(point)?;
    let query = controller.graph(b'g', 1)?;
    if gpu.submit(old.stamp, point, &query).is_ok() {
        return Err("query without an explicit tree build was accepted".into());
    }
    gpu.build(old.stamp.scene, &controller.graph(b'b', 0)?)?;
    if !matches!(gpu.submit(old.stamp, point, &query)?, Issue::Submitted) {
        return Err("available readback slot did not accept request".into());
    }
    let skipped = controller.graph(b'g', u8::from(gpu.pending.is_none()))?;
    if !skipped.is_empty()
        || !matches!(gpu.submit(old.stamp, point, &skipped)?, Issue::Busy)
        || gpu.submit(old.stamp, point, &query).is_ok()
    {
        return Err("readback slot admitted two requests".into());
    }
    let moved = controller.move_scene()?;
    gpu.build(moved.stamp.scene, &controller.graph(b'b', 0)?)?;
    let answer = await_test_result(gpu)?;
    if answer.hit != 1 || controller.complete(&answer)?.selected != OBJECTS {
        return Err("Faun accepted a stale selection".into());
    }
    println!("Faun emitted the build and query/readback passes, skipped a busy slot, and rejected the stale hit.");

    let mut hits = 0;
    let mut visits = 0;
    let mut max = 0;
    for i in 0..256 {
        if i == 128 {
            let moved = controller.move_scene()?;
            gpu.build(moved.stamp.scene, &controller.graph(b'b', 0)?)?;
        }
        let scene = gpu.scene.unwrap();
        let cell = i % 32;
        let (dx, dy) = [(1, 0), (3, 2), (12, 3), (10, 12)][i / 32 % 4];
        let point = Point {
            x: (3 + cell % 8 * 16 + dx) as u8,
            y: (8 + cell / 8 * 30 + scene as usize % 2 * 3 + dy) as u8,
        };
        let plan = controller.pick(point)?;
        let graph = controller.graph(b'g', u8::from(gpu.pending.is_none()))?;
        if !matches!(gpu.submit(plan.stamp, point, &graph)?, Issue::Submitted) {
            return Err("free readback slot rejected a query".into());
        }
        let answer = await_test_result(gpu)?;
        let expected = reference(scene, point);
        if answer.hit != expected || controller.complete(&answer)?.selected != expected {
            return Err(format!(
                "query {i}: got {}, expected {expected}",
                answer.hit
            ));
        }
        hits += usize::from(expected < OBJECTS);
        visits += answer.visited;
        max = max.max(answer.visited);
    }
    if hits != 192 || max != 13 {
        return Err("GPU results did not match the baseline fixture".into());
    }
    println!(
        "256 queries match full scan ({hits} hits, {} misses); {:.1} node tests average, {max} max.",
        256 - hits, f64::from(visits) / 256.0
    );
    Ok(())
}

fn verify_order(gpu: &mut Gpu, controller: &mut Controller) -> Result<(), String> {
    let stamp = Stamp {
        scene: 1,
        ticket: 10,
    };
    let uniform = [stamp.scene, stamp.ticket, 0, 0];
    let forward = controller.graph(b'o', 0)?;
    if gpu.run_readback(stamp, uniform, &forward).is_ok() {
        return Err("executor accepted uninitialized input".into());
    }
    for (slot, value) in [(0, 3), (1, 7)] {
        let seed = controller.graph(b's', slot)?;
        gpu.produce(&seed, [value, 0, 0, 0])?;
    }
    let undersized = [Pass::Compute {
        pipeline: 1,
        ordered_inputs: vec![],
        output: 2,
    }];
    if gpu.produce(&undersized, uniform).is_ok() {
        return Err("executor accepted an undersized destination".into());
    }
    let unknown = [
        Pass::Compute {
            pipeline: 9,
            ordered_inputs: vec![3, 4],
            output: 2,
        },
        Pass::Download { input: 2 },
    ];
    if gpu.run_readback(stamp, uniform, &unknown).is_ok() {
        return Err("executor accepted an unknown pipeline".into());
    }
    for (order, expected) in [(0, 17), (1, 13)] {
        let graph = controller.graph(b'o', order)?;
        if !matches!(gpu.run_readback(stamp, uniform, &graph)?, Issue::Submitted)
            || await_test_result(gpu)?.hit != expected
        {
            return Err("GPU did not respect Faun's binding order".into());
        }
    }
    println!("Faun selected the registered fill and mix pipelines; swapping the same two buffers gave 17 and 13.");
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().collect();
    if args.len() != 4 {
        return Err("usage: rust-host (picking|terrain) SHADER_DIR FAUN_CONTROLLER".into());
    }
    let sdl = Rc::new(Sdl::load()?);
    let dir = Path::new(&args[2]);
    let mut controller = Controller::start(Path::new(&args[3]))?;
    if args[1] == "terrain" {
        terrain::verify(sdl, dir, &mut controller)
    } else if args[1] == "picking" {
        let mut gpu = Gpu::new(sdl, dir)?;
        verify_order(&mut gpu, &mut controller)?;
        verify(&mut gpu, &mut controller)
    } else {
        Err("unknown NoGFX fixture".into())
    }
}

fn main() {
    if let Err(error) = run() {
        eprintln!("NoGFX Rust host: {error}");
        std::process::exit(1);
    }
}

impl Read for Controller {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.0.stdout.as_mut().unwrap().read(buf)
    }
}
