mod sdl;

use sdl::{Handle, Sdl};
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::ptr;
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
    fence: Handle,
}

enum Issue {
    Submitted,
    Busy,
}

struct Gpu<'a> {
    sdl: &'a Sdl,
    device: Handle,
    tree: Handle,
    answer: Handle,
    staging: Handle,
    build: Handle,
    query: Handle,
    scene: Option<u32>,
    pending: Option<Pending>,
}

impl<'a> Gpu<'a> {
    fn new(sdl: &'a Sdl, dir: &Path) -> Result<Self, String> {
        unsafe {
            (sdl.hint)(c"SDL_VIDEO_DRIVER".as_ptr(), c"offscreen".as_ptr());
            if !(sdl.init)(sdl::VIDEO) {
                return Err(sdl.fail("init video"));
            }
        }
        let mut gpu = Self {
            sdl,
            device: ptr::null_mut(),
            tree: ptr::null_mut(),
            answer: ptr::null_mut(),
            staging: ptr::null_mut(),
            build: ptr::null_mut(),
            query: ptr::null_mut(),
            scene: None,
            pending: None,
        };
        gpu.device = sdl.handle(
            unsafe { (sdl.create)(sdl::SPIRV, true, c"vulkan".as_ptr()) },
            "open Vulkan",
        )?;
        gpu.tree = gpu.buffer(sdl::COMPUTE_READ | sdl::COMPUTE_WRITE, OBJECTS * 2 * 16)?;
        gpu.answer = gpu.buffer(sdl::COMPUTE_WRITE, ANSWER_BYTES)?;
        gpu.staging = sdl.handle(
            unsafe {
                (sdl.create_transfer)(
                    gpu.device,
                    &sdl::TransferInfo {
                        usage: sdl::DOWNLOAD,
                        size: ANSWER_BYTES,
                        props: 0,
                    },
                )
            },
            "create staging buffer",
        )?;
        gpu.build = gpu.pipeline(&dir.join("build.comp.spv"), 64, 0)?;
        gpu.query = gpu.pipeline(&dir.join("query.comp.spv"), 1, 1)?;
        Ok(gpu)
    }

    fn buffer(&self, usage: u32, size: u32) -> Result<Handle, String> {
        let sdl = self.sdl;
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

    fn pipeline(&self, path: &Path, threads: u32, reads: u32) -> Result<Handle, String> {
        let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
        if bytes.len() < 20 || bytes.len() % 4 != 0 {
            return Err(format!("bad SPIR-V in {}", path.display()));
        }
        let code: Vec<u32> = bytes
            .chunks_exact(4)
            .map(|word| u32::from_le_bytes(word.try_into().unwrap()))
            .collect();
        let info = sdl::PipelineInfo {
            code_size: bytes.len(),
            code: code.as_ptr().cast(),
            entrypoint: c"main".as_ptr(),
            format: sdl::SPIRV,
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

    fn build(&mut self, scene: u32, graph: &[u8]) -> Result<(), String> {
        if graph != [b'C', 0, 2] {
            return Err("invalid declared tree build".into());
        }
        let sdl = self.sdl;
        let commands = sdl.handle(unsafe { (sdl.commands)(self.device) }, "get commands")?;
        unsafe { sdl::compute(sdl, commands, self.build, &[], self.tree, [scene, 0, 0, 0]) };
        if !unsafe { (sdl.submit)(commands) } {
            return Err(sdl.fail("submit tree build"));
        }
        self.scene = Some(scene);
        Ok(())
    }

    fn submit(&mut self, stamp: Stamp, point: Point, graph: &[u8]) -> Result<Issue, String> {
        if graph.is_empty() {
            return Ok(Issue::Busy);
        }
        if graph != [b'C', 2, 4, b'R', 4, 128] {
            return Err("invalid declared query/readback order or access".into());
        }
        if self.pending.is_some() {
            return Err("query plan tried to reuse an occupied readback slot".into());
        }
        if self.scene != Some(stamp.scene) {
            return Err("query does not name the built scene".into());
        }
        let sdl = self.sdl;
        let commands = sdl.handle(unsafe { (sdl.commands)(self.device) }, "get commands")?;
        unsafe {
            sdl::compute(
                sdl,
                commands,
                self.query,
                &[self.tree],
                self.answer,
                [stamp.scene, stamp.ticket, point.x.into(), point.y.into()],
            );
            let pass = (sdl.begin_copy)(commands);
            (sdl.download)(
                pass,
                &sdl::Region {
                    buffer: self.answer,
                    offset: 0,
                    size: ANSWER_BYTES,
                },
                &sdl::TransferLocation {
                    buffer: self.staging,
                    offset: 0,
                },
            );
            (sdl.end_copy)(pass);
        }
        let fence = sdl.handle(unsafe { (sdl.submit_fenced)(commands) }, "submit query")?;
        self.pending = Some(Pending { stamp, fence });
        Ok(Issue::Submitted)
    }

    fn collect(&mut self) -> Result<Option<Answer>, String> {
        let Some(pending) = self.pending.as_ref() else {
            return Ok(None);
        };
        let sdl = self.sdl;
        if !unsafe { (sdl.ready)(self.device, pending.fence) } {
            return Ok(None);
        }
        let data = sdl.handle(
            unsafe { (sdl.map)(self.device, self.staging, false) },
            "map readback",
        )?;
        let mut bytes = [0; ANSWER_BYTES as usize];
        unsafe {
            ptr::copy_nonoverlapping(data.cast(), bytes.as_mut_ptr(), bytes.len());
            (sdl.unmap)(self.device, self.staging);
            (sdl.release_fence)(self.device, pending.fence);
        }
        let expected = pending.stamp;
        self.pending = None;
        let result = Answer {
            stamp: Stamp {
                scene: word(&bytes, 0),
                ticket: word(&bytes, 4),
            },
            hit: word(&bytes, 8),
            visited: word(&bytes, 12),
        };
        if result.stamp != expected || result.hit > OBJECTS || !(1..OBJECTS * 2).contains(&result.visited) {
            return Err("invalid GPU readback envelope".into());
        }
        Ok(Some(result))
    }
}

impl Drop for Gpu<'_> {
    fn drop(&mut self) {
        let sdl = self.sdl;
        unsafe {
            if !self.device.is_null() {
                (sdl.idle)(self.device); // Teardown only.
                if let Some(pending) = self.pending.take() {
                    (sdl.release_fence)(self.device, pending.fence);
                }
                for resource in [self.build, self.query] {
                    if !resource.is_null() {
                        (sdl.release_pipeline)(self.device, resource);
                    }
                }
                for resource in [self.tree, self.answer] {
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

    fn exchange(&mut self, input: [u8; 13]) -> Result<Plan, String> {
        self.0.stdin.as_mut().unwrap().write_all(&input).map_err(|e| e.to_string())?;
        let mut output = [0; 12];
        self.0.stdout.as_mut().unwrap().read_exact(&mut output).map_err(|e| e.to_string())?;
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

    fn graph(&mut self, kind: u8, slot_free: bool) -> Result<Vec<u8>, String> {
        let mut message = [0; 13];
        message[..2].copy_from_slice(&[kind, u8::from(slot_free)]);
        self.0.stdin.as_mut().unwrap().write_all(&message).map_err(|e| e.to_string())?;
        let pipe = self.0.stdout.as_mut().unwrap();
        let mut count = [0; 1];
        pipe.read_exact(&mut count).map_err(|e| e.to_string())?;
        if count[0] > 2 {
            return Err("unexpected pass count for picking".into());
        }
        let mut bytes = vec![0; usize::from(count[0]) * 3];
        pipe.read_exact(&mut bytes).map_err(|e| e.to_string())?;
        Ok(bytes)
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
        for (i, word) in [answer.stamp.scene, answer.stamp.ticket, answer.hit].into_iter().enumerate() {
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

fn await_test_result(gpu: &mut Gpu<'_>) -> Result<Answer, String> {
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

fn verify(gpu: &mut Gpu<'_>, controller: &mut Controller) -> Result<(), String> {
    let point = Point { x: 7, y: 14 };
    let old = controller.pick(point)?;
    let query = controller.graph(b'g', true)?;
    if gpu.submit(old.stamp, point, &query).is_ok() {
        return Err("query without an explicit tree build was accepted".into());
    }
    gpu.build(old.stamp.scene, &controller.graph(b'b', true)?)?;
    if !matches!(gpu.submit(old.stamp, point, &query)?, Issue::Submitted) {
        return Err("available readback slot did not accept request".into());
    }
    let skipped = controller.graph(b'g', gpu.pending.is_none())?;
    if !skipped.is_empty() || !matches!(gpu.submit(old.stamp, point, &skipped)?, Issue::Busy)
        || gpu.submit(old.stamp, point, &query).is_ok()
    {
        return Err("readback slot admitted two requests".into());
    }
    let moved = controller.move_scene()?;
    gpu.build(moved.stamp.scene, &controller.graph(b'b', true)?)?;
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
            gpu.build(moved.stamp.scene, &controller.graph(b'b', true)?)?;
        }
        let scene = gpu.scene.unwrap();
        let cell = i % 32;
        let (dx, dy) = [(1, 0), (3, 2), (12, 3), (10, 12)][i / 32 % 4];
        let point = Point {
            x: (3 + cell % 8 * 16 + dx) as u8,
            y: (8 + cell / 8 * 30 + scene as usize % 2 * 3 + dy) as u8,
        };
        let plan = controller.pick(point)?;
        let graph = controller.graph(b'g', gpu.pending.is_none())?;
        if !matches!(gpu.submit(plan.stamp, point, &graph)?, Issue::Submitted) {
            return Err("free readback slot rejected a query".into());
        }
        let answer = await_test_result(gpu)?;
        let expected = reference(scene, point);
        if answer.hit != expected || controller.complete(&answer)?.selected != expected {
            return Err(format!("query {i}: got {}, expected {expected}", answer.hit));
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

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().collect();
    if args.len() != 3 {
        return Err("usage: rust-host SHADER_DIR FAUN_CONTROLLER".into());
    }
    let sdl = Sdl::load()?;
    let mut gpu = Gpu::new(&sdl, Path::new(&args[1]))?;
    let mut controller = Controller::start(Path::new(&args[2]))?;
    verify(&mut gpu, &mut controller)
}

fn main() {
    if let Err(error) = run() {
        eprintln!("NoGFX Rust host: {error}");
        std::process::exit(1);
    }
}
