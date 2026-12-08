const width = 640;
const height = 384;
const tiles = 1024;
const chunkBytes = tiles * 4;
const chunks = 8;
const clear = [0.035, 0.047, 0.065, 1];
const palette = [[0.16, 0.78, 0.35], [0.95, 0.62, 0.18], [0.2, 0.56, 0.95]];

const terrainSource = `
struct View { pane: f32, offset: f32, chunk: u32, padding: u32 }
struct VertexOut { @builtin(position) position: vec4f, @location(0) @interpolate(flat) tint: vec3f }

@group(0) @binding(0) var<storage, read> heights: array<u32>;
@group(0) @binding(1) var<uniform> view: View;

@vertex
fn vertex(@builtin(vertex_index) vertex: u32, @builtin(instance_index) tile: u32) -> VertexOut {
    let corners = array(vec2f(0, 0), vec2f(1, 0), vec2f(1, 1),
                        vec2f(0, 0), vec2f(1, 1), vec2f(0, 1));
    let cell = vec2f(f32(tile % 32u), f32(tile / 32u));
    let uv = (cell + corners[vertex]) / 32.0;
    let h = heights[tile];
    let palette = array(vec3f(0.16, 0.78, 0.35), vec3f(0.95, 0.62, 0.18), vec3f(0.2, 0.56, 0.95));
    var tint = (0.42 + f32(h) / 510.0) * palette[view.chunk % 3u];
    if (h % 44u < 4u) { tint *= 0.70; }
    return VertexOut(vec4f(2.0 * (view.pane + uv.x - view.offset) - 1.0, 1.0 - uv.y * 2.0, 0.0, 1.0), tint);
}

@fragment
fn fragment(vertex: VertexOut) -> @location(0) vec4f {
    return vec4f(vertex.tint, 1.0);
}
`;

const pickSource = `
struct Pick { tile: u32, chunk: u32, revision: u32, ticket: u32 }

@group(0) @binding(0) var<storage, read> heights: array<u32>;
@group(0) @binding(1) var<storage, read_write> answer: vec4u;
@group(0) @binding(2) var<uniform> pick: Pick;

@compute @workgroup_size(1)
fn main() {
    answer = vec4u(pick.chunk, pick.revision, pick.ticket, heights[pick.tile]);
}
`;

function require(condition, message) {
    if (!condition) throw new Error(message);
}

class Controller {
    constructor() {
        require(crossOriginIsolated, "The worker transport requires cross-origin isolation");
        this.mailbox = new SharedArrayBuffer(68);
        this.count = new Int32Array(this.mailbox, 0, 1);
        this.in = new Uint8Array(this.mailbox, 4);
        this.out = new Uint8Array();
        this.wake = () => {};
        this.worker = new Worker("./terrain-worker.js");
        this.worker.onmessage = ({ data }) => {
            if (data instanceof Uint8Array) {
                const joined = new Uint8Array(this.out.length + data.length);
                joined.set(this.out);
                joined.set(data, this.out.length);
                this.out = joined;
            } else {
                this.status = data.status;
                this.error = data.error;
            }
            this.wake();
        };
        this.worker.onerror = (error) => {
            this.error = error.message || "Faun worker failed";
            this.wake();
        };
        this.worker.postMessage(this.mailbox);
    }

    send(bytes) {
        require(bytes.length <= this.in.length && Atomics.load(this.count, 0) === 0,
            "Faun controller input slot is occupied");
        this.in.set(bytes);
        Atomics.store(this.count, 0, bytes.length);
        Atomics.notify(this.count, 0);
    }

    async read(length) {
        while (this.out.length < length) {
            this.check();
            require(this.status === undefined, "Faun exited before returning the full response");
            await new Promise((resolve) => { this.wake = resolve; });
        }
        const result = this.out.slice(0, length);
        this.out = this.out.slice(length);
        return result;
    }

    check() {
        require(!this.error, this.error);
    }

    async close() {
        this.send([113]); // q
        while (this.status === undefined) {
            this.check();
            await new Promise((resolve) => { this.wake = resolve; });
        }
        this.check();
        require(this.status === 0, `Faun exited ${this.status}`);
    }
}

class Queue {
    constructor(device) {
        this.gpu = device.queue;
        this.last = 0;
        this.completed = 0;
        this.signaled = 0;
        this.fences = new Map();
        this.gates = 0;
        this.wake = () => {};
    }

    submit(commands) {
        this.gpu.submit([commands.finish()]);
        const serial = ++this.last;
        // Each promise covers this submit and earlier work, not future work.
        this.fences.set(serial, this.gpu.onSubmittedWorkDone().then(() => {
            this.signaled = Math.max(this.signaled, serial);
            this.wake();
        }));
        return serial;
    }

    async through(serial) {
        ++this.gates;
        if (serial <= this.completed) return;
        const fence = this.fences.get(serial);
        require(fence, "Missing submission");
        await fence;
        this.complete(serial);
    }

    complete(serial) {
        this.completed = Math.max(this.completed, serial);
        for (const id of this.fences.keys()) {
            if (id <= this.completed) this.fences.delete(id);
        }
    }

    poll() {
        this.complete(this.signaled);
    }

    get full() {
        return this.last - this.completed >= 8;
    }
}

async function readPlan(controller) {
    const [count] = await controller.read(1);
    require(count <= 8, "Too many passes");
    const output = [];
    for (let i = 0; i < count; ++i) {
        const [op, reads, writes] = await controller.read(3);
        const pass = { op: String.fromCharCode(op), reads, writes };
        if (pass.op === "C") {
            const [pipeline, arity] = await controller.read(2);
            require(arity <= 8, "Too many compute input bindings");
            pass.pipeline = pipeline;
            pass.inputs = Array.from(await controller.read(arity));
            require(pass.inputs.every((slot) => slot > 0 && slot < 7), "Invalid compute input");
            require(pass.inputs.reduce((mask, slot) => mask | (1 << slot), 0) === reads,
                "Compute bindings disagree with declared reads");
        }
        output.push(pass);
    }
    return output;
}

function bindings(device, pipeline, buffers) {
    return device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: buffers.map((buffer, binding) => ({ binding, resource: { buffer } })),
    });
}

function uniform(device, words) {
    const buffer = device.createBuffer({
        size: 16, usage: GPUBufferUsage.UNIFORM, mappedAtCreation: true,
    });
    new Uint32Array(buffer.getMappedRange()).set(words);
    buffer.unmap();
    return buffer;
}

function floatBits(value) {
    return new Uint32Array(new Float32Array([value]).buffer)[0];
}

class Terrain {
    static async open(device, controller) {
        const renderModule = device.createShaderModule({ code: terrainSource });
        const pickModule = device.createShaderModule({ code: pickSource });
        const render = await device.createRenderPipelineAsync({
            layout: "auto",
            vertex: { module: renderModule, entryPoint: "vertex" },
            fragment: { module: renderModule, entryPoint: "fragment", targets: [{ format: "rgba8unorm" }] },
        });
        const pick = await device.createComputePipelineAsync({
            layout: "auto", compute: { module: pickModule, entryPoint: "main" },
        });
        const seed = await controller.read(4 + chunkBytes * chunks);
        require(new TextDecoder().decode(seed.slice(0, 4)) === "NGT1", "Invalid Faun terrain seed");
        return new Terrain(device, controller, render, pick, seed.slice(4));
    }

    constructor(device, controller, render, pick, data) {
        this.device = device;
        this.controller = controller;
        this.renderPipeline = render;
        this.computePipelines = new Map([[3, pick]]);
        this.data = data;
        this.queue = new Queue(device);
        this.slots = [0, 1].map(() => ({
            chunk: 255, last: 0,
            buffer: device.createBuffer({
                size: chunkBytes, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.STORAGE,
            }),
        }));
        this.upload = device.createBuffer({
            size: chunkBytes, usage: GPUBufferUsage.MAP_WRITE | GPUBufferUsage.COPY_SRC,
        });
        this.uploadUse = 0;
        this.pickUse = 0;
        this.answer = device.createBuffer({
            size: 16, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC,
        });
        this.pickReadback = this.readback(16);
        this.texture = device.createTexture({
            size: [width, height], format: "rgba8unorm",
            usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
        });
        this.copies = 0;
        this.binds = 0;
    }

    readback(size) {
        return this.device.createBuffer({ size, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
    }

    async frame() {
        const reusable = this.slots.reduce((mask, slot, i) =>
            mask | (slot.last <= this.queue.completed ? 1 << i : 0), 0);
        const free = !this.queue.full && this.uploadUse <= this.queue.completed;
        this.controller.send([103, this.slots[0].chunk, this.slots[1].chunk, reusable, Number(free)]);
        const [left, right, offset, retire, slot, chunk] = await this.controller.read(6);
        require(right < chunks && right === left + 1 && offset < 16 && retire <= 3, "Invalid frame header");
        const plan = await readPlan(this.controller);
        require(plan.length === 1 || plan.length === 2, "Invalid terrain pass count");
        const draw = plan.at(-1);
        require(draw.op === "D" && (draw.reads & ~6) === 0 && draw.writes === 0, "Invalid draw");
        const upload = plan[0];
        require(plan.length === 1 ? slot === 255 && chunk === 255 :
            slot < 2 && chunk < chunks && upload.op === "U" && upload.reads === 1 &&
            upload.writes === (2 << slot) && (draw.reads & upload.writes),
            "Invalid upload");
        return { left, right, offset, retire, slot, chunk, draw: draw.reads };
    }

    async apply(frame) {
        this.slots.forEach((slot, i) => {
            if (frame.retire & (1 << i)) slot.chunk = 255;
        });
        if (frame.slot !== 255) await this.uploadChunk(frame.slot, frame.chunk);
    }

    reusable(slot) {
        return !this.queue.full && this.uploadUse <= this.queue.completed &&
            this.slots[slot].chunk === 255 && this.slots[slot].last <= this.queue.completed;
    }

    async uploadChunk(slot, chunk) {
        require(this.reusable(slot), "Upload would overwrite live data");
        await this.upload.mapAsync(GPUMapMode.WRITE);
        new Uint8Array(this.upload.getMappedRange()).set(this.data.subarray(chunk * chunkBytes, (chunk + 1) * chunkBytes));
        this.upload.unmap();
        const commands = this.device.createCommandEncoder();
        commands.copyBufferToBuffer(this.upload, 0, this.slots[slot].buffer, 0, chunkBytes);
        this.uploadUse = this.queue.submit(commands);
        Object.assign(this.slots[slot], { chunk, last: this.uploadUse });
        ++this.copies;
    }

    render(frame, repeats = 1, canvas = null, captureCanvas = false) {
        require(!this.queue.full, "Render queue full");
        const target = canvas ? canvas.getCurrentTexture() : this.texture;
        const commands = this.device.createCommandEncoder();
        const pass = commands.beginRenderPass({
            colorAttachments: [{ view: target.createView(), clearValue: clear, loadOp: "clear", storeOp: "store" }],
        });
        pass.setPipeline(this.renderPipeline);
        const used = [];
        this.slots.forEach((slot, i) => {
            if (!(frame.draw & (2 << i))) return;
            require(slot.chunk === frame.left || slot.chunk === frame.right, "Draw names an unmapped buffer");
            const pane = Number(slot.chunk === frame.right);
            const view = uniform(this.device, [floatBits(pane), floatBits(frame.offset / 16), slot.chunk, 0]);
            pass.setBindGroup(0, bindings(this.device, this.renderPipeline, [slot.buffer, view]));
            for (let repeat = 0; repeat < repeats; ++repeat) pass.draw(6, tiles);
            used.push(slot);
            ++this.binds;
        });
        pass.end();
        const snapshot = canvas && !captureCanvas ? null : this.readback(width * height * 4);
        if (snapshot) {
            commands.copyTextureToBuffer({ texture: target }, {
                buffer: snapshot, bytesPerRow: width * 4,
            }, [width, height]);
            ++this.copies;
        }
        const serial = this.queue.submit(commands);
        for (const slot of used) slot.last = serial;
        return { snapshot, serial };
    }

    async pick(x, ticket, y = 5) {
        const [a, b] = this.slots;
        this.controller.send([112, x, y, a.chunk, b.chunk, Number(this.pickUse === 0 && !this.queue.full), ticket]);
        const [status] = await this.controller.read(1);
        if (status === 0) return null;
        const header = await this.controller.read(9);
        const [index, chunk, lo, hi] = header;
        const revision = new DataView(header.buffer).getUint32(4, true);
        const actualTicket = header[8];
        const [compute, download, extra] = await readPlan(this.controller);
        const slot = this.slots[index];
        const tile = lo + hi * 256;
        const pipeline = this.computePipelines.get(compute?.pipeline);
        require(status === 1 && !extra && !this.pickUse && !this.queue.full &&
            slot?.chunk === chunk && chunk < chunks && tile < tiles && actualTicket === ticket &&
            compute?.op === "C" && pipeline && compute.inputs.length === 1 &&
            compute.inputs[0] === index + 1 && compute.writes === 8 &&
            download?.op === "R" && download.reads === 8 && download.writes === 128,
            "Invalid pick or staging reuse");
        const words = uniform(this.device, [tile, chunk, revision, ticket]);
        const commands = this.device.createCommandEncoder();
        const pass = commands.beginComputePass();
        pass.setPipeline(pipeline);
        pass.setBindGroup(0, bindings(this.device, pipeline, [slot.buffer, this.answer, words]));
        pass.dispatchWorkgroups(1);
        pass.end();
        commands.copyBufferToBuffer(this.answer, 0, this.pickReadback, 0, 16);
        const serial = this.queue.submit(commands);
        slot.last = this.pickUse = serial;
        ++this.copies;
        ++this.binds;
        return { chunk, tile, revision, ticket, serial };
    }

    async collectPick(pick) {
        require(pick.serial === this.pickUse && this.queue.completed >= pick.serial, "Pick not ready");
        await this.pickReadback.mapAsync(GPUMapMode.READ);
        const [chunk, revision, ticket, h] = Array.from(new Uint32Array(this.pickReadback.getMappedRange()));
        this.pickReadback.unmap();
        this.pickUse = 0;
        const expected = this.data[(pick.chunk * tiles + pick.tile) * 4];
        require(chunk === pick.chunk && revision === pick.revision && ticket === pick.ticket && h === expected,
            "Readback was not the original height for this pick");
        const message = new Uint8Array([100, 0, 0, 0, 0, h]);
        new DataView(message.buffer).setUint32(1, revision, true);
        this.controller.send(message);
        const [use, shown] = await this.controller.read(2);
        require((use === 0 || use === 1) && shown === (use ? h : 0), "Invalid Faun selection response");
        return { height: h, accepted: use === 1 };
    }

    async checkImage(capture, names) {
        require(this.queue.completed >= capture.serial, "Image not ready");
        await capture.snapshot.mapAsync(GPUMapMode.READ);
        const pixels = new Uint8Array(capture.snapshot.getMappedRange());
        for (let y = 0; y < 32; ++y) {
            for (let x = 0; x < 32; ++x) {
                const chunk = names[Math.floor(x / 16)];
                const px = Math.floor((x + 0.5) * width / 32);
                const py = Math.floor((y + 0.5) * height / 32);
                const i = (py * width + px) * 4;
                const local = (x + 16) % 32;
                const h = this.data[(chunk * tiles + y * 32 + local) * 4];
                const shade = (0.42 + h / 510) * (h % 44 < 4 ? 0.70 : 1);
                const color = chunk < 0 ? clear.slice(0, 3) : palette[chunk % 3].map((v) => v * shade);
                require(color.every((v, c) => Math.abs(v * 255 - pixels[i + c]) < 1.5) && pixels[i + 3] === 255,
                    `Incorrect color at tile ${x},${y}`);
            }
        }
        let hash = 14695981039346656037n;
        for (const byte of pixels) hash = BigInt.asUintN(64, (hash ^ BigInt(byte)) * 1099511628211n);
        capture.snapshot.unmap();
        capture.snapshot.destroy();
        return hash.toString(16).padStart(16, "0");
    }
}

async function adapterForProbe() {
    require(navigator.gpu, "WebGPU unavailable");
    const adapter = await navigator.gpu.requestAdapter({ forceFallbackAdapter: true }) ??
        await navigator.gpu.requestAdapter();
    require(adapter, "No WebGPU adapter");
    return adapter;
}

async function run() {
    const adapter = await adapterForProbe();
    const device = await adapter.requestDevice();
    const controller = new Controller();
    device.pushErrorScope("validation");
    try {
        const t = await Terrain.open(device, controller);
        await t.apply(await t.frame());
        require((await t.frame()).slot === 255, "Busy staging did not defer upload");
        await t.queue.through(t.queue.last);
        const old = await t.frame();
        await t.apply(old);
        const oldDraw = t.render(old, 97);
        const oldPick = await t.pick(4, 7);
        require(oldPick && await t.pick(4, 8) === null, "Pick slot admitted two requests");
        controller.send([82]);
        const moved = await controller.read(4);
        require(moved[0] === 70 && moved[1] === 1, "Camera did not advance");
        await t.queue.through(t.uploadUse);
        const partial = await t.frame();
        require(partial.slot === 255 && partial.retire === 1 && partial.draw === 4, "Missing partial frame");
        await t.apply(partial);
        const partialDraw = t.render(partial);
        await t.queue.through(oldDraw.serial);
        require((await t.frame()).slot === 255 && !t.reusable(0) && t.slots[0].last === oldPick.serial,
            "Old draw released storage still retained by the pick");
        await t.queue.through(oldPick.serial);
        const settled = await t.frame();
        require(settled.slot === 0 && settled.chunk === 2, "Released slot not reused");
        await t.apply(settled);
        const settledDraw = t.render(settled);
        await t.queue.through(t.uploadUse);
        const stale = await t.collectPick(oldPick);
        require(!stale.accepted, "Faun accepted a stale pick");
        const currentPick = await t.pick(20, 9);
        require(currentPick, "Current pick was not admitted");
        await t.queue.through(currentPick.serial);
        const current = await t.collectPick(currentPick);
        require(current.accepted, "Faun rejected a current pick");
        const images = [
            await t.checkImage(oldDraw, [0, 1]), await t.checkImage(partialDraw, [1, -1]),
            await t.checkImage(settledDraw, [1, 2]),
        ];
        const validation = await device.popErrorScope();
        require(!validation, validation?.message);
        await controller.close();
        return {
            heights: [stale.height, current.height], imageSignatures: images, checkedCells: 3072,
            submissions: t.queue.last, copies: t.copies, inputBindings: t.binds, checkpoints: t.queue.gates,
            fallback: adapter.info.isFallbackAdapter,
        };
    } finally {
        controller.worker.terminate();
        device.destroy();
    }
}

async function interactive(out) {
    const adapter = await adapterForProbe();
    const device = await adapter.requestDevice();
    const controller = new Controller();
    device.addEventListener("uncapturederror", (event) => {
        out.textContent = `FAIL ${event.error.message}`;
    });
    const t = await Terrain.open(device, controller);
    const canvas = document.querySelector("#terrain");
    const context = canvas.getContext("webgpu");
    require(context, "No WebGPU canvas context");
    const captureCanvas = new URL(location.href).searchParams.has("capture");
    const usage = GPUTextureUsage.RENDER_ATTACHMENT | (captureCanvas ? GPUTextureUsage.COPY_SRC : 0);
    context.configure({ device, format: "rgba8unorm", alphaMode: "opaque", usage });
    document.querySelector("#interactive").hidden = false;
    const label = document.querySelector("#picked");
    const keys = { ArrowLeft: 108, ArrowRight: 114, PageUp: 76, PageDown: 82 };
    let key;
    let cursor;
    let pick = null;
    let ticket = 0;
    let needed = true;
    let presented = 0;
    let painting = false;
    let requested = false;
    function wake() {
        requested = true;
        if (painting) return;
        painting = true;
        setTimeout(async () => {
            requested = false;
            try {
                await paint();
            } catch (error) {
                failed(error);
            } finally {
                painting = false;
                if (requested && !out.textContent.startsWith("FAIL")) wake();
            }
        }, 0);
    }
    t.queue.wake = wake;
    window.addEventListener("keydown", (event) => {
        if (!keys[event.key]) return;
        event.preventDefault();
        key = keys[event.key];
        wake();
    });
    canvas.addEventListener("click", (event) => {
        const rect = canvas.getBoundingClientRect();
        const cell = (offset, size) => Math.max(0, Math.min(31, Math.floor(32 * offset / size)));
        cursor = [cell(event.clientX - rect.left, rect.width), cell(event.clientY - rect.top, rect.height)];
        wake();
    });

    async function paint() {
        if (out.textContent.startsWith("FAIL")) return;
        t.queue.poll();
        if (key) {
            controller.send([key]);
            key = undefined;
            await controller.read(4);
            label.textContent = "No pick";
            needed = true;
        }
        if (pick && t.queue.completed >= pick.serial) {
            const result = await t.collectPick(pick);
            if (result.accepted) label.textContent = `Chunk ${pick.chunk}, height ${result.height}`;
            pick = null;
        }
        if (!t.queue.full && (needed || t.slots.some((slot) => slot.chunk === 255))) {
            const frame = await t.frame();
            if (needed || frame.slot !== 255) {
                await t.apply(frame);
                const { snapshot, serial } = t.render(frame, 1, context, captureCanvas);
                const index = ++presented;
                canvas.dataset.chunks = t.slots.map((slot) => slot.chunk).join(",");
                canvas.dataset.colors = "";
                if (snapshot) {
                    t.queue.fences.get(serial).then(async () => {
                        await snapshot.mapAsync(GPUMapMode.READ);
                        const pixels = new Uint8Array(snapshot.getMappedRange());
                        const colors = [4, 20].map((x) => {
                            const px = Math.floor((x + 0.5) * width / 32);
                            const py = Math.floor(5.5 * height / 32);
                            const i = (py * width + px) * 4;
                            return Array.from(pixels.subarray(i, i + 4));
                        });
                        snapshot.unmap();
                        snapshot.destroy();
                        if (index === presented) canvas.dataset.colors = JSON.stringify(colors);
                    }).catch(failed);
                }
                needed = false;
                out.textContent = `READY ${presented}`;
            }
        }
        if (cursor && !pick && !t.queue.full) {
            const [x, y] = cursor;
            cursor = undefined;
            ticket = ticket % 255 + 1;
            pick = await t.pick(x, ticket, y);
        }
    }
    wake();
}

const out = document.querySelector("#out");
function failed(error) { out.textContent = `FAIL ${String(error)}`; }
if (new URL(location.href).searchParams.has("interactive")) {
    interactive(out).catch(failed);
} else {
    run().then((result) => {
        out.textContent = `PASS ${JSON.stringify(result)}`;
    }).catch(failed);
}
