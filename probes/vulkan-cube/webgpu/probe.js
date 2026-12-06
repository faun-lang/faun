const computeSource = `
@group(0) @binding(0) var<storage, read> left: u32;
@group(0) @binding(1) var<storage, read> right: u32;
@group(0) @binding(2) var<storage, read_write> answer: u32;

@compute @workgroup_size(1)
fn main() {
    answer = left + 2u * right;
}
`;

const drawSource = `
@group(0) @binding(0) var<storage, read> answer: u32;

@vertex
fn vertex(@builtin(vertex_index) index: u32) -> @builtin(position) vec4f {
    let points = array(vec2f(-1.0, -1.0), vec2f(3.0, -1.0), vec2f(-1.0, 3.0));
    return vec4f(points[index], 0.0, 1.0);
}

@fragment
fn fragment() -> @location(0) vec4f {
    return vec4f(f32(answer) / 255.0, 0.0, 0.0, 1.0);
}
`;

const width = 65;
const height = 3;
const pixelOffset = 256;
const paddedRow = Math.ceil((width * 4) / 256) * 256;
const readbackSize = pixelOffset + height * paddedRow;

function require(condition, message) {
    if (!condition) throw new Error(message);
}

// The existing Faun WASI target can emit a plan without importing WebGPU.
// This fixture implements only exit and stdout, not a general WASI host.
async function faunBytes() {
    const response = await fetch("./probe.wasm");
    require(response.ok, "Load the probe via the test web server.");
    const bytes = [];
    let memory;
    const exit = Symbol("WASI exit");
    let status = 0;
    const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {
        wasi_snapshot_preview1: {
            fd_write(fd, iovs, count, written) {
                require(fd === 1, "Unexpected WASI output stream");
                const view = new DataView(memory.buffer);
                let size = 0;
                for (let i = 0; i < count; ++i) {
                    const address = view.getUint32(iovs + i * 8, true);
                    const length = view.getUint32(iovs + i * 8 + 4, true);
                    for (const byte of new Uint8Array(memory.buffer, address, length)) {
                        bytes.push(byte);
                    }
                    size += length;
                }
                view.setUint32(written, size, true);
                return 0;
            },
            proc_exit(code) {
                status = code;
                throw exit;
            },
        },
    });
    memory = instance.exports.memory;
    try {
        instance.exports._start();
    } catch (error) {
        if (error !== exit) throw error;
    }
    require(status === 0, `Faun probe exited with ${status}`);
    return bytes;
}

function plans(bytes) {
    let next = 0;
    const take = () => {
        require(next < bytes.length, "Truncated plan");
        return bytes[next++];
    };
    const out = [];
    while (next < bytes.length) {
        require(take() === 3, "Expected compute, draw and readback");
        require(take() === 67, "Missing compute");
        const reads = take();
        const writes = take();
        const pipeline = take();
        require(pipeline === 4 && take() === 2, "Unexpected shader registration");
        const inputs = [take(), take()];
        require(inputs.every((id) => id === 1 || id === 2), "Invalid input slot");
        require(reads === ((1 << inputs[0]) | (1 << inputs[1])) && writes === 8,
            "Binding order disagrees with access");
        require(take() === 68 && take() === 8 && take() === 0, "Invalid draw");
        require(take() === 82 && take() === 8 && take() === 128, "Invalid readback");
        out.push({ inputs });
    }
    require(out.length === 2, "Expected exactly two plans");
    return out;
}

function record(device, shaders, buffers, texture, plan) {
    const stream = device.createCommandEncoder();
    const compute = stream.beginComputePass();
    compute.setPipeline(shaders.compute);
    compute.setBindGroup(0, device.createBindGroup({
        layout: shaders.compute.getBindGroupLayout(0),
        entries: [...plan.inputs, 3].map((slot, binding) => ({
            binding,
            resource: { buffer: buffers[slot] },
        })),
    }));
    compute.dispatchWorkgroups(1);
    compute.end();
    const draw = stream.beginRenderPass({
        colorAttachments: [{
            view: texture.createView(),
            loadOp: "clear",
            clearValue: [0, 0, 0, 1],
            storeOp: "store",
        }],
    });
    draw.setPipeline(shaders.draw);
    draw.setBindGroup(0, device.createBindGroup({
        layout: shaders.draw.getBindGroupLayout(0),
        entries: [{ binding: 0, resource: { buffer: buffers[3] } }],
    }));
    draw.draw(3);
    draw.end();
    const readback = device.createBuffer({
        size: readbackSize,
        usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
    });
    stream.copyBufferToBuffer(buffers[3], 0, readback, 0, 4);
    stream.copyTextureToBuffer({ texture }, {
        buffer: readback, offset: pixelOffset, bytesPerRow: paddedRow,
    }, [width, height]);
    device.queue.submit([stream.finish()]);
    return readback;
}

async function inspect(readback, expected) {
    await readback.mapAsync(GPUMapMode.READ);
    const data = readback.getMappedRange();
    const value = new DataView(data).getUint32(0, true);
    require(value === expected, `Expected answer ${expected}, got ${value}`);
    const bytes = new Uint8Array(data);
    for (let y = 0; y < height; ++y) {
        for (let x = 0; x < width; ++x) {
            const i = pixelOffset + y * paddedRow + x * 4;
            require(bytes[i] === value && bytes[i + 1] === 0 && bytes[i + 2] === 0 && bytes[i + 3] === 255,
                `Unexpected RGBA at ${x},${y} for answer ${value}`);
        }
    }
    readback.unmap();
    readback.destroy();
    return value;
}

async function run() {
    require(navigator.gpu, "WebGPU is unavailable.");
    const adapter = await navigator.gpu.requestAdapter({ forceFallbackAdapter: true }) ??
        await navigator.gpu.requestAdapter();
    require(adapter, "No WebGPU adapter.");
    const device = await adapter.requestDevice();
    device.pushErrorScope("validation");
    const bytes = await faunBytes();
    const response = await fetch("./native.plan");
    require(response.ok, "Missing native reference plan");
    const native = new Uint8Array(await response.arrayBuffer());
    require(bytes.length === native.length && bytes.every((byte, i) => byte === native[i]),
        "Native and Wasm Faun emitted different plans");
    const output = plans(bytes);
    const computeModule = device.createShaderModule({ code: computeSource });
    const drawModule = device.createShaderModule({ code: drawSource });
    const shaders = {
        compute: await device.createComputePipelineAsync({
            layout: "auto", compute: { module: computeModule, entryPoint: "main" },
        }),
        draw: await device.createRenderPipelineAsync({
            layout: "auto",
            vertex: { module: drawModule, entryPoint: "vertex" },
            fragment: { module: drawModule, entryPoint: "fragment", targets: [{ format: "rgba8unorm" }] },
        }),
    };
    const buffers = [null, ...[3, 7, 0].map((value) => {
        const buffer = device.createBuffer({
            size: 4, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
        });
        device.queue.writeBuffer(buffer, 0, new Uint32Array([value]));
        return buffer;
    })];
    const texture = device.createTexture({
        size: [width, height], format: "rgba8unorm",
        usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
    });
    // Reuse the same result buffer and texture, but keep an independent
    // download for each submission. Collect the second one first.
    const first = record(device, shaders, buffers, texture, output[0]);
    const second = record(device, shaders, buffers, texture, output[1]);
    const b = await inspect(second, 13);
    const a = await inspect(first, 17);
    const validation = await device.popErrorScope();
    require(!validation, validation?.message);
    device.destroy();
    const info = adapter.info;
    return {
        results: [a, b], checkedPixels: width * height * 2, paddedRow, nativePlanBytes: bytes.length,
        adapter: info.description || [info.vendor, info.architecture].filter(Boolean).join(" "),
        fallback: info.isFallbackAdapter,
    };
}

const out = document.querySelector("#out");
run().then((result) => {
    out.textContent = `PASS ${JSON.stringify(result)}`;
}).catch((error) => { out.textContent = `FAIL ${String(error)}`; });
