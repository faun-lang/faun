import { spawn } from "node:child_process";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { join } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";

const [browser, directory, page = "/"] = process.argv.slice(2);
const files = new Map([
    ["/", ["index.html", "text/html"]],
    ["/probe.js", ["probe.js", "text/javascript"]],
    ["/probe.wasm", ["probe.wasm", "application/wasm"]],
    ["/native.plan", ["native.plan", "application/octet-stream"]],
    ["/terrain.html", ["terrain.html", "text/html"]],
    ["/terrain.js", ["terrain.js", "text/javascript"]],
    ["/terrain-worker.js", ["terrain-worker.js", "text/javascript"]],
    ["/terrain.wasm", ["terrain.wasm", "application/wasm"]],
]);
const server = createServer(async (request, response) => {
    try {
        const file = files.get(new URL(request.url, "http://127.0.0.1").pathname);
        if (!file) return response.writeHead(404).end();
        const body = await readFile(join(directory, file[0]));
        response.writeHead(200, {
            "content-type": file[1],
            "cross-origin-opener-policy": "same-origin",
            "cross-origin-embedder-policy": "require-corp",
        }).end(body);
    } catch {
        response.writeHead(500).end();
    }
});
await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));

const profile = join(directory, "profile");
const url = `http://127.0.0.1:${server.address().port}${page}`;
const gpuFlags = process.env.CHROME_GPU_FLAGS?.split(/\s+/).filter(Boolean) ?? [
    "--use-angle=swiftshader", "--use-vulkan=swiftshader", "--enable-features=Vulkan", "--disable-vulkan-surface",
];
const flags = [
    "--headless", "--enable-unsafe-webgpu", "--disable-dev-shm-usage", ...gpuFlags,
    "--remote-debugging-address=127.0.0.1", "--remote-debugging-port=0", `--user-data-dir=${profile}`,
];
if (process.env.CHROME_NO_SANDBOX === "1") flags.push("--no-sandbox");
const child = spawn(browser, [...flags, url], { stdio: ["ignore", "ignore", "pipe"] });
let log = "";
let spawnError;
child.on("error", (error) => { spawnError = error; });
child.stderr.on("data", (bytes) => { log = (log + bytes).slice(-10000); });
let socket;

async function eventually(check) {
    const until = Date.now() + 15000;
    let last;
    while (Date.now() < until) {
        if (spawnError) throw spawnError;
        if (child.exitCode !== null) throw new Error(`Chromium exited with ${child.exitCode}`);
        try {
            const result = await check();
            if (result) return result;
        } catch (error) {
            last = error;
        }
        await sleep(100);
    }
    throw new Error(`Browser fixture timed out${last ? `: ${last}` : ""}`);
}

let next = 1;
const pending = new Map();
function evaluate(expression) {
    const id = next++;
    return new Promise((resolve, reject) => {
        const timeout = setTimeout(() => {
            pending.delete(id);
            reject(new Error("DevTools did not answer"));
        }, 3000);
        pending.set(id, (result) => {
            clearTimeout(timeout);
            resolve(result);
        });
        socket.send(JSON.stringify({
            id, method: "Runtime.evaluate", params: { expression, returnByValue: true, awaitPromise: true },
        }));
    });
}

try {
    const target = await eventually(async () => {
        const [port] = (await readFile(join(profile, "DevToolsActivePort"), "utf8")).split("\n");
        const tabs = await (await fetch(`http://127.0.0.1:${port}/json/list`)).json();
        return tabs.find((tab) => tab.type === "page" && tab.url === url)?.webSocketDebuggerUrl;
    });
    socket = new WebSocket(target);
    await new Promise((resolve, reject) => {
        socket.addEventListener("open", resolve, { once: true });
        socket.addEventListener("error", reject, { once: true });
    });
    socket.addEventListener("message", ({ data }) => {
        const message = JSON.parse(data);
        pending.get(message.id)?.(message.result);
        pending.delete(message.id);
    });
    async function read(expression) {
        const result = await evaluate(expression);
        if (result?.exceptionDetails) throw new Error(result.exceptionDetails.text || "Browser expression failed");
        return result?.result?.value;
    }
    async function waitFor(check) {
        const result = await eventually(async () => {
            const status = await read('document.querySelector("#out")?.textContent');
            if (status?.startsWith("FAIL ")) return { error: status };
            return check(status);
        });
        if (result.error) throw new Error(result.error);
        return result;
    }
    if (new URL(url).searchParams.has("interactive")) {
        await waitFor(async (status) => status?.startsWith("READY ") &&
            await read('document.querySelector("canvas").dataset.chunks') === "0,1");
        const click = (x, y) => read(`
            (() => {
                const canvas = document.querySelector("canvas");
                const r = canvas.getBoundingClientRect();
                canvas.dispatchEvent(new MouseEvent("click", {
                    clientX: r.left + (${x} + 0.5) * r.width / 32,
                    clientY: r.top + (${y} + 0.5) * r.height / 32,
                }));
            })()
        `);
        const canvasColor = async (index, expected) => {
            const raw = await read('document.querySelector("canvas").dataset.colors');
            if (!raw) return false;
            const pixel = JSON.parse(raw)[index];
            return pixel?.[3] === 255 && expected.every((v, i) => Math.abs(v - pixel[i]) <= 2);
        };
        await waitFor(() => canvasColor(0, [29, 139, 63]));
        await click(4, 5);
        await waitFor(async () => await read('document.querySelector("#picked").textContent') === "Chunk 0, height 143");
        await read('window.dispatchEvent(new KeyboardEvent("keydown", { key: "PageDown" }))');
        await waitFor(async () => await read('document.querySelector("canvas").dataset.chunks') === "2,1");
        await waitFor(() => canvasColor(1, [30, 83, 141]));
        await click(20, 5);
        await waitFor(async () => await read('document.querySelector("#picked").textContent') === "Chunk 2, height 83");
        console.log("PASS interactive WebGPU canvas: rendered and picked chunk 0 (143), scrolled, rendered and picked chunk 2 (83)");
    } else {
        const result = await waitFor((status) => status?.startsWith("PASS ") ? { status } : null);
        console.log(result.status);
    }
} catch (error) {
    console.error(error);
    if (socket?.readyState === WebSocket.OPEN) {
        try {
            const diagnostic = await evaluate('({status: document.querySelector("#out")?.textContent, chunks: document.querySelector("canvas")?.dataset.chunks, picked: document.querySelector("#picked")?.textContent})');
            console.error("Page state:", diagnostic?.result?.value);
        } catch { /* The browser may already have exited. */ }
    }
    if (log) console.error(log);
    process.exitCode = 1;
} finally {
    socket?.close();
    child.kill();
    server.close();
}
