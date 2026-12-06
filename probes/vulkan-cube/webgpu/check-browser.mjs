import { spawn } from "node:child_process";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { join } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";

const [browser, directory] = process.argv.slice(2);
const files = new Map([
    ["/", ["index.html", "text/html"]],
    ["/probe.js", ["probe.js", "text/javascript"]],
    ["/probe.wasm", ["probe.wasm", "application/wasm"]],
    ["/native.plan", ["native.plan", "application/octet-stream"]],
]);
const server = createServer(async (request, response) => {
    try {
        const file = files.get(request.url);
        if (!file) return response.writeHead(404).end();
        response.writeHead(200, { "content-type": file[1] }).end(await readFile(join(directory, file[0])));
    } catch {
        response.writeHead(500).end();
    }
});
await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));

const profile = join(directory, "profile");
const url = `http://127.0.0.1:${server.address().port}/`;
const flags = [
    "--headless", "--enable-unsafe-webgpu", "--use-angle=swiftshader", "--disable-dev-shm-usage",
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
            id, method: "Runtime.evaluate", params: { expression, returnByValue: true },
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
    const result = await eventually(async () => {
        const text = (await evaluate('document.querySelector("#out")?.textContent'))?.result?.value;
        return text?.startsWith("PASS ") || text?.startsWith("FAIL ") ? text : null;
    });
    if (!result.startsWith("PASS ")) throw new Error(result);
    console.log(result);
} catch (error) {
    console.error(error);
    if (log) console.error(log);
    process.exitCode = 1;
} finally {
    socket?.close();
    child.kill();
    server.close();
}
