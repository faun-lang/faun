// A synchronous WASI fd_read blocks only this worker. The document can
// continue assembling WebGPU commands and receiving GPU completions.
self.onmessage = async ({ data: mailbox }) => {
    const count = new Int32Array(mailbox, 0, 1);
    const input = new Uint8Array(mailbox, 4);
    const exit = Symbol("WASI exit");
    let cursor = 0;
    let status = 0;
    let memory;

    function move(iovs, iovCount, sizeAt, copy) {
        const view = new DataView(memory.buffer);
        let moved = 0;
        for (let i = 0; i < iovCount; ++i) {
            const address = view.getUint32(iovs + i * 8, true);
            const size = view.getUint32(iovs + i * 8 + 4, true);
            const transferred = copy(new Uint8Array(memory.buffer, address, size));
            moved += transferred;
            if (transferred < size) break;
        }
        view.setUint32(sizeAt, moved, true);
        return 0;
    }

    try {
        const response = await fetch("./terrain.wasm");
        if (!response.ok) throw new Error("Missing terrain.wasm");
        const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {
            wasi_snapshot_preview1: {
                fd_read(fd, iovs, iovCount, read) {
                    if (fd !== 0) return 8; // WASI BADF
                    let size = Atomics.load(count, 0);
                    while (size === 0) {
                        Atomics.wait(count, 0, 0);
                        size = Atomics.load(count, 0);
                    }
                    const moved = move(iovs, iovCount, read, (destination) => {
                        const take = Math.min(size - cursor, destination.length);
                        destination.set(input.subarray(cursor, cursor + take));
                        cursor += take;
                        return take;
                    });
                    if (cursor === size) {
                        cursor = 0;
                        Atomics.store(count, 0, 0);
                    }
                    return moved;
                },
                fd_write(fd, iovs, iovCount, written) {
                    if (fd !== 1) return 8;
                    return move(iovs, iovCount, written, (source) => {
                        const copy = source.slice();
                        self.postMessage(copy, [copy.buffer]);
                        return source.length;
                    });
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
        self.postMessage({ status });
    } catch (error) {
        self.postMessage({ error: String(error) });
    }
};
