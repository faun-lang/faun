#!/usr/bin/env -S node --no-warnings --single-threaded --stack-size=120000
// Runs a WebAssembly program with its arguments. Unlike `wasmtime`, this gives back every
// exit status, and a deep recursion ends like that of a native program. Run
// `ulimit -s 130000` first, because Node uses as much of the stack as it's told.
// With more threads, Node 22 sometimes crashes when a program asks for memory.
import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";

const [path, ...args] = process.argv.slice(2);
const wasi = new WASI({
  version: "preview1",
  args: [path, ...args],
  env: process.env,
  preopens: { ".": "." },
});
const module = new WebAssembly.Module(readFileSync(path));
const instance = new WebAssembly.Instance(module, wasi.getImportObject());
try {
  process.exitCode = wasi.start(instance);
} catch (error) {
  if (!(error instanceof RangeError)) throw error;
  console.error("stack overflow");
  process.exitCode = 3;
}
