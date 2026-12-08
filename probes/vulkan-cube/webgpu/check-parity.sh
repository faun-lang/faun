#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
./check-terrain.sh | tee "$build/browser.log"
../rust-host/run.sh terrain | tee "$build/native.log"
"${NODE:-node}" --input-type=module - "$build" <<'JS'
import {readFileSync} from "node:fs";
const dir = process.argv[2];
const browser = JSON.parse(readFileSync(`${dir}/browser.log`, "utf8").split("\n")
    .find((line) => line.startsWith("PASS {")).slice(5));
const native = readFileSync(`${dir}/native.log`, "utf8");
const images = native.match(/^image signatures: (.*)$/m)?.[1]?.split(" ");
const work = native.match(/^work: (\d+) submissions, (\d+) copies, (\d+) input buffer bindings, (\d+) scripted fence gates,/m);
const selection = native.match(/^selection: stale chunk 0 height (\d+) ignored, current chunk 2 height (\d+) accepted$/m);
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
if (!same(images, browser.imageSignatures)
    || !same(work?.slice(1).map(Number), [browser.submissions, browser.copies, browser.inputBindings, browser.checkpoints])
    || !same(selection?.slice(1).map(Number), browser.heights)) {
    throw new Error("WebGPU and native terrain fixtures disagree");
}
console.log("PASS WebGPU/native parity: three image signatures, pick decisions, and recorded work match");
JS
