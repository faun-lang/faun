#!/bin/sh
# Runs a program on this host: `prototypes/scheduler/run.sh prototypes/scheduler/examples/echo.fn`.
# Builds with the standard library and this folder's host in place of Linux's.
set -e
here=$(cd "$(dirname "$0")" && pwd)
library=$(mktemp -d)
trap 'rm -rf "$library"' EXIT
cp -r "$here/../../library/." "$library"
rm -r "$library/targets/x86_64-linux"
cp -r "$here/host" "$library/targets/x86_64-linux"
FAUN_LIBRARY="$library" "${FAUN:-$here/../../target/release/faun}" "${COMMAND:-run}" "$@"
