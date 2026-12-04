#!/bin/bash
# Usage: compare.sh TAR_BINARY [WORKDIR]
# Builds a three-file world (about 1.4 MB: two gzip batches at one
# worker), archives it with the real tar binary (one worker, as the test
# assumes; the output does not depend on it) and with the core's
# run_create (tests/check.bend), and compares the archives byte for byte.
# Build and runs are bounded by heavy.sh when it is there.
set -eu
BIN=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
HERE=$(cd "$(dirname "$0")" && pwd)
W=${2:-$(mktemp -d)}
HEAVY=$HOME/Software/bend-benchmarks/tools/heavy.sh
run() { if [ -x "$HEAVY" ]; then "$HEAVY" "$@"; else shift 3; "$@"; fi; }
mkdir -p "$W" && cd "$W"
seq 1 100000 > a.txt
head -c 300000 /dev/urandom > b.bin
yes "the quick brown fox jumps over the lazy dog" | head -c 500000 > c.txt
run 200 5000 -- bend "$HERE/check.bend" -o "$W/check.bin"
run 60 2000 -- "$BIN" +RTS --threads 1 -RTS -czf real.tgz a.txt b.bin c.txt
run 60 2000 -- "$BIN" -cf real.tar a.txt b.bin c.txt
run 120 3000 -- "$W/check.bin"
cmp real.tgz pure.tgz && echo "run_create gz == tar -czf ($(wc -c < real.tgz) bytes)"
cmp real.tar pure.tar && echo "run_create == tar -cf ($(wc -c < real.tar) bytes)"
