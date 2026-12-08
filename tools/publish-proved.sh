#!/bin/sh
# Publishes the proved packages (byte-words, proof-kit, crc32, deflate,
# gzip-frame, ustar) and the tar tool (gralha-tar-tool) of the sibling bend2-tar-demo repo to
# BendHub, dependencies first, each from its PACKAGE.bend (or PROOF.bend)
# so the package carries its code, laws, proofs and effects. Each is staged
# by tools/stage.py into $STAGE, which rewrites the relative imports between
# packages into gralha-<dir>@<version> (tools/versions.txt); a version
# already named on the hub is skipped. --publish checks each package
# locally first, so every publish runs under HEAVY (time and memory caps):
# deflate's check holds about 4.5 GB and the tar tool's (every package
# through its imports) about 6 GB, with a 16 MB stack and JSC told the
# machine has 4 GB, so it collects early. BEND needs a Base with Nat.mod.go
# (bendlang/bend#2173); a bend2 checkout works as BEND="bun <bend2>/main.ts".
#   tools/publish-proved.sh              uses `bend` from PATH
#   TAR_VERSION=0.2.0.0 STAGE=/tmp/stage tools/publish-proved.sh
set -eu
cd "$(dirname "$0")/.."
BEND=${BEND:-bend}
HUB=${BEND_HUB:-https://hub.bend-lang.com}
STAGE=${STAGE:-$(mktemp -d)}
TAR=${TAR:-../bend2-tar-demo}
TAR_VERSION=${TAR_VERSION:-0.2.0.0}
# heavy.sh SECS MB --: each package gets its own memory cap (heavy.sh waits
# for the cap plus a margin to be free, holding the shared lock, so a cap
# far above what a package needs blocks everyone for nothing)
HEAVY=${HEAVY:-$HOME/Software/bend-benchmarks/tools/heavy.sh}
# a package capped at LIGHT_MB or less checks in seconds: it runs under the
# memory limiter alone, without waiting for heavy.sh's machine-wide lock
LIMIT=${LIMIT:-$HOME/Software/supgen-bend/limit}
LIGHT_MB=${LIGHT_MB:-3000}
export BUN_JSC_maxPerThreadStackUsage=${BUN_JSC_maxPerThreadStackUsage:-16777216}
export BUN_JSC_forceRAMSize=${BUN_JSC_forceRAMSize:-4000000000}

python3 tools/stage.py "$STAGE" byte-words:byte-words proof-kit:proof-kit \
  crc32:crc32 deflate:deflate gzip-frame:gzip-frame ustar:ustar "$TAR:tar"

publish() { # dir entry name cap-MB
  if curl -fs "$HUB/name/$3" > /dev/null; then
    echo "named     $3"
    return
  fi
  echo "publishing $3 from $1/$2"
  if [ "$4" -le "$LIGHT_MB" ]; then
    (cd "$STAGE/$1" && $LIMIT 300 "$4" $BEND "$2" --publish "$3")
  else
    (cd "$STAGE/$1" && $HEAVY 900 "$4" -- $BEND "$2" --publish "$3")
  fi
}

ver() { awk -v d="$1" '$1 == d { print $2 }' tools/versions.txt; }

publish byte-words PACKAGE.bend gralha-byte-words@$(ver byte-words) 1500
publish proof-kit PROOF.bend gralha-proof-kit@$(ver proof-kit) 2500
publish crc32 PACKAGE.bend gralha-crc32@$(ver crc32) 2500
publish deflate PACKAGE.bend gralha-deflate@$(ver deflate) 5500
publish gzip-frame PACKAGE.bend gralha-gzip-frame@$(ver gzip-frame) 5500
publish ustar PACKAGE.bend gralha-ustar@$(ver ustar) 3000
publish tar PACKAGE.bend gralha-tar-tool@$TAR_VERSION 6000
