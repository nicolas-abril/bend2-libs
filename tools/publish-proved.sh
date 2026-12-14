#!/bin/sh
# Publish the eight Gralha Tar dependencies, then the tool and both
# proof packages. Stage relative imports as versioned BendHub names.
# Bend checks every entry before computing BendHub's proof of work.
# A full proof check can take over 15 minutes and 9 GiB on Apple Silicon.
# Set LIBS_ONLY=1 to stop before staging the tool. TAR overrides its path.
#   tools/publish-proved.sh
#   TAR_VERSION=0.3.0.0 STAGE=/tmp/stage tools/publish-proved.sh
set -eu
cd "$(dirname "$0")/.."
BEND=${BEND:-bend}
HUB=${BEND_HUB:-https://hub.bend-lang.com}
STAGE=${STAGE:-$(mktemp -d)}
TAR=${TAR:-../gralha-tar}
if [ "$TAR" = ../gralha-tar ] && [ ! -d "$TAR" ]; then
  TAR=../bend2-tar-demo
fi
TAR_VERSION=${TAR_VERSION:-0.3.0.0}
# heavy.sh SECS MB --: each package gets its own memory cap (heavy.sh waits
# for the cap plus a margin to be free, holding the shared lock, so a cap
# far above what a package needs blocks everyone for nothing)
HEAVY=${HEAVY:-$HOME/Software/bend-benchmarks/tools/heavy.sh}
# a package capped at LIGHT_MB or less checks in seconds: it runs under the
# memory limiter alone, without waiting for heavy.sh's machine-wide lock
LIMIT=${LIMIT:-$HOME/Software/supgen-bend/limit}
LIGHT_MB=${LIGHT_MB:-3000}
export BUN_JSC_maxPerThreadStackUsage=${BUN_JSC_maxPerThreadStackUsage:-33554432}
export BUN_JSC_forceRAMSize=${BUN_JSC_forceRAMSize:-4000000000}

if [ "$(uname -s)" = Darwin ]; then ulimit -s 65520; fi
python3 tools/stage.py "$STAGE" byte-words:byte-words proof-kit:proof-kit \
  u64:u64 posix-at:posix-at crc32:crc32 deflate:deflate gzip-frame:gzip-frame ustar:ustar

publish() { # dir entry name cap-MB
  status=$(curl -sS --retry 3 -o /dev/null -w '%{http_code}' "$HUB/name/$3")
  case "$status" in
    200) echo "named     $3"; return ;;
    404) ;;
    *) echo "BendHub lookup failed for $3 (HTTP $status)" >&2; exit 1 ;;
  esac
  echo "publishing $3 from $1/$2"
  if [ "$4" -le "$LIGHT_MB" ]; then
    (cd "$STAGE/$1" && $LIMIT 900 "$4" $BEND "$2" --publish "$3")
  else
    (cd "$STAGE/$1" && $HEAVY 3600 "$4" -- $BEND "$2" --publish "$3")
  fi
}

ver() { awk -v d="$1" '$1 == d { print $2 }' tools/versions.txt; }

publish byte-words PACKAGE.bend gralha-byte-words@$(ver byte-words) 1500
publish proof-kit PROOF.bend gralha-proof-kit@$(ver proof-kit) 2500
publish u64 PACKAGE.bend gralha-uint64@$(ver u64) 2500
publish posix-at PACKAGE.bend gralha-posix-at@$(ver posix-at) 1500
publish crc32 PACKAGE.bend gralha-crc32@$(ver crc32) 2500
publish deflate PACKAGE.bend gralha-deflate@$(ver deflate) 5500
publish gzip-frame PACKAGE.bend gralha-gzip-frame@$(ver gzip-frame) 5500
publish ustar PACKAGE.bend gralha-ustar@$(ver ustar) 3000
[ "${LIBS_ONLY:-0}" = 1 ] && exit 0
python3 tools/stage.py "$STAGE" "$TAR:tar"
python3 tools/stage-tar.py "$STAGE" "$TAR_VERSION"
publish tar PACKAGE.bend gralha-tar-tool@$TAR_VERSION 2500
publish tar-lemmas PACKAGE.bend gralha-tar-lemmas@$TAR_VERSION 8000
publish tar-proofs PROOF.bend gralha-tar-proofs@$TAR_VERSION 10500
