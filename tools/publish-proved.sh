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
#   TAR_VERSION=0.1.0.0 STAGE=/tmp/stage tools/publish-proved.sh
set -eu
cd "$(dirname "$0")/.."
BEND=${BEND:-bend}
HUB=${BEND_HUB:-https://hub.bend-lang.com}
STAGE=${STAGE:-$(mktemp -d)}
TAR=${TAR:-../bend2-tar-demo}
TAR_VERSION=${TAR_VERSION:-0.1.0.0}
HEAVY=${HEAVY:-$HOME/Software/bend-benchmarks/tools/heavy.sh 900 6000 --}
export BUN_JSC_maxPerThreadStackUsage=${BUN_JSC_maxPerThreadStackUsage:-16777216}
export BUN_JSC_forceRAMSize=${BUN_JSC_forceRAMSize:-4000000000}

python3 tools/stage.py "$STAGE" byte-words:byte-words proof-kit:proof-kit \
  crc32:crc32 deflate:deflate gzip-frame:gzip-frame ustar:ustar "$TAR:tar"

publish() { # dir entry name
  if curl -fs "$HUB/name/$3" > /dev/null; then
    echo "named     $3"
    return
  fi
  echo "publishing $3 from $1/$2"
  (cd "$STAGE/$1" && $HEAVY $BEND "$2" --publish "$3")
}

ver() { awk -v d="$1" '$1 == d { print $2 }' tools/versions.txt; }

publish byte-words PACKAGE.bend gralha-byte-words@$(ver byte-words)
publish proof-kit PROOF.bend gralha-proof-kit@$(ver proof-kit)
for d in crc32 deflate gzip-frame ustar; do
  publish $d PACKAGE.bend gralha-$d@$(ver $d)
done
publish tar PACKAGE.bend gralha-tar-tool@$TAR_VERSION
