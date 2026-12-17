#!/bin/sh
# fetch_suites.sh: download external Cypher acceptance suites into a cache
# outside the repository (default ~/.cache/cypher-suites), at the commits
# pinned in spec/external-suites.json. Their files are only read by
# tools/tck.py --features; nothing from them is committed here.
# Needs: gh (GitHub CLI), python3.
set -eu
CACHE="${CYPHER_SUITES:-$HOME/.cache/cypher-suites}"
MANIFEST="$(dirname "$0")/../spec/external-suites.json"
python3 - "$MANIFEST" "$CACHE" <<'PY'
import json, os, subprocess, sys
manifest, cache = sys.argv[1], sys.argv[2]
for suite in json.load(open(manifest))["suites"]:
    out = os.path.join(cache, suite["name"], "features")
    os.makedirs(out, exist_ok=True)
    tree = subprocess.run(["gh", "api", "repos/%s/git/trees/%s?recursive=1" % (suite["repo"], suite["commit"]), "--jq", ".tree[].path"],
                          check=True, capture_output=True, text=True).stdout.split()
    paths = [p for p in tree if p.startswith(suite["path"] + "/") and p.endswith(".feature")]
    for p in paths:
        data = subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.raw", "repos/%s/contents/%s?ref=%s" % (suite["repo"], p, suite["commit"])],
                              check=True, capture_output=True).stdout
        open(os.path.join(out, os.path.basename(p)), "wb").write(data)
    open(os.path.join(cache, suite["name"], "COMMIT"), "w").write(suite["commit"] + "\n")
    print("%s: %d feature files in %s" % (suite["name"], len(paths), out))
PY
