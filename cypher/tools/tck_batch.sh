#!/bin/bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
GLOB="${1:-expressions/precedence/*.feature}"
LIMIT="${2:-20}"

cd "$ROOT"
python3 cypher/tools/tck.py \
  --glob "$GLOB" \
  --limit "$LIMIT" \
  --output cypher/OfficialTckBatch.bend \
  --report cypher/spec/tck-batch-report.json
/Users/macolas/Software/bend-benchmarks/tools/heavy.sh 300 4096 -- \
  bend cypher/OfficialTckBatch.bend --check-only
