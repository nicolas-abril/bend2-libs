# Local CIP tracking

Local Cypher Implementation Proposals record intentional behavior that is not
fully determined by the upstream corpus or that is deferred.

| ID | Title | Status | Contract |
|---|---|---|---|
| LCIP-0001 | Immutable in-memory runtime | Accepted | Database updates return a new database; no mutation or IO |
| LCIP-0002 | Deterministic created IDs | Accepted | CREATE uses `n0, r0, n1, ...` from the supplied counter |
| LCIP-0003 | First-match MERGE | Accepted | MERGE selects the first match in deterministic graph order |
| LCIP-0004 | Top-level pattern expressions | Accepted | EXISTS/pattern/comprehension work in projection and WHERE |
| LCIP-0005 | Nested scalar pattern expressions | Deferred | Direct scalar evaluator returns `runtime_unsupported_pattern` |
| LCIP-0006 | Procedure registry | Deferred | Public API exposes built-ins; custom handlers use the lower-level API |
| LCIP-0007 | Signed integers | In progress | Checked signed 64-bit small/wide runtime representation |
| LCIP-0008 | Structured temporals | Deferred | String literals/calls parse; maps, components, namespaced functions, arithmetic, and timezones are skipped |
| LCIP-0009 | Official TCK proof harness | In progress | Supported scenarios become kernel-checked laws; skips are reported |
| LCIP-0010 | Deterministic rand | In progress | `rand()` returns `0.0` so proofs and runs remain reproducible |

## Process

1. Open a local proposal with a precise semantic difference.
2. Add positive and negative examples.
3. Add kernel-checked laws.
4. Record upstream TCK scenarios that motivate the change.
5. Mark the proposal accepted only after `--check-only` passes.
