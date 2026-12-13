# TCK proof harness

`tools/tck.py` converts supported official TCK scenarios into Bend laws and
runs them through the proven kernel.

## Supported Gherkin subset

- `Scenario` and `Scenario Outline` blocks, including `Examples` substitution
- feature `Background` steps
- `Given an empty graph`, `Given any graph` (the latter starts empty), and the
  two vendored binary-tree named graphs
- setup queries via `having executed`
- parameter tables
- one query via `executing query` and an optional follow-up control query
- ordered or unordered result tables for both query phases
- empty results
- primitive, list, map, node, relationship, and path expected values
- ordered or unordered result tables, including list-element-order-insensitive
  comparison
- table-defined procedures with typed inputs, implicit/explicit arguments,
  output filtering, YIELD, and WHERE
- expected-error category checks
- no-side-effect checks and exact node/relationship/property/label deltas

Named graphs outside the two vendored binary trees, temporal call/map/namespaced
semantics, existential subqueries, nested pattern expressions, unsupported
procedure/validation/fuel forms, expected values outside the runtime's
signed-64 integer or `F32` float ranges, and NaN
scenarios blocked by the filed checker-normalization issue are reported
as skipped.

## Commands

Generator unit tests:

```sh
python3 -m unittest discover -s cypher/tools -p 'tck_test.py'
```

Full corpus scan and generated proof file:

```sh
python3 cypher/tools/tck.py
```

Bounded batch (generates and verifies 20 scenarios):

```sh
cypher/tools/tck_batch.sh 'expressions/precedence/*.feature' 20
```

The default full generation is intentionally large. Use category globs and
`--limit` for iterative proof runs.

Fast path: the generated `Tck_*.bend` files (from `tck.py` above), compiled to native code. Each
group of features becomes one program whose argument picks a scenario; every
scenario runs in its own process. The whole TCK takes about 10 s of runs after
about 8 min of builds (binaries are cached by source hash, so a rerun rebuilds
only what changed), against about 33 min of checking on a cluster.

```sh
python3 cypher/tools/tck_native.py              # all features
python3 cypher/tools/tck_native.py Tck_009      # some
```

It needs LLVM's clang (Apple's crashes on the generated C); see `--help`.
`bend --check-only` stays the reference. Compiled code evaluates eagerly, so
the implementation picks lazily-needed work with `match`, never with
`Bool.pick`/`Bool.and`/`maybe_fold` arguments (those are all evaluated).

## Reports

- `spec/tck-report.json` — machine-readable supported/skipped scenario list
- `spec/tck-report.md` — summary counts

A skip is never treated as a pass. Expected-error scenarios currently prove
the upstream error category, but not the exact phase/detail classification.
