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

A scenario the generator cannot express (a named graph outside the two
vendored binary trees, an unsupported procedure, validation or fuel form) is
reported as skipped, with its reason. At the vendored commit none is: all
3,897 scenarios become laws.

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
about 7.5 min of builds (binaries are cached by source hash, so a rerun rebuilds
only what changed), against about 26 min of checking on a cluster (some
14,000 s of checker time in all).

A build is one program at a time by default: `bend` takes about 5 GB on a
400-scenario program and clang about 5.5 GB after it, so the ten builds fit a
5.5 GB cap in sequence (`--builds N` runs N at once where memory allows).
`BUN_JSC_forceRAMSize=3000000000` in the environment keeps `bend` near 3.5 GB
for a few seconds more per program.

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
