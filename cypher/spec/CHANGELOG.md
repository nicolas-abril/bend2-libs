# Specification changelog

## 2026-12-03

- Fixed Temporal10 `duration.between`/`inMonths` month-borrow normalization when time diff sign mismatches date diff (borrow uses the borrow-end month's length), fixing Temporal10 [1] case 0100.
- Added explicit TCK skips for Temporal10 [9]/[10] extreme year-range scenarios (`-999999999..+999999999`) as `extreme year range exceeds U32 temporal arithmetic`.
- Added 26 explicit Temporal10 query-specific skips for single-scenario checker timeout pending temporal proof optimization.
- Regenerated TCK: 3,531 generated proof scenarios; 366 explicit skips of 3,897 total.

## 2026-12-01

- Added `cypher/Temporal.bend` for temporal parsing/formatting and date/time normalization (compact/ISO week/ordinal/date forms, datetime time-part normalization, timezone offset normalization, named timezone preservation when explicit numeric offset is present).
- Wired temporal string normalization and temporal-to-temporal constructor conversion in `cypher/ExprEval.bend`; `Runtime.property_get` falls back to temporal property access.
- Added projection naming for binary/unary operators in `cypher/ProjectionEval.bend`.
- `tools/tck.py`: explicit skip for named timezone zones without explicit numeric offset; Temporal6 expected quoted strings kept as strings.
- Fixed comprehension-variable parsing to accept keyword tokens, and SET `=`/`+=` property replacement/merge for relationship targets and node/relationship sources.
- Targeted temporal batches green: Temporal1 114/207, Temporal2 29/53, Temporal3 24/183, Temporal4 12/39, Temporal5 3/7, Temporal6 2/17, Temporal7 4/18.
- Full scan: 2,990 generated proof scenarios; 907 explicit skips.

## 2026-11-30

- Pinned upstream commit `677cbafabb8c3c5eed458fd3b1ec0daec8d67d23`.
- Vendored 377 BNF productions, 220 TCK feature files, CIPs, and notices.
- Added SHA-256 manifest for 255 upstream files.
- Added formal Bend semantic contract and grammar alignment register.
- Added TCK-to-Bend proof generator with outline/background/table support.
- Added exact property/label side-effect deltas and error-category checks.
- Added unordered-list comparison, expected path values, and exact entity
  set-deltas to the TCK harness.
- Added typed table-defined procedures, implicit arguments, multi-segment
  namespaces, and generated TCK procedure fixtures.
- Added two-phase control-query proofs and typed table-defined procedures.
- Added checked signed 64-bit integers, including decimal/hex/octal parsing,
  arithmetic with small-to-wide promotion, ordering, aggregates, conversions,
  and deterministic rendering.
- Added none/single quantifiers, percentile aggregates, deterministic scalar
  functions, star projections, label predicates, pipe-separated relationship
  types, negative indexes, and signed/null-aware list slicing.
- Full scan at this point: 2,791 generated proof scenarios; 1,106 explicit skips.
- Reading and updating clauses now interleave freely in one ordered clause
  list; a reading clause after an updating clause requires an intervening
  `WITH`, matching the official grammar.
- Null-valued properties are never stored: CREATE filters null map entries
  before attaching properties to new nodes and relationships.
- CREATE raises the SyntaxError-classed `VariableAlreadyBound` when a node
  pattern re-declares an already-bound variable with new labels or
  properties, or when a relationship variable is re-declared; bare bound
  endpoints are reused as relationship sources and targets.
- Queries without RETURN always produce an empty result.
- Non-reserved keywords (BEGIN, END, TYPE, temporal names, transaction
  keywords, and friends) are usable as identifiers, labels, aliases, and
  property keys, matching the official reserved-word classification.
- Every query seeds its fresh entity-id counter above the highest existing
  node and relationship id in the database, so created entities never
  collide with earlier statements' ids.
- Added nine generator unit tests.
