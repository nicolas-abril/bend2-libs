# Formal semantic contract

This document defines the behavior of the Bend Cypher prototype independently
of the official openCypher conformance corpus.

## 1. Data model

A database is an immutable pair of finite lists:

- nodes: `{id, labels, properties}`
- relationships: `{id, kind, start, end, properties}`

IDs, labels, kinds, and property keys are strings. Properties are association
lists. Duplicate property keys are resolved by the first entry in runtime
lookup. Updates preserve deterministic list order.

## 2. Values

Values are null, Boolean, signed 64-bit integer, 32-bit float, string, byte
array, temporal value, point, list, map, node, relationship, or path.
Integers use canonical small values or a checked two-limb wide representation;
arithmetic rejects results outside `[-2^63, 2^63 - 1]`.

Temporal and point values currently carry canonical strings. Bare temporal
literals and string call constructors are parsed, but map constructors,
namespaced temporal functions, component access, arithmetic, and timezone
normalization are outside this contract until the structured temporal subsystem
is implemented.

## 3. Environments and rows

A row is an association list from variable names to values. New bindings
shadow older bindings. A query starts with one row containing no bindings.

## 4. Expressions

Expression evaluation is pure, fuel-bounded, and total.

- Null propagates through arithmetic and comparisons.
- Boolean operators use three-valued logic.
- `AND` and `OR` short-circuit when the left operand determines the result.
- Equality is null-unknown when either operand is null.
- Missing properties evaluate to null.
- Out-of-range indexes evaluate to null; negative indexes count from the end.
- Slice ends are exclusive; negative bounds count from the end, explicit null
  bounds produce null, a zero step is an error, and negative steps are currently
  rejected.
- Functions and aggregates are deterministic; `rand()` currently returns `0.0`.
- `none` is true when no predicate is true; `single` is true when exactly one
  predicate is true. Both ignore null predicate results.

Pattern expressions are evaluated by the query/projection layer. Direct scalar
evaluation of nested pattern expressions is currently rejected.

## 5. Reading pipeline

Reading clauses transform `(database, rows)` in source order:

1. `MATCH` extends each row with pattern bindings.
2. `OPTIONAL MATCH` preserves a row with null bindings when no match exists.
3. `UNWIND` emits one row per list element.
4. `WITH` applies filtering, grouping, aggregation, ordering, and pagination.
5. `CALL` invokes a deterministic procedure and projects yielded variables.
6. `RETURN` produces the final columns and rows.

`UNION` evaluates branches independently and concatenates rows. `UNION`
without `ALL` removes duplicate projected rows.

## 6. Patterns

Pattern matching supports node labels, relationship kinds, directions,
properties, predicates, comma-separated/named parts, and exact or bounded
variable-length relationships. Variable-length paths do not reuse a
relationship within one path. Named patterns bind a path value.

## 7. Updating pipeline

Updating clauses transform `(database, rows, next_id)` in source order.

- `CREATE` instantiates patterns with deterministic IDs `n0, r0, n1, ...`.
- `MERGE` uses the first existing match or creates the pattern.
- `SET`, `REMOVE`, and `DELETE` update the immutable database and refresh row
  bindings for affected entities.
- `DETACH DELETE` removes incident relationships.
- `FOREACH` evaluates updating clauses once per list element with the loop
  variable bound.

A non-detached delete of a node with incident relationships is an error.
Conformance side effects compare node/relationship counts and exact
`(entity, key, value)` property deltas; label deltas count distinct labels.

## 8. Projection

Projection semantics are:

1. Filter by `WHERE`; only true passes.
2. Group by non-aggregate projected expressions when aggregates are present.
3. Evaluate aggregate expressions over each group's source rows.
4. Apply `DISTINCT`.
5. Stable multi-key `ORDER BY`.
6. `SKIP`, then `LIMIT`.

## 9. Transactions

A script is a sequence of query and transaction statements. `BEGIN` pushes an
immutable snapshot. `COMMIT` discards the snapshot and keeps changes.
`ROLLBACK` restores the snapshot. Nested transactions use a stack.

There is no persistence, locking, isolation-level manager, or concurrency.

## 10. Errors and fuel

Every fallible operation returns `eval_error`. Fuel exhaustion is an error.
No operation uses unsafe code, mutation, IO, clocks, or randomness. The TCK
harness maps runtime errors to upstream categories such as `SyntaxError`,
`TypeError`, `ArithmeticError`, and `ParameterMissing`.

## 11. Determinism

For a fixed database, parameters, procedures, and fuel allocation, parsing and
evaluation are deterministic. Unordered query results are compared as sets by
the conformance harness.

## 12. Proof boundary

The kernel-checked laws prove closed conformance fixtures and focused
algebraic properties. Official TCK scenarios supported by the generator become
additional kernel-checked laws; unsupported scenarios are reported explicitly.
These proofs do not constitute universal correctness or official openCypher
certification.
