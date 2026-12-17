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

Values are null, Boolean, signed 64-bit integer, IEEE binary64 float, string,
byte array, temporal value, point, list, map, node, relationship, or path.
An integer is one two's-complement 64-bit word (`Word64.bend`, two 32-bit
halves); arithmetic rejects results outside `[-2^63, 2^63 - 1]`. Floats are
binary64 implemented in Bend (`Float64.bend`).

Temporal values are structured (`Temporal.bend`): date, time, local time,
local datetime, datetime and duration, each with its components. A point
carries a canonical string.

## 3. Environments and rows

A row is an association list from variable names to values. New bindings
shadow older bindings. A query starts with one row containing no bindings.

## 4. Expressions

Expression evaluation is pure and total: a structural recursion on the expression.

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

1. Group by non-aggregate projected expressions when aggregates are present.
2. Evaluate the projected expressions, aggregates over each group's source rows.
3. Apply `DISTINCT` (the first of equal rows stays).
4. Stable multi-key `ORDER BY`.
5. `SKIP`, then `LIMIT`.
6. `WITH` only: filter the rows left by `WHERE`; only true passes.

This is the order in which the grammar writes them: `WITH <return statement
body> [<order by and page clause>] [<where clause>]`. `RETURN` has no `WHERE`,
and a `WHERE` before `ORDER BY`, `SKIP` or `LIMIT` is a syntax error. So
`WITH n ORDER BY n.x LIMIT 3 WHERE n.x > 1` takes three rows, then filters
them. `WHERE` sees what `ORDER BY` sees: the projected names first, then the
incoming variables; after `DISTINCT` or an aggregation, only the projected
names and expressions. `ProjectionEvalLaws.bend` proves, for every
projection, that its rows are the filter of the rows of the same projection
without the `WHERE`, errors included (`projection_where_filters_last`).

## 9. Transactions

A script is a sequence of query and transaction statements. `BEGIN` pushes an
immutable snapshot. `COMMIT` discards the snapshot and keeps changes.
`ROLLBACK` restores the snapshot. Nested transactions use a stack.

There is no persistence, locking, isolation-level manager, or concurrency.

## 10. Errors and termination

Every fallible operation returns `eval_error`. The evaluators of queries and
expressions take no fuel: they are structural recursions on the query, the
rows and the values. A variable-length path is bounded by the number of
relationships in the graph (a path uses each at most once) and a sort by the
number of rows. Subqueries nest up to 5 deep; a deeper one is an error.
No operation uses unsafe code, mutation, IO, clocks, or randomness. The TCK
harness maps runtime errors to upstream categories such as `SyntaxError`,
`TypeError`, `ArithmeticError`, and `ParameterMissing`.

## 11. Determinism

For a fixed database, parameters, and procedures, parsing and
evaluation are deterministic. Unordered query results are compared as sets by
the conformance harness.

## 12. Proof boundary

`Formal.bend` is the semantics of expressions written from the published
definition (Francis et al., "Formal Semantics of the Language Cypher",
arXiv:1802.09984v2, section 6.1) and not from the evaluator. `FormalLaws.bend`
states, for every expression, database, record and parameters, that the
evaluator returns each value that semantics defines; `FormalProof.bend` proves
it (`bend cypher/FormalProof.bend --verdict`). It covers values, variables,
function calls (the arguments' values, in order, given to the evaluator's own
function table: the paper leaves the functions open), NOT, OR, AND, XOR, IS NULL, IS NOT NULL, STARTS WITH, ENDS WITH, CONTAINS, the orderings `<`, `<=`, `>`, `>=` on integers
and on strings, explicit lists, explicit maps (a
repeated key keeps its last occurrence, as the paper says), and `e.k` (a node's or relationship's properties are read from
the value, as it was when read from the graph). Also list indexing `e[e']` and slices without
a step, for lists shorter than 2^32 elements (the evaluator counts a list's
length in 32 bits). And `=`, `<>` and IN (three-valued, on integers,
strings, Booleans, identifiers, lists, maps and paths; floats and other types
are left undefined). Not yet: the clauses.
`FormalTest.bend` runs the same comparison on
1,677,662 expressions as a compiled program.

The other kernel-checked laws prove closed conformance fixtures and focused
algebraic properties. Official TCK scenarios supported by the generator become
additional kernel-checked laws; unsupported scenarios are reported explicitly.
These proofs do not constitute universal correctness or official openCypher
certification.
