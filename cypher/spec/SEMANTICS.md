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

### Patterns in expressions

A pattern `(a)-->(b)` inside an expression is a proposition, not a value (the
grammar's `<boolean primary> ::= <pattern expression> | <predicate>`; TCK
`Pattern1`). An expression `e` has two readings in a graph and a row:

- its truth `T(e)`, read where a condition is tested: every WHERE (a clause's,
  a pattern or list comprehension's, a quantifier's), the operands of NOT, AND,
  OR and XOR wherever those stand, and the WHEN of a CASE without an input;
- its value `V(e)`, read everywhere else: projections, comparison operands,
  function arguments, list items, map values, THEN, ELSE, the input and the WHENs
  of a CASE with an input.

They are defined by:

- `T(pattern)` is true if the pattern has a match in the graph that agrees with
  the row, else false, never null; `V(pattern)` is not defined, and a pattern
  read for its value is a compile-time SyntaxError (UnexpectedSyntax);
- `T(e) = V(e)` for any other `e`, which must be true, false or null;
- `V(NOT e) = not T(e)`, and `V(a AND b) = T(a) and T(b)` in three-valued logic,
  likewise OR and XOR;
- `V(exists(pattern)) = T(pattern)`.

A tested pattern cannot introduce variables (UndefinedVariable). The argument of
`shortestPath` and `allShortestPaths` is a pattern by their own syntax.

Which expressions are valid is said by typing rules, `SpecStatic.bend`
(`HasType(s, a, e, t)`: read as a value, e has type t in scope s;
`IsTest(s, a, e)`: e may be tested), from the TCK's compile-time scenarios;
`StaticTypes.bend` has the tables they read. `Semantic.sx` decides them, proved
in `SpecStaticProof.bend` (`SpecStaticLaws.bend`: accepted with type t exactly
when the rules give type t; refused exactly when no rule gives a type). After
that check the evaluator needs no positions: wherever a pattern is evaluated it
is its truth (`PatternExprEval.bend`). That a valid expression ends in a value of
its type or an error of an explicit list (`SpecStatic.may_fail`) is stated, open,
in `SpecStaticSafeLaws.bend`, and false today in two cases of the matcher: a
pattern inside another pattern's property map, and a property map that names a
node bound later in the same pattern (`SpecStaticTest.bend`).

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
variable-length relationships. No match uses a relationship twice, in any of
the pattern's parts (openCypher 9, Uniqueness). Named patterns bind a path
value. A property map `{k: e}` is the condition `x.k = e` (Cypher's `=`, so
`{x: 1}` finds `1.0`), and it and an inline WHERE may read any variable of the
pattern: each is tested as soon as the row has the variables it reads, or else
once the row is complete. `Spec.bend` states what the matches are, and
`SpecMatchProof.bend` proves the matcher returns them (SpecLaws.match_right).
A property map value or inline WHERE that holds a pattern (`exists(...)`) is
tested, in a MATCH clause, in the clause's WHERE (PatternEval.lift_conditions),
and inside a pattern predicate or comprehension in the same way
(PatternExprEval.pattern_rows), one level deep: a pattern in the conditions
of that pattern is unsupported (each level is one more copy of the evaluator
in compiled code, and two go over the TCK's build limit). The law assumes each
test the matcher finds true, on a match it gives, has a meaning
(`SpecTests.decided`, a Boolean of the pattern, graph, row and parameters):
where Formal.bend leaves a test undefined (two points compared, rand(), ...),
no source says whether a row passes it. A test that reads another variable of
the pattern, or the node's own name, is decided on every match.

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

The goal is one law, `SpecLaws.run_right`: for every query, graph and
parameters, what `run` (the checker, then the evaluator: what
`Api.run_query` does after parsing) gives is right by `SpecQuery.bend`. A
valid query gets an answer it means: its rows, columns and graph after, or a
runtime error it can give; an invalid query is refused. `SpecQuery.bend` gives
the meaning of whole queries as relations, clause by clause; where a clause's
relation is still a `?TODO`, its meaning is not written yet, and the law is
open until it is. The laws below are steps of its proof.

`Formal.bend` is the semantics of every Cypher expression, written from the
sources and not from the evaluator: the TCK first, then openCypher 9, the
adopted CIPs (CIP2016-06-14 for equality and order), and Neo4j where they say
nothing; the rules of Francis et al., "Formal Semantics of the Language Cypher"
(arXiv:1802.09984v2, section 6.1) are its rules for what that paper covers. An
expression's meaning in a row is an outcome (`Outcome.bend`): a value, a runtime
error of a category (TCK names; messages are not specified), or undefined,
where no source says (the list is at the top of `Formal.bend`: comparisons of
byte strings and points, orders the CIP leaves to implementations, slices with
a step, `rand()`, aggregations). Patterns and subqueries are a parameter of the
semantics, as they are of the evaluator: what a pattern matches is the
matcher's, what a subquery yields the clauses'. The operators are in
`FormalEq.bend`, `FormalOrder.bend`, `FormalArith.bend`, `FormalIndex.bend`,
`FormalStrings.bend`; 17 functions in `SpecFunctions.bend`, the others being
still the evaluator's own definition (listed in `Formal.bend`).

`FormalLaws.bend` states that the evaluator's answer is right: the value, or an
error of the category, that the semantics gives, wherever it gives one
(`right`, for any answer to patterns and subqueries; `value_sound`,
`truth_sound`, `complete`); `SpecLaws.value_complete`, `error_complete` and
`error_sound` read it in both directions, so the two are the same function
outside the undefined cases. `FormalProof.bend` proves them by one structural
recursion on the expression (`bend cypher/FormalProof.bend --verdict`), with the
operators' proofs in `Formal{Eq,Order,Arith,Index,Strings,Functions}Proof.bend`
(their case analyses are written by `tools/formal_gen.py`). `FormalTest.bend`
compares the two on about 110,000 expressions as a compiled program. What is valid is in `SpecStatic.bend`: typing rules
written from the TCK's compile-time scenarios, independent of the checker;
`SpecStaticLaws.bend` states, and `SpecStaticProof.bend` proves, that
`Semantic.sx` accepts exactly the expressions they accept.

The other kernel-checked laws prove closed conformance fixtures and focused
algebraic properties. Official TCK scenarios supported by the generator become
additional kernel-checked laws; unsupported scenarios are reported explicitly.
These proofs do not constitute universal correctness or official openCypher
certification.
