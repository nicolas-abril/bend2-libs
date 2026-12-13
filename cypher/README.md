# Bend Cypher Prototype

This is a staged implementation targeting the openCypher language surface in
Bend. It is an independent prototype/implementation extension, not an approved
or certified openCypher implementation.

The target is the **entire language surface**, not a private mini-language:

- reading clauses
- updating clauses
- expressions and predicates
- graph patterns and variable-length paths
- projection, sorting, pagination, and aggregation
- unions
- procedures and `YIELD`
- scripts with transaction statements

The implementation is conformance-driven. Each stage adds executable behavior
and laws that prove the behavior on a shared conformance suite. On the shared
machine, run the commands below through
`/Users/macolas/Software/bend-benchmarks/tools/heavy.sh 120 2048 --`.

## Stages

### 1. Complete AST

`Ast.bend`

- Full value model
- Full expression model
- Full pattern model
- Full reading-clause model
- Full updating-clause model
- Query and script model
- Sanity laws proving the AST is inhabited

### 2. Complete token model

`Tokens.bend`

- Every openCypher keyword
- Every symbolic operator
- Identifier, literal, parameter, and EOF token kinds
- Case-insensitive keyword classification
- Checked classification laws

### 3. Complete lexer

`Lexer.bend`

- Whitespace and comments
- Identifiers and escaped identifiers
- Integer and float tokens
- String escapes
- Parameters
- Keywords and symbols
- Source offsets and EOF
- Positioned lexical errors
- Checked lexer laws

### 4. Complete parser

`Parser.bend`

- Token-stream state and positioned errors
- Generic parser sequencing
- Core expression grammar:
  - literals, variables, and parameters
  - property access
  - unary operators
  - precedence-correct binary expressions
- Checked parser laws

`PatternParser.bend`

- Node variables and label lists
- Relationship variables, kinds, directions, and ranges
- Anonymous pattern chains
- Comma-separated patterns
- MATCH and OPTIONAL MATCH
- WHERE expressions
- Checked pattern-parser laws

`QueryParser.bend`

- UNWIND clauses
- WITH and RETURN projections
- DISTINCT and projection WHERE
- ORDER BY, SKIP, LIMIT
- UNION and UNION ALL
- Checked reading-query parser laws

`ExtendedParser.bend`

- Parenthesized, list, map, byte-array, and temporal literals
- Function calls, DISTINCT arguments, and count(*)
- Indexing and openCypher `..` slicing
- CASE and list comprehensions
- all/any quantifiers
- String and null predicates
- Checked extended-expression laws

`UpdateParser.bend`

- CREATE and MERGE actions
- SET properties, variables, static labels, and dynamic label updates
- REMOVE, DELETE, DETACH DELETE, and FOREACH
- Checked updating-clause laws

`ProcedureParser.bend`

- Qualified and unqualified CALL
- YIELD aliases and WHERE
- Checked procedure-call laws

`ScriptParser.bend`

- Query statements
- BEGIN / COMMIT / ROLLBACK with optional TRANSACTION
- Checked script laws

All staged language layers are implemented. `ParserConformance.bend` and
`EndToEndConformance.bend` provide the cross-layer and end-to-end proof corpus.
`Show.bend`, `Order.bend`, and `Projection.bend` provide deterministic
formatting, total value ordering, deduplication, sorting, SKIP, and LIMIT for
the evaluator and conformance reports.

### 5. Read-query evaluator

`PatternEval.bend` proves graph matching for labels, properties, predicates,
directions, comma-separated/named patterns, and exact/bounded variable-length
paths. `ProjectionEval.bend` proves WHERE, grouping, aggregation, DISTINCT,
multi-key ordering, SKIP, and LIMIT. `QueryEval.bend` composes MATCH, OPTIONAL
MATCH, UNWIND, WITH, CALL, RETURN, CREATE, MERGE, SET, REMOVE, DELETE, FOREACH,
and UNION. `PatternCreate.bend` and `UpdateEval.bend` implement deterministic
pattern instantiation and the complete updating-clause state machine.

`PatternExprEval.bend` evaluates EXISTS, pattern expressions, pattern
comprehensions and `shortestPath(...)` expressions, and the values of `EXISTS { }`
/ `COUNT { }` subqueries from the rows QueryEval's hook returns. `ProcedureEval.bend` implements procedure dispatch, YIELD,
WHERE, and deterministic `db.labels` / `db.relationshipTypes` /
`db.propertyKeys` built-ins. `GraphUpdate.bend` and `BasicUpdateEval.bend`
implement immutable property, label, and entity updates. `ScriptEval.bend`
implements nested BEGIN / COMMIT / ROLLBACK snapshots.

`EndToEndConformance.bend` proves parse + evaluate + deterministic rendering
for matches, filters, parameters, aggregates, UNWIND, ordering, unions,
procedures, optional matches, SET, REMOVE, labels, CREATE, MERGE, FOREACH,
DELETE, pattern expressions, and transaction scripts. `Api.bend`
exposes total `parse_query`, `run_query`, `parse_script`, and `run_script`
entry points.

### 6. Updating-query evaluator

- CREATE
- MERGE and merge actions
- SET and REMOVE
- DELETE and DETACH DELETE
- FOREACH
- transactional update semantics
- evaluator laws on conformance fixtures

### 7. Procedures and scripts

- procedure-call semantics
- YIELD
- BEGIN / COMMIT / ROLLBACK scripts
- procedure and script laws

### 8. End-to-end conformance proof

- parse + evaluate + compare against expected results
- no-result and error cases
- deterministic result semantics
- full conformance suite checked by `--check-only`

## Proof scope

The repository currently has 616 implementation laws, including 25 end-to-end
parse/evaluate/render laws. The completed evaluator, parser, runtime, ordering,
lexer, and signed-integer layers pass the Bend checker, as do all other
modules (`bend <module> --check-only`).

This is **not** a proof of all possible openCypher inputs and it is not
official Cypher TCK certification. The laws prove the implemented behavior on
concrete fixtures plus focused algebraic properties. Known boundaries include:

- pattern expressions, `EXISTS (...)` and pattern comprehensions may appear
  anywhere in a WHERE, a projection item, an aggregate argument, an UNWIND
  list or a SET value (inside comprehensions, quantifiers, CASE, maps and
  other pattern comprehensions too); `EXISTS { }`, `COUNT { }` and
  `CALL { }` subqueries (Neo4j 4 syntax: correlated by a leading WITH, unit
  subqueries without RETURN, UNION inside) run through a hook chain that
  nests them up to five deep (`QueryEval.subquery_hook_1..5`); `CALL { } IN
  TRANSACTIONS` is not supported
- `shortestPath(...)` / `allShortestPaths(...)` match every path and keep,
  per pair of ends, the least ones that pass the MATCH's WHERE; among equally
  short paths `shortestPath` keeps the first in match order
- floats are IEEE binary64 implemented in Bend (`Float64.bend`), so float
  laws reduce in the checker
- `Api.bend` exposes deterministic built-in procedures, not arbitrary custom
  procedure registries
- the runtime is immutable and in-memory; there is no persistence, locking, or
  concurrent transaction manager
- temporal values are structured (`Temporal.bend`); named time zones carry the
  tz-database rules only for the zones the TCK uses (Europe/Stockholm and
  Berlin, Europe/London, America/New_York, Pacific/Honolulu, Australia/Eucla,
  UTC) and the years around them; the statement clock is fixed at
  1970-01-01T00:00Z; negative slice steps are rejected; `rand()` is a
  deterministic function of the row (a hash of its bindings, in [0.25, 1)),
  so laws stay checkable
- parser/error behavior outside the conformance corpus is not exhaustively
  proven

## Official specification integration

`cypher/spec/` vendors the pinned openCypher grammar, 220 TCK feature files,
CIPs, and license notices. `spec/SEMANTICS.md` is the formal contract for this
Bend implementation, and `spec/GRAMMAR_ALIGNMENT.md` records implemented and
deferred BNF areas. Verify the 255 vendored files with
`python3 cypher/tools/spec_check.py check`.

`cypher/tools/tck.py` generates kernel-checked Bend laws directly from
official scenarios. A full corpus scan generates all 3,897 scenarios with no
skips, and every one passes: each scenario was checked as its own file with
`bend <file> --check-only` (Bend 2.0.40). Expected-error scenarios pass only
when the query fails with the expected error category (compile-time errors
come from `Semantic.bend`, which runs before evaluation). Reading and updating clauses interleave
freely, with `WITH` required between an updating clause and a following
reading clause.

The same scenarios also run as native binaries, the fast path (about 10 s
of runs for all 3,897 after the builds; see `spec/TCK_HARNESS.md`):

```sh
python3 cypher/tools/tck_native.py
```

Run a bounded proof batch:

```sh
cypher/tools/tck_batch.sh 'expressions/precedence/*.feature' 5
```

The JSON/Markdown report under `cypher/spec/tck-report.*` lists every
supported and skipped scenario. Generator unit tests and the vendored-file
manifest check both pass. This is TCK integration, not official certification.

## User flow

The current interface is a Bend library, not a CLI or server:

1. Build a `Runtime.CypherDatabase` and an optional parameter association list.
2. Call `Api.parse_query(text)` or `Api.run_query(text, db, params)`.
3. Inspect `Runtime.eval_ok{CypherQueryResult}` or `Runtime.eval_error{error}`.
4. Use `ResultShow.show_query_result` for deterministic text rendering.
5. For transactions, call `Api.run_script(text, db, params)`; it returns the
   committed/rolled-back immutable database.

`cypher/Example.bend` is a runnable end-to-end example:

```sh
bend cypher/Example.bend
```

## Current status

Stages 1 through 4 are complete and checked. The parser layers all pass the
proven kernel:

```sh
bend cypher/Ast.bend --check-only
bend cypher/Tokens.bend --check-only
bend cypher/Lexer.bend --check-only
bend cypher/Parser.bend --check-only
bend cypher/ExtendedParser.bend --check-only
bend cypher/PatternParser.bend --check-only
bend cypher/PatternExprParser.bend --check-only
bend cypher/UpdateParser.bend --check-only
bend cypher/ProcedureParser.bend --check-only
bend cypher/QueryParser.bend --check-only
bend cypher/ScriptParser.bend --check-only
bend cypher/ParserConformance.bend --check-only
bend cypher/Show.bend --check-only
bend cypher/Order.bend --check-only
bend cypher/Projection.bend --check-only
bend cypher/Runtime.bend --check-only
bend cypher/ExprEval.bend --check-only
bend cypher/ExprConformance.bend --check-only
bend cypher/PatternEval.bend --check-only
bend cypher/PatternCreate.bend --check-only
bend cypher/PatternExprEval.bend --check-only
bend cypher/ProjectionEval.bend --check-only
bend cypher/QueryEval.bend --check-only
bend cypher/ProcedureEval.bend --check-only
bend cypher/GraphUpdate.bend --check-only
bend cypher/BasicUpdateEval.bend --check-only
bend cypher/UpdateEval.bend --check-only
bend cypher/ScriptEval.bend --check-only
bend cypher/ResultShow.bend --check-only
bend cypher/Fixtures.bend --check-only
bend cypher/Api.bend --check-only
bend cypher/EndToEndConformance.bend --check-only
```

All staged language layers and the end-to-end conformance corpus pass the
proven kernel with `--check-only`.
