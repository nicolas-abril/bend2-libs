# Grammar alignment register

This register maps the pinned official BNF to the Bend parser. It is a living
compatibility document, not a claim of complete grammar equivalence.

| Official BNF area | Bend implementation | Status |
|---|---|---|
| `program`, `statement block`, `statement` | `ScriptParser.bend` | Partial: query and transaction statements |
| `match statement`, `optional match statement`, `MANDATORY MATCH` | `PatternParser.bend` | Implemented |
| pipe-separated relationship types | `PatternParser.bend` | Implemented |
| label predicates | `ExtendedParser.bend`, `ExprEval.bend` | Implemented |
| `unwind statement` | `QueryParser.bend` | Implemented |
| `with statement`, `return statement` | `QueryParser.bend` | Implemented, including `*` projections |
| reading/update clause interleaving | `QueryParser.bend`, `QueryEval.bend` | Implemented; `WITH` required between update and reading |
| `order by`, `offset`, `limit` | `QueryParser.bend` | Implemented |
| `create statement` | `UpdateParser.bend` | Implemented |
| `merge statement`, `merge action` | `UpdateParser.bend` | Implemented |
| `set statement`, `remove statement` | `UpdateParser.bend` | Implemented: properties, `=` / `+=` maps, labels |
| `delete statement` | `UpdateParser.bend` | Implemented |
| `call procedure statement`, `yield clause` | `ProcedureParser.bend` | Implemented |
| `graph pattern`, `path pattern list` | `PatternParser.bend` (driven by `ExtendedParser.bend`) | Implemented for fixed/bounded variable-length patterns |
| `shortestPath`, `allShortestPaths` | `PatternParser.bend`, `PatternEval.bend` | Implemented (ties: first in match order) |
| GQL path search prefixes (`SHORTEST k`, `ANY`) | — | Deferred |
| pattern predicates and properties | `PatternParser.bend`, `ExtendedParser.bend` | Implemented: full expressions |
| literals and basic expressions | `ExtendedParser.bend` | Broad subset |
| list/map comprehensions, map projection `n{.x, .*}` | `ExtendedParser.bend` | Implemented |
| `CASE` | `ExtendedParser.bend` | Implemented |
| temporal literals and string calls | `ExtendedParser.bend`, `ExprEval.bend` | Implemented |
| temporal maps, components, namespaced functions, arithmetic | `Temporal.bend`, `ExprEval.bend` | Implemented |
| quantifiers | `ExtendedParser.bend` | Implemented |
| `EXISTS { }`, `COUNT { }`, `CALL { }` subqueries | `ExtendedParser.bend`, `QueryParser.bend`, `QueryEval.bend` | Implemented (nesting up to 5 deep); `CALL { } IN TRANSACTIONS` deferred |
| `FOREACH` (Neo4j extension) | `UpdateParser.bend` | Implemented |
| `reduce` | `ExtendedParser.bend`, `ExprEval.bend` | Implemented |
| openCypher 9 function catalogue | `ExprEval.bend`, `ExtraFunctions.bend`, `FloatMath.bend` | Implemented; out-of-domain math is null as the reference says |
| procedure specifications | — | Deferred |
| schema/index/constraint statements | — | Deferred |
| `LOAD CSV`, administration | — | Deferred |

## Alignment procedure

1. Diff the pinned BNF after each upstream update.
2. Add a parser law for every newly implemented production.
3. Add official TCK scenarios for accepted syntax.
4. Record deferred productions explicitly instead of accepting them loosely.
5. Reject unsupported syntax with positioned errors.
