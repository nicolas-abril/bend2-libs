# Specification version and compatibility

## Upstream

| Item | Value |
|---|---|
| Project | openCypher |
| Repository | `https://github.com/opencypher/openCypher` |
| Pinned commit | `677cbafabb8c3c5eed458fd3b1ec0daec8d67d23` |
| Grammar | `grammar/openCypher.bnf` |
| TCK | `tck/features/**/*.feature` |
| CIPs | `cip/**` |
| Reference line | openCypher 9 / 2024.2 |
| BNF productions | 377 |
| TCK feature files | 220 |

## Local status

| Surface | Status |
|---|---|
| Lexer and core grammar | Implemented; official TCK harness integration in progress |
| Reading clauses | Implemented and locally proven |
| Updating clauses | Implemented and locally proven |
| Expressions and functions | Broad subset; locally proven |
| Pattern expressions | Projection/WHERE level; nested scalar use deferred |
| Procedures | Built-ins exposed; arbitrary registry deferred |
| Transactions | Immutable in-memory snapshots |
| Official TCK | Vendored; 2,791 scenarios generate proof laws; 1,106 explicit skips |
| Official certification | Not claimed |

## Update procedure

1. Pin a new upstream commit and record its hash.
2. Diff grammar, TCK, and CIP changes.
3. Add local CIP entries for intentional deviations.
4. Regenerate the TCK proof harness.
5. Run the harness with `--check-only`.
6. Publish pass/skip counts and unresolved differences.
