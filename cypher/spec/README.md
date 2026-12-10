# Bend Cypher specification bundle

This directory vendors the official openCypher specification artifacts and
adds the formal contract for the Bend implementation.

## Upstream pin

- Repository: `opencypher/openCypher`
- Commit: `677cbafabb8c3c5eed458fd3b1ec0daec8d67d23`
- Resource line: openCypher 9 / 2024.2
- License: Apache-2.0; see `LICENSE` and `NOTICE`

## Official artifacts

- `grammar/openCypher.bnf` — ISO WG3 BNF grammar
- `tck/features/` — official Cucumber TCK feature files
- `tck/graphs/` — named-graph descriptions
- `cip/` — official Cypher Improvement Proposals
- `CIP-PROCESS.adoc` — upstream improvement process

## Bend-specific documents

- `SEMANTICS.md` — formal semantic contract of this implementation
- `CIP-TRACKING.md` — local deviation/proposal register
- `TCK_HARNESS.md` — generated proof-harness contract and commands
- `MANIFEST.sha256` — integrity manifest for 255 vendored upstream files

Verify the vendored artifacts with:

```sh
python3 cypher/tools/spec_check.py check
```
- `SPEC_VERSION.md` — pinned upstream and local compatibility status
- `GRAMMAR_ALIGNMENT.md` — BNF-to-parser implementation register

The Bend implementation is an independent prototype/implementation extension.
It is not approved by the openCypher Implementers Group and must not be
represented as an officially certified openCypher implementation.
