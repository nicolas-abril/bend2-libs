# Official TCK harness report

- Upstream commit: `677cbafabb8c3c5eed458fd3b1ec0daec8d67d23`
- Total scenarios: 3897
- Generated proof scenarios: 3866
- Skipped scenarios: 31

Skipped scenarios are listed in `tck-report.json` with explicit reasons.

## Skip reasons

- 10: nested pattern expressions are unsupported
- 10: existential subqueries are unsupported
- 2: unknown procedures are unsupported
- 2: procedure implicit arguments are unsupported
- 2: procedure argument coercion is unsupported
- 1: compile-time delete validation is unsupported
- 1: checker normalization limit on comprehension law (devs/issues/cypher-comprehension-law-check-normalization.md)
- 1: evaluation fuel is insufficient
- 1: compile-time size validation is unsupported
- 1: deterministic rand invariant is unsupported
