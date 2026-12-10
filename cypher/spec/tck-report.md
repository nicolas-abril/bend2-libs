# Official TCK harness report

- Upstream commit: `677cbafabb8c3c5eed458fd3b1ec0daec8d67d23`
- Total scenarios: 3897
- Generated proof scenarios: 3531
- Skipped scenarios: 366

Skipped scenarios are listed in `tck-report.json` with explicit reasons.

## Skip reasons

- 299: temporal call semantics are unsupported
- 26: single-scenario checker timeout pending temporal proof optimization
- 10: nested pattern expressions are unsupported
- 10: existential subqueries are unsupported
- 3: unsupported TCK value: NaN
- 2: unknown procedures are unsupported
- 2: procedure implicit arguments are unsupported
- 2: procedure argument coercion is unsupported
- 2: extreme year range exceeds U32 temporal arithmetic
- 1: compile-time delete validation is unsupported
- 1: checker normalization limit on comprehension law (devs/issues/cypher-comprehension-law-check-normalization.md)
- 1: evaluation fuel is insufficient
- 1: compile-time size validation is unsupported
- 1: unsupported TCK value: 1e-305
- 1: unsupported TCK value: -1e-305
- 1: unsupported TCK value: 1e308
- 1: deterministic rand invariant is unsupported
- 1: duration total accessors with large nanosecond values are under investigation
- 1: F32 duration multiply/divide factors are opaque in Bend checker
