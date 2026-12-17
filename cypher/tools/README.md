# openCypher specification tools

- `tck.py` — parse official Gherkin TCK scenarios and generate Bend proof laws
- `tck_test.py` — unit tests for the generator
- `tck_batch.sh` — generate and verify a bounded TCK batch
- `tck_native.py` — run the generated `Tck_*.bend` scenarios as native binaries (the fast path)
- `spec_check.py` — generate/verify the vendored specification SHA-256 manifest
- `formal_gen.py` — write the case analyses of the Formal*Proof.bend files (`python3 cypher/tools/formal_gen.py cypher`)

Typical workflow:

```sh
python3 -m unittest discover -s cypher/tools -p 'tck_test.py'
python3 cypher/tools/spec_check.py check
cypher/tools/tck_batch.sh 'expressions/precedence/*.feature' 20
python3 cypher/tools/tck_native.py            # all 3,897 scenarios, compiled
```
