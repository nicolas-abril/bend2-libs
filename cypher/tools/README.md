# openCypher specification tools

- `tck.py` — parse official Gherkin TCK scenarios and generate Bend proof laws
- `tck_test.py` — unit tests for the generator
- `tck_batch.sh` — generate and verify a bounded TCK batch
- `spec_check.py` — generate/verify the vendored specification SHA-256 manifest

Typical workflow:

```sh
python3 -m unittest discover -s cypher/tools -p 'tck_test.py'
python3 cypher/tools/spec_check.py check
cypher/tools/tck_batch.sh 'expressions/precedence/*.feature' 20
```
