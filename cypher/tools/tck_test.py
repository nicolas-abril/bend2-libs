import unittest
from pathlib import Path

import tck


class TckGeneratorTests(unittest.TestCase):
    def test_parses_precedence_scenario(self):
        path = tck.FEATURES / "expressions/precedence/Precedence1.feature"
        scenario = tck.parse_feature(path)[0]
        parsed, reason = tck.parse_scenario(scenario)
        self.assertIsNone(reason)
        self.assertIn("RETURN true OR true XOR true", parsed.query)
        self.assertEqual(parsed.expectation.columns, ["a", "b", "c"])

    def test_parameter_table_has_no_header(self):
        path = tck.FEATURES / "expressions/map/Map2.feature"
        scenario = tck.parse_feature(path)[0]
        parsed, reason = tck.parse_scenario(scenario)
        self.assertIsNone(reason)
        self.assertEqual(parsed.params[0], ("expr", "{name: 'Apa'}"))

    def test_outline_expansion(self):
        path = tck.FEATURES / "expressions/list/List1.feature"
        expanded = tck.expand_scenarios(tck.parse_feature(path))
        names = [scenario.name for scenario in expanded]
        self.assertTrue(any("boolean" in name for name in names))
        self.assertTrue(any("integer" in name for name in names))

    def test_node_and_relationship_values(self):
        self.assertIn("cypher_node_value", tck.value_expr("(:A:B {x: 1})"))
        self.assertIn("cypher_relationship_value", tck.value_expr("[:R {x: 1}]"))
        self.assertIn("cypher_path", tck.value_expr("<(:A)-[:R]->(:B)>"))

    def test_signed_and_special_numeric_values(self):
        self.assertEqual(tck.value_expr("-42"), "A.cypher_negative_integer{42}")
        self.assertEqual(tck.value_expr("-0"), "A.cypher_integer{0}")
        self.assertEqual(tck.value_expr("NaN"), "A.cypher_float{FL.nan()}")
        self.assertEqual(tck.value_expr("1.5"), "A.cypher_float{FL.F64{1073217536, 0}}")
        self.assertEqual(tck.value_expr("-0.5"), "A.cypher_float{FL.F64{3219128320, 0}}")
        self.assertEqual(
            tck.value_expr("4294967296"),
            "A.cypher_wide_integer{False{}, 1, 0}",
        )
        self.assertEqual(
            tck.value_expr("-9223372036854775808"),
            "A.cypher_wide_integer{True{}, 2147483648, 0}",
        )
        with self.assertRaisesRegex(ValueError, "unsupported TCK value"):
            tck.value_expr("9223372036854775808")

    def test_unsigned_side_effect_amount(self):
        path = tck.FEATURES / "clauses/create/Create1.feature"
        parsed, reason = tck.parse_scenario(tck.parse_feature(path)[0])
        self.assertIsNone(reason)
        self.assertEqual(parsed.side_effects["nodes"], (1, 0))

    def test_expected_error_category_is_generated(self):
        path = tck.FEATURES / "expressions/list/List1.feature"
        expanded = tck.expand_scenarios(tck.parse_feature(path))
        parsed = None
        for scenario in expanded:
            candidate, reason = tck.parse_scenario(scenario)
            if candidate is not None and candidate.expected_error is not None:
                parsed = candidate
                break
        self.assertIsNotNone(parsed)
        self.assertIn('Tck.tck_error_is(error, "TypeError")', tck.generate_law(parsed, 0))

    def test_unsupported_temporal_calls_are_skipped(self):
        # string forms are supported; a temporal value built from a map is not (yet)
        path = tck.FEATURES / "expressions/temporal/Temporal1.feature"
        expanded = tck.expand_scenarios(tck.parse_feature(path))
        results = [tck.parse_scenario(scenario) for scenario in expanded]
        self.assertTrue(any(parsed is None and reason == "temporal call semantics are unsupported" for parsed, reason in results))

    def test_star_projection_is_generated(self):
        path = tck.FEATURES / "clauses/return/Return7.feature"
        parsed, reason = tck.parse_scenario(tck.parse_feature(path)[0])
        self.assertIsNone(reason)
        self.assertIsNotNone(parsed)

    def test_control_query_is_generated(self):
        path = tck.FEATURES / "clauses/create/Create2.feature"
        parsed, reason = tck.parse_scenario(tck.parse_feature(path)[3])
        self.assertIsNone(reason)
        self.assertIsNotNone(parsed.control_query)
        self.assertIsNotNone(parsed.control_expectation)
        generated = tck.generate_law(parsed, 0)
        self.assertIn("QE.query_result_db(result)", generated)
        self.assertIn("control_result", generated)

    def test_table_procedure_is_generated(self):
        path = tck.FEATURES / "clauses/call/Call1.feature"
        parsed, reason = tck.parse_scenario(tck.parse_feature(path)[4])
        self.assertIsNone(reason)
        self.assertEqual(len(parsed.procedures), 1)
        self.assertIn("procedure_kind_table", tck.generate_law(parsed, 0))


if __name__ == "__main__":
    unittest.main()
