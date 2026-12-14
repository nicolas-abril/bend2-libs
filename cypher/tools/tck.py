#!/usr/bin/env python3
"""Generate kernel-checked Bend laws from the official openCypher TCK.

The generator intentionally supports a well-defined Gherkin subset. Unsupported
scenarios are reported explicitly instead of being silently ignored.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "spec"
FEATURES = SPEC / "tck" / "features"
UPSTREAM_COMMIT = "677cbafabb8c3c5eed458fd3b1ec0daec8d67d23"

def strip_cypher_strings(text: str) -> str:
    return re.sub(r"'(?:''|[^'])*'", "", text)


EXISTENTIAL_SUBQUERY_RE = re.compile(r"\bexists\s*\{", re.IGNORECASE)

UNSUPPORTED_TCK_LINES: dict[tuple[str, int], str] = {
}


def has_unsupported_projection(text: str) -> bool:
    code = strip_cypher_strings(text)
    return bool(EXISTENTIAL_SUBQUERY_RE.search(code))


def unsupported_scenario_reason(
    scenario: Scenario,
    query: str,
    control_query: str | None,
    setup: list[str],
) -> str | None:
    if not scenario.path.is_relative_to(FEATURES):
        return None  # an external suite (--features): no TCK skip list applies
    relative = scenario.path.relative_to(FEATURES)
    return UNSUPPORTED_TCK_LINES.get((str(relative), scenario.line))


@dataclass
class Step:
    keyword: str
    text: str
    doc: list[str] = field(default_factory=list)
    table: list[list[str]] = field(default_factory=list)


@dataclass
class Scenario:
    feature: str
    name: str
    path: Path
    line: int
    steps: list[Step] = field(default_factory=list)
    outline: bool = False
    examples: bool = False


@dataclass
class ProcedureSpec:
    namespace: str | None
    name: str
    input_names: list[str]
    input_types: list[str]
    output_names: list[str]
    output_types: list[str]
    header: list[str]
    rows: list[list[str]]


@dataclass
class ResultExpectation:
    columns: list[str] = field(default_factory=list)
    rows: list[list[str]] = field(default_factory=list)
    in_order: bool = False
    empty: bool = False
    ignore_list_order: bool = False


@dataclass
class ParsedScenario:
    scenario: Scenario
    query: str
    setup: list[str]
    params: list[tuple[str, str]]
    expectation: ResultExpectation
    expected_error: tuple[str, str, str] | None
    side_effects: dict[str, tuple[int, int]]
    no_side_effects: bool
    procedures: list[ProcedureSpec] = field(default_factory=list)
    control_query: str | None = None
    control_expectation: ResultExpectation | None = None


def split_table_row(line: str) -> list[str]:
    body = line.strip()
    if not (body.startswith("|") and body.endswith("|")):
        return []
    # Gherkin cell escapes: \| is a bar, \\ a backslash, \n a newline
    cells: list[str] = []
    cell = ""
    i = 1
    while i < len(body) - 1:
        c = body[i]
        if c == "\\" and i + 1 < len(body) - 1 and body[i + 1] in "|\\n":
            nxt = body[i + 1]
            cell += {"|": "|", "\\": "\\", "n": "\n"}[nxt]
            i += 2
            continue
        if c == "|":
            cells.append(cell.strip())
            cell = ""
        else:
            cell += c
        i += 1
    cells.append(cell.strip())
    return cells


def parse_feature(path: Path) -> list[Scenario]:
    scenarios: list[Scenario] = []
    current: Scenario | None = None
    current_step: Step | None = None
    in_doc = False
    doc_lines: list[str] = []
    feature_name = path.stem
    background_steps: list[Step] = []
    in_background = False

    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if in_doc:
            if raw.strip() == '"""':
                assert current_step is not None
                current_step.doc = doc_lines
                in_doc = False
                doc_lines = []
            else:
                doc_lines.append(raw)
            continue

        stripped = raw.strip()
        if stripped.startswith("Feature:"):
            feature_name = stripped.split(":", 1)[1].strip()
            background_steps = []
            in_background = False
            continue
        if stripped.startswith("Background:"):
            in_background = True
            current = None
            current_step = None
            continue
        if stripped.startswith("Scenario:"):
            current = Scenario(feature_name, stripped.split(":", 1)[1].strip(), path, line_no, steps=list(background_steps))
            scenarios.append(current)
            current_step = None
            in_background = False
            continue
        if stripped.startswith("Scenario Outline:"):
            current = Scenario(
                feature_name,
                stripped.split(":", 1)[1].strip(),
                path,
                line_no,
                steps=list(background_steps),
                outline=True,
            )
            scenarios.append(current)
            current_step = None
            in_background = False
            continue
        if stripped.startswith("Examples:"):
            if current is not None:
                current.examples = True
                current_step = Step("Examples", "Examples:")
                current.steps.append(current_step)
            else:
                current_step = None
            continue
        if current is None and not in_background:
            continue
        if stripped == '"""':
            assert current_step is not None
            in_doc = True
            doc_lines = []
            continue
        if stripped.startswith("|"):
            cells = split_table_row(raw)
            if current_step is not None:
                current_step.table.append(cells)
            continue
        match = re.match(r"^\s*(Given|When|Then|And|But)\s+(.*)$", raw)
        if match:
            current_step = Step(match.group(1), match.group(2).strip())
            if in_background:
                background_steps.append(current_step)
            elif current is not None:
                current.steps.append(current_step)
            continue

    return scenarios


def substitute(text: str, values: dict[str, str]) -> str:
    return re.sub(r"<([A-Za-z_][A-Za-z0-9_ ]*)>", lambda match: values.get(match.group(1), match.group(0)), text)


def expand_scenarios(scenarios: list[Scenario]) -> list[Scenario]:
    expanded: list[Scenario] = []
    for scenario in scenarios:
        if not scenario.outline:
            expanded.append(scenario)
            continue
        tables = [step.table for step in scenario.steps if step.keyword == "Examples" and step.table]
        for table in tables:
            if not table:
                continue
            header = table[0]
            for row in table[1:]:
                if len(row) != len(header):
                    continue
                values = dict(zip(header, row))
                steps = [
                    Step(
                        step.keyword,
                        substitute(step.text, values),
                        [substitute(line, values) for line in step.doc],
                        [[substitute(cell, values) for cell in cells] for cells in step.table],
                    )
                    for step in scenario.steps
                    if step.keyword != "Examples"
                ]
                expanded.append(
                    Scenario(
                        substitute(scenario.feature, values),
                        substitute(scenario.name, values),
                        scenario.path,
                        scenario.line,
                        steps,
                        False,
                        False,
                    )
                )
    return expanded


def step_payload(step: Step) -> str:
    if step.doc:
        return "\n".join(step.doc).strip()
    if ":" in step.text:
        return step.text.split(":", 1)[1].strip()
    return ""


def parse_procedure_spec(step: Step) -> ProcedureSpec:
    match = re.match(
        r"^there exists a procedure ([A-Za-z_][A-Za-z0-9_.]*)\((.*?)\)\s*::\s*\((.*?)\)\s*:",
        step.text,
    )
    if match is None:
        raise ValueError("malformed procedure declaration")
    qualified, raw_inputs, raw_outputs = match.groups()

    def parameters(raw: str) -> list[tuple[str, str]]:
        result = []
        for item in raw.split(","):
            item = item.strip()
            if not item:
                continue
            if "::" not in item:
                raise ValueError("malformed procedure parameter")
            name, type_name = item.split("::", 1)
            result.append((name.strip(), type_name.strip().upper()))
        return result

    inputs = parameters(raw_inputs)
    outputs = parameters(raw_outputs)
    table = step.table
    header = table[0] if table else []
    rows = table[1:] if table else []
    if not header and table and len(table) == 1:
        rows = [[]]
    if any(len(row) != len(header) for row in rows):
        raise ValueError("procedure table row width mismatch")
    if "." in qualified:
        namespace, name = qualified.rsplit(".", 1)
    else:
        namespace, name = None, qualified
    return ProcedureSpec(
        namespace,
        name,
        [name for name, _ in inputs],
        [type_name for _, type_name in inputs],
        [name for name, _ in outputs],
        [type_name for _, type_name in outputs],
        header,
        rows,
    )


def parse_scenario(scenario: Scenario) -> tuple[ParsedScenario | None, str | None]:
    if scenario.outline or scenario.examples:
        return None, "scenario outlines/examples are not generated yet"

    query = ""
    control_query: str | None = None
    setup: list[str] = []
    params: list[tuple[str, str]] = []
    expectation = ResultExpectation()
    control_expectation: ResultExpectation | None = None
    current_expectation = expectation
    expected_error: tuple[str, str, str] | None = None
    side_effects: dict[str, tuple[int, int]] = {}
    no_side_effects = False
    procedures: list[ProcedureSpec] = []
    given: str | None = None

    for step in scenario.steps:
        text = step.text
        lower = text.lower()
        if step.keyword == "Given" and lower.startswith("having executed:"):
            # Neo4j's suites: "Given having executed:" is setup on an empty graph
            given = "an empty graph"
            payload = step_payload(step)
            if not payload:
                return None, "empty setup query"
            setup.append(payload)
        elif step.keyword == "Given":
            given = lower
            if lower in {"an empty graph", "any graph"}:
                pass
            elif lower.startswith("the ") and lower.endswith(" graph"):
                graph_name = lower[4:-6]
                graph_script = SPEC / "tck" / "graphs" / graph_name / f"{graph_name}.cypher"
                if not graph_script.is_file():
                    return None, f"unsupported initial graph: {text}"
                setup.append(graph_script.read_text(encoding="utf-8"))
            else:
                return None, f"unsupported initial graph: {text}"
        elif lower.startswith("having executed:"):
            payload = step_payload(step)
            if not payload:
                return None, "empty setup query"
            setup.append(payload)
        elif lower.startswith("parameters are:"):
            if not step.table:
                return None, "parameters table is missing"
            for row in step.table:
                if len(row) != 2:
                    return None, "parameter rows must have two cells"
                params.append((row[0], row[1]))
        elif lower.startswith("executing query:"):
            if query:
                return None, "multiple queries are unsupported"
            query = step_payload(step)
        elif lower.startswith("executing control query:"):
            if control_query is not None:
                return None, "multiple control queries are unsupported"
            control_query = step_payload(step)
            if not control_query:
                return None, "empty control query"
            control_expectation = ResultExpectation()
            current_expectation = control_expectation
        elif lower.startswith("the result should be, in any order:"):
            if not step.table:
                return None, "result table is missing"
            current_expectation.columns = step.table[0]
            current_expectation.rows = step.table[1:]
        elif lower.startswith("the result should be, in order (ignoring element order for lists):"):
            if not step.table:
                return None, "result table is missing"
            current_expectation.columns = step.table[0]
            current_expectation.rows = step.table[1:]
            current_expectation.in_order = True
            current_expectation.ignore_list_order = True
        elif lower.startswith("the result should be, in order:"):
            if not step.table:
                return None, "result table is missing"
            current_expectation.columns = step.table[0]
            current_expectation.rows = step.table[1:]
            current_expectation.in_order = True
        elif lower.startswith("the result should be (ignoring element order for lists):"):
            if not step.table:
                return None, "result table is missing"
            current_expectation.columns = step.table[0]
            current_expectation.rows = step.table[1:]
            current_expectation.ignore_list_order = True
        elif lower.startswith("the result should be empty"):
            current_expectation.empty = True
        elif lower.startswith("no side effects"):
            no_side_effects = True
        elif lower.startswith("the side effects should be:"):
            if not step.table:
                return None, "side-effects table is missing"
            for row in step.table:
                if len(row) != 2:
                    return None, "side-effect rows must have two cells"
                key, amount = row
                if not key or key[0] not in "+-":
                    return None, f"invalid side-effect key: {key}"
                if not re.fullmatch(r"\d+", amount):
                    return None, f"invalid side-effect amount: {amount}"
                category = key[1:]
                if category not in {"nodes", "relationships", "properties", "labels"}:
                    return None, f"unsupported side-effect category: {category}"
                add, remove = side_effects.get(category, (0, 0))
                quantity = int(amount)
                if key[0] == "+":
                    add += quantity
                else:
                    remove += quantity
                side_effects[category] = (add, remove)
        elif re.match(r"^a \w+ should be raised at (compile time|runtime|any time):", lower):
            match = re.match(r"^a (\w+) should be raised at (compile time|runtime|any time):\s*(\S+)", text)
            if match is None:
                return None, "malformed expected-error step"
            expected_error = (match.group(1), match.group(2), match.group(3))
        elif lower.startswith("there exists a procedure"):
            procedures.append(parse_procedure_spec(step))
        elif step.keyword == "And" and not any(
            lower.startswith(prefix)
            for prefix in (
                "having executed",
                "parameters are",
                "the result",
                "no side effects",
                "the side effects",
            )
        ) and not re.match(r"^a \w+ should be raised", lower):
            return None, f"unsupported step: {text}"

    if given is None:
        if scenario.path.is_relative_to(FEATURES):
            return None, "missing Given step"
        given = "an empty graph"  # external suites start from an empty graph by default
    if not query:
        return None, "missing query"
    if expected_error is None and not expectation.empty and not expectation.columns:
        return None, "missing expected result"
    if control_query is not None:
        assert control_expectation is not None
        if not control_expectation.empty and not control_expectation.columns:
            return None, "missing control-query expected result"
    unsupported = unsupported_scenario_reason(scenario, query, control_query, setup)
    if unsupported is not None:
        return None, unsupported

    return ParsedScenario(
        scenario,
        query,
        setup,
        params,
        expectation,
        expected_error,
        side_effects,
        no_side_effects,
        procedures,
        control_query,
        control_expectation,
    ), None


def split_top_level(text: str, delimiter: str = ",") -> list[str]:
    parts: list[str] = []
    start = 0
    depth = 0
    quote = False
    escaped = False
    for index, char in enumerate(text):
        if escaped:
            escaped = False
            continue
        if char == "\\":
            escaped = True
            continue
        if char == "'":
            quote = not quote
            continue
        if quote:
            continue
        if char in "[{(":
            depth += 1
        elif char in "]})":
            depth -= 1
        elif char == delimiter and depth == 0:
            parts.append(text[start:index].strip())
            start = index + 1
    tail = text[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def unquote_string(text: str) -> str:
    if len(text) < 2 or text[0] != "'" or text[-1] != "'":
        raise ValueError("not a quoted string")
    return text[1:-1].replace("''", "'")


CYPHER_ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f", "\\": "\\", "'": "'", '"': '"'}


def cypher_unescape(text: str) -> str:
    """The value of a Cypher string literal's body: \\n is a newline, \\' a quote, \\uXXXX a code point."""
    out, i = [], 0
    while i < len(text):
        c = text[i]
        if c == "\\" and i + 1 < len(text):
            d = text[i + 1]
            if d in CYPHER_ESCAPES:
                out.append(CYPHER_ESCAPES[d]); i += 2; continue
            if d in "uU" and re.fullmatch(r"[0-9a-fA-F]{4}", text[i + 2:i + 6]):
                out.append(chr(int(text[i + 2:i + 6], 16))); i += 6; continue
        out.append(c); i += 1
    return "".join(out)


def bend_string(text: str) -> str:
    escaped = (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{escaped}"'


def map_entries_expr(inner: str) -> list[str]:
    entries: list[str] = []
    for item in split_top_level(inner):
        if ":" not in item:
            raise ValueError("map entry lacks colon")
        key, raw = item.split(":", 1)
        key = key.strip()
        if key.startswith("'") and key.endswith("'"):
            key_text = unquote_string(key)
        elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", key):
            key_text = key
        else:
            raise ValueError("unsupported map key")
        entries.append(f"A.cypher_map_entry{{{bend_string(key_text)}, {value_expr(raw)}}}")
    return entries


def node_value_expr(value: str) -> str:
    inner = value[1:-1].strip()
    if not inner:
        return 'A.cypher_node{A.cypher_node_value{"", Nil{}, Nil{}}}'
    if "{" in inner:
        prefix, raw_props = inner.split("{", 1)
        if not raw_props.endswith("}"):
            raise ValueError("malformed node properties")
        props = map_entries_expr(raw_props[:-1])
    else:
        prefix = inner
        props = []
    prefix = prefix.strip()
    labels = []
    if prefix:
        if not prefix.startswith(":"):
            raise ValueError("malformed node labels")
        labels = [bend_string(label) for label in prefix[1:].split(":") if label]
    return (
        'A.cypher_node{A.cypher_node_value{"", '
        + list_expr(labels)
        + ", "
        + list_expr(props)
        + "}}"
    )


def relationship_value_expr(value: str) -> str:
    inner = value[1:-1].strip()
    if "{" in inner:
        prefix, raw_props = inner.split("{", 1)
        if not raw_props.endswith("}"):
            raise ValueError("malformed relationship properties")
        props = map_entries_expr(raw_props[:-1])
    else:
        prefix = inner
        props = []
    kind = prefix.strip()
    if kind.startswith(":"):
        kind = kind[1:]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", kind):
        raise ValueError("malformed relationship type")
    return (
        'A.cypher_relationship{A.cypher_relationship_value{"", '
        + bend_string(kind)
        + ', "", "", '
        + list_expr(props)
        + "}}"
    )


def path_value_expr(value: str) -> str:
    inner = value[1:-1]
    matches = list(re.finditer(r"\([^)]*\)|\[[^\]]*\]", inner))
    if not matches:
        raise ValueError("empty path value")
    residue = inner
    items = []
    for match in matches:
        residue = residue.replace(match.group(0), "", 1)
        items.append(value_expr(match.group(0)))
    if re.search(r"[^\-<>]", residue):
        raise ValueError("malformed path value")
    return "A.cypher_path{" + list_expr(items) + "}"


MASK32 = 0xFFFFFFFF


def u32(value: int) -> int:
    return value & MASK32


def i64_expr(value: int) -> str:
    value &= (1 << 64) - 1
    return f"W.W64{{{value >> 32}, {value & MASK32}}}"


def ymd_expr(text: str) -> str:
    match = re.fullmatch(r"([+-]?\d{4,})-(\d{2})-(\d{2})", text)
    assert match
    return f"A.cypher_ymd{{{u32(int(match.group(1)))}, {int(match.group(2))}, {int(match.group(3))}}}"


def hms_expr(text: str) -> str:
    match = re.fullmatch(r"(\d{2}):(\d{2})(?::(\d{2})(?:\.(\d{1,9}))?)?", text)
    assert match
    nano = int((match.group(4) or "").ljust(9, "0") or "0")
    return f"A.cypher_hms{{{int(match.group(1))}, {int(match.group(2))}, {int(match.group(3) or 0)}, {nano}}}"


def offset_seconds(text: str) -> int:
    if text == "Z":
        return 0
    match = re.fullmatch(r"([+-])(\d{2})(?::?(\d{2}))?(?::?(\d{2}))?", text)
    assert match
    total = int(match.group(2)) * 3600 + int(match.group(3) or 0) * 60 + int(match.group(4) or 0)
    return -total if match.group(1) == "-" else total


TIME_RE = r"\d{2}:\d{2}(?::\d{2}(?:\.\d{1,9})?)?"
OFFSET_RE = r"Z|[+-]\d{2}(?::?\d{2}(?::?\d{2})?)?"
DURATION_RE = re.compile(
    r"P(?:(-?\d+)Y)?(?:(-?\d+)M)?(?:(-?\d+)W)?(?:(-?\d+)D)?"
    r"(?:T(?:(-?\d+)H)?(?:(-?\d+)M)?(?:(-?)(\d+)(?:\.(\d{1,9}))?S)?)?"
)


def duration_expr(text: str) -> str | None:
    if text in ("P", "PT"):
        return None
    match = DURATION_RE.fullmatch(text)
    if match is None:
        return None
    years, months, weeks, days, hours, minutes, sec_sign, secs, frac = match.groups()
    total_months = int(years or 0) * 12 + int(months or 0)
    total_days = int(weeks or 0) * 7 + int(days or 0)
    nanos = (int(hours or 0) * 3600 + int(minutes or 0) * 60) * 10**9
    sec_nanos = int(secs or 0) * 10**9 + int((frac or "").ljust(9, "0") or "0")
    nanos += -sec_nanos if sec_sign == "-" else sec_nanos
    seconds, nano = divmod(nanos, 10**9)
    return (
        f"A.cypher_duration{{A.cypher_dur{{{i64_expr(total_months)}, {i64_expr(total_days)}, "
        f"{i64_expr(seconds)}, {nano}}}}}"
    )


def temporal_value_expr(inner: str) -> str | None:
    """A TCK temporal value (canonical text) as the structured Bend value."""
    if re.fullmatch(r"[+-]?\d{4,}-\d{2}-\d{2}", inner):
        return f"A.cypher_date{{{ymd_expr(inner)}}}"
    match = re.fullmatch(rf"([+-]?\d{{4,}}-\d{{2}}-\d{{2}})T({TIME_RE})(?:({OFFSET_RE})(?:\[(.+)\])?)?", inner)
    if match:
        date, time, offset, zone = match.groups()
        if offset is None:
            return f"A.cypher_local_datetime{{{ymd_expr(date)}, {hms_expr(time)}}}"
        return (
            f"A.cypher_datetime{{{ymd_expr(date)}, {hms_expr(time)}, "
            f"{u32(offset_seconds(offset))}, {bend_string(zone or '')}}}"
        )
    match = re.fullmatch(rf"({TIME_RE})({OFFSET_RE})?", inner)
    if match:
        time, offset = match.groups()
        if offset is None:
            return f"A.cypher_local_time{{{hms_expr(time)}}}"
        return f"A.cypher_time{{{hms_expr(time)}, {u32(offset_seconds(offset))}}}"
    if re.fullmatch(r"-?P.*", inner):
        return duration_expr(inner)
    return None



def value_expr(text: str, *, type_temporal_strings: bool = True) -> str:
    value = text.strip()
    if value == "null":
        return "A.cypher_null{}"
    if value == "true":
        return "A.cypher_bool{True{}}"
    if value == "false":
        return "A.cypher_bool{False{}}"
    if re.fullmatch(r"[+-]?\d+", value):
        number = int(value)
        magnitude = abs(number)
        if number > 0x7FFFFFFFFFFFFFFF or number < -0x8000000000000000:
            raise ValueError(f"unsupported TCK value: {value}")
        if magnitude > 0xFFFFFFFF:
            high, low = magnitude >> 32, magnitude & 0xFFFFFFFF
            return f"A.cypher_wide_integer{{{'True{}' if number < 0 else 'False{}'}, {high}, {low}}}"
        if number < 0 and magnitude != 0:
            return f"A.cypher_negative_integer{{{magnitude}}}"
        return f"A.cypher_integer{{{magnitude}}}"
    if value == "NaN":
        return "A.cypher_float{FL.nan()}"
    if re.fullmatch(r"[+-]?(?:\d+\.\d*|\d*\.\d+|\d+)(?:[eE][+-]?\d+)?", value) and re.search(r"[.eE]", value):
        # an exact double, as the runtime's correctly rounded reader gives it
        import struct
        number = float(value)
        if number != number or number in (float("inf"), float("-inf")):
            raise ValueError(f"unsupported TCK value: {value}")
        bits = struct.unpack(">Q", struct.pack(">d", number))[0]
        return f"A.cypher_float{{FL.F64{{{bits >> 32}, {bits & 0xFFFFFFFF}}}}}"
    if value.startswith("'") and value.endswith("'"):
        inner = unquote_string(value)
        # TCK represents temporal values as quoted strings in expected tables
        if type_temporal_strings:
            temporal = temporal_value_expr(inner)
            if temporal is not None:
                return temporal
        return f"A.cypher_string{{{bend_string(cypher_unescape(inner))}}}"
    if value.startswith("<") and value.endswith(">"):
        return path_value_expr(value)
    if value.startswith("{") and value.endswith("}"):
        inner = value[1:-1].strip()
        return "A.cypher_map{" + list_expr(map_entries_expr(inner)) + "}"
    if value.startswith("(") and value.endswith(")"):
        return node_value_expr(value)
    if value.startswith("[") and value.endswith("]"):
        inner = value[1:-1].strip()
        if inner.startswith(":"):
            return relationship_value_expr(value)
        items = [] if not inner else [value_expr(item) for item in split_top_level(inner)]
        return "A.cypher_list{[" + ", ".join(items) + "]}"
    raise ValueError(f"unsupported TCK value: {value}")


def list_expr(items: Iterable[str]) -> str:
    return "[" + ", ".join(items) + "]"


def scenario_id(index: int) -> str:
    return f"official_tck_{index:04d}"


def procedure_expr(spec: ProcedureSpec) -> str:
    namespace = "Nil{}" if spec.namespace is None else f"Some{{{bend_string(spec.namespace)}}}"
    rows = []
    for row in spec.rows:
        entries = [
            f"A.cypher_map_entry{{{bend_string(name)}, {value_expr(value)}}}"
            for name, value in zip(spec.header, row)
        ]
        rows.append("[" + ", ".join(entries) + "]")
    return (
        "PR.cypher_procedure{"
        + namespace
        + ", "
        + bend_string(spec.name)
        + ", PR.procedure_kind_table{"
        + list_expr(bend_string(name) for name in spec.input_names)
        + ", "
        + list_expr(bend_string(name) for name in spec.input_types)
        + ", "
        + list_expr(bend_string(name) for name in spec.output_names)
        + ", "
        + list_expr(bend_string(name) for name in spec.output_types)
        + ", "
        + list_expr(rows)
        + "}, "
        + list_expr(bend_string(name) for name in spec.output_names)
        + "}"
    )


def query_call(text: str, database: str, params_expr: str, procedures_expr: str) -> str:
    if procedures_expr != "[]":
        return f"Api.run_query_with_procedures({bend_string(text)}, {database}, {params_expr}, {procedures_expr})"
    return f"Api.run_query({bend_string(text)}, {database}, {params_expr})"


def result_check_expr(result: str, expectation: ResultExpectation, *, type_temporal_strings: bool = True) -> str:
    if expectation.empty:
        return f"Tck.tck_result_is_empty({result})"
    columns = list_expr(bend_string(column) for column in expectation.columns)
    rows = list_expr(
        "[" + ", ".join(value_expr(cell, type_temporal_strings=type_temporal_strings) for cell in row) + "]"
        for row in expectation.rows
    )
    function = (
        "Tck.tck_result_matches_unordered_lists"
        if expectation.ignore_list_order
        else "Tck.tck_result_matches"
    )
    return (
        f"{function}({result}, {columns}, {rows}, "
        + ("True{}" if expectation.in_order else "False{}")
        + ")"
    )


def combine_checks(checks: list[str]) -> str:
    assert checks
    combined = checks[0]
    for check in checks[1:]:
        combined = f"Bool.and({combined}, {check})"
    return combined


def generate_law(parsed: ParsedScenario, index: int) -> str:
    sid = scenario_id(index)
    params_expr = list_expr(
        f"R.binding({bend_string(name)}, {value_expr(value)})"
        for name, value in parsed.params
    )
    setup_expr = (
        "Api.run_script(" + bend_string(";\n".join(parsed.setup)) + f", db, {params_expr})"
        if parsed.setup
        else "R.eval_ok{db}"
    )
    procedures_expr = list_expr(procedure_expr(spec) for spec in parsed.procedures)
    query_expr = query_call(parsed.query, "before", params_expr, procedures_expr)

    checks: list[str] = []
    is_temporal6 = "Temporal6" in parsed.scenario.feature
    type_temporal = not is_temporal6
    if parsed.expected_error is not None:
        # the query was expected to fail: running to a result is a failure
        checks.append("False{}")
    else:
        checks.append(result_check_expr("result", parsed.expectation, type_temporal_strings=type_temporal))

    if parsed.no_side_effects:
        checks.append("Tck.tck_database_equal(before, QE.query_result_db(result))")
    elif parsed.side_effects:
        effects = parsed.side_effects
        add_nodes, remove_nodes = effects.get("nodes", (0, 0))
        add_relationships, remove_relationships = effects.get("relationships", (0, 0))
        add_properties, remove_properties = effects.get("properties", (0, 0))
        add_labels, remove_labels = effects.get("labels", (0, 0))
        checks.append(
            "Tck.tck_side_effects(before, QE.query_result_db(result), "
            + ", ".join(
                str(value)
                for value in (
                    add_nodes,
                    remove_nodes,
                    add_relationships,
                    remove_relationships,
                    add_properties,
                    remove_properties,
                    add_labels,
                    remove_labels,
                )
            )
            + ")"
        )

    check_expr = combine_checks(checks)
    error_callback = (
        "error => R.eval_ok{Tck.tck_error_is(error, "
        + bend_string(parsed.expected_error[0])
        + ")}"
        if parsed.expected_error is not None
        else "error => R.eval_error{error}"
    )
    if parsed.control_query is None:
        result_callback = f"+result => R.eval_ok{{{check_expr}}}"
    else:
        assert parsed.control_expectation is not None
        control_expr = query_call(
            parsed.control_query,
            "QE.query_result_db(result)",
            params_expr,
            procedures_expr,
        )
        control_check = result_check_expr("control_result", parsed.control_expectation, type_temporal_strings=type_temporal)
        result_callback = f'''+result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          {control_expr},
          error => R.eval_error{{error}},
          control_result => R.eval_ok{{Bool.and({check_expr}, {control_check})}}
        )'''

    return f'''def {sid}_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    {setup_expr},
    error => R.eval_error{{error}},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        {query_expr},
        {error_callback},
        {result_callback}
      )
  )

law {sid}:
  {{{sid}_check(R.empty_database()) == R.eval_ok{{True{{}}}} : R.CypherEval<Bool>}}

def {sid}():
  {{==}}
'''


def generate(scenarios: list[ParsedScenario], output: Path) -> None:
    header = f'''# Generated from the official openCypher TCK.
# Upstream commit: {UPSTREAM_COMMIT}
# Do not edit by hand; run cypher/tools/tck.py.

import Base
import ./Ast.bend as A
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Api.bend as Api
import ./QueryEval.bend as QE
import ./ProcedureEval.bend as PR
import ./TckSupport.bend as Tck

'''
    body = "\n".join(generate_law(parsed, index) for index, parsed in enumerate(scenarios))
    output.write_text(header + body, encoding="utf-8")


def write_report(
    path: Path,
    supported: list[ParsedScenario],
    skipped: list[tuple[Scenario, str]],
    total: int,
) -> None:
    data = {
        "upstreamCommit": UPSTREAM_COMMIT,
        "totalScenarios": total,
        "supportedScenarios": len(supported),
        "skippedScenarios": len(skipped),
        "supported": [
            {
                "feature": parsed.scenario.feature,
                "scenario": parsed.scenario.name,
                "path": report_path(parsed.scenario.path),
                "line": parsed.scenario.line,
            }
            for parsed in supported
        ],
        "skipped": [
            {
                "feature": scenario.feature,
                "scenario": scenario.name,
                "path": report_path(scenario.path),
                "line": scenario.line,
                "reason": reason,
            }
            for scenario, reason in skipped
        ],
    }
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    lines = [
        "# Official TCK harness report",
        "",
        f"- Upstream commit: `{UPSTREAM_COMMIT}`",
        f"- Total scenarios: {total}",
        f"- Generated proof scenarios: {len(supported)}",
        f"- Skipped scenarios: {len(skipped)}",
        "",
        "Skipped scenarios are listed in `tck-report.json` with explicit reasons.",
        "",
        "## Skip reasons",
        "",
    ]
    for reason, count in Counter(reason for _, reason in skipped).most_common():
        lines.append(f"- {count}: {reason}")
    lines.append("")
    path.with_suffix(".md").write_text("\n".join(lines), encoding="utf-8")


def report_path(path: Path) -> str:
    return str(path.relative_to(SPEC)) if path.is_relative_to(SPEC) else str(path)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--glob", default="**/*.feature")
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--output", type=Path, default=ROOT / "OfficialTck.bend")
    parser.add_argument("--report", type=Path, default=SPEC / "tck-report.json")
    parser.add_argument("--run", action="store_true")
    # Read feature files from another directory instead of the vendored TCK:
    # an external suite (e.g. Neo4j's acceptance features, fetched by
    # tools/fetch_suites.sh) is read in place and never copied into the repo.
    parser.add_argument("--features", type=Path, default=FEATURES)
    args = parser.parse_args()

    all_scenarios: list[Scenario] = []
    for path in sorted(args.features.glob(args.glob)):
        all_scenarios.extend(expand_scenarios(parse_feature(path)))

    supported: list[ParsedScenario] = []
    skipped: list[tuple[Scenario, str]] = []
    for scenario in all_scenarios:
        try:
            parsed, reason = parse_scenario(scenario)
            if parsed is None:
                assert reason is not None
                skipped.append((scenario, reason))
                continue
            # Validate every generated value before writing the Bend file.
            for _, raw in parsed.params:
                value_expr(raw)
            for row in parsed.expectation.rows:
                for raw in row:
                    value_expr(raw)
            if parsed.control_expectation is not None:
                for row in parsed.control_expectation.rows:
                    for raw in row:
                        value_expr(raw)
            supported.append(parsed)
        except (ValueError, IndexError) as error:
            skipped.append((scenario, str(error)))
        if args.limit and len(supported) >= args.limit:
            break

    processed = len(supported) + len(skipped)
    for scenario in all_scenarios[processed:]:
        skipped.append((scenario, "not generated due to --limit"))

    generate(supported, args.output)
    write_report(args.report, supported, skipped, len(all_scenarios))
    print(
        f"generated {len(supported)} proof scenarios; "
        f"skipped {len(skipped)} of {len(all_scenarios)}"
    )

    if args.run:
        heavy = Path.home() / "Software" / "bend-benchmarks" / "tools" / "heavy.sh"
        command = [
            str(heavy),
            "300",
            "4096",
            "--",
            "bend",
            str(args.output),
            "--check-only",
        ]
        return subprocess.run(command, cwd=ROOT.parents[1]).returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
