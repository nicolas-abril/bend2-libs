#!/usr/bin/env python3
"""Generate or verify the vendored openCypher specification manifest."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

SPEC = Path(__file__).resolve().parents[1] / "spec"
MANIFEST = SPEC / "MANIFEST.sha256"
ROOTS = ("grammar", "tck", "cip")


def files() -> list[Path]:
    result: list[Path] = []
    for root in ROOTS:
        result.extend(path for path in (SPEC / root).rglob("*") if path.is_file())
    for name in ("LICENSE", "NOTICE", "CIP-PROCESS.adoc", "README.adoc"):
        result.append(SPEC / name)
    return sorted(result)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate() -> None:
    lines = [f"{digest(path)}  {path.relative_to(SPEC)}" for path in files()]
    MANIFEST.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"wrote {len(lines)} manifest entries")


def check() -> int:
    expected: dict[str, str] = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        hash_value, name = line.split("  ", 1)
        expected[name] = hash_value
    actual = {str(path.relative_to(SPEC)): digest(path) for path in files()}
    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    changed = sorted(name for name in set(expected) & set(actual) if expected[name] != actual[name])
    if missing or extra or changed:
        print(f"missing={len(missing)} extra={len(extra)} changed={len(changed)}")
        for name in (missing + extra + changed)[:20]:
            print(name)
        return 1
    print(f"verified {len(actual)} vendored specification files")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("generate", "check"))
    args = parser.parse_args()
    if args.action == "generate":
        generate()
        return 0
    return check()


if __name__ == "__main__":
    raise SystemExit(main())
