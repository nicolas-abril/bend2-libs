#!/usr/bin/env python3
"""Split the staged tar proofs at wr1's import closure to fit BendHub's 16 MiB limit."""
from pathlib import Path
import os
import shutil
import sys

from stage import IMPORT

root = Path(sys.argv[1])
version = sys.argv[2]
src = root / "tar"


def target(path, match):
    return Path(os.path.normpath(path.parent / match[2]))


def closure(entry):
    seen = set()
    todo = [Path(entry)]
    while todo:
        path = todo.pop()
        if path not in seen:
            seen.add(path)
            todo.extend(target(path, m) for m in IMPORT.finditer((src / path).read_text()))
    return seen


tool = closure("PACKAGE.bend")
lemmas = closure("proof/wr1.bend") - tool
proofs = closure("PROOF.bend") - tool - lemmas
packages = {"tool": tool, "lemmas": lemmas, "proofs": proofs}
owner = {path: name for name, files in packages.items() for path in files}


def rewrite(path, match):
    dep = target(path, match)
    if owner[dep] == owner[path]:
        return match[0]
    return f"{match[1]}gralha-tar-{owner[dep]}@{version}/{dep}{match[3]}"


for name in ("lemmas", "proofs"):
    dest = root / ("tar-" + name)
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir()
    shutil.copyfile(src / "LICENSE", dest / "LICENSE")
    for path in sorted(packages[name]):
        (dest / path).parent.mkdir(exist_ok=True, parents=True)
        text = (src / path).read_text()
        (dest / path).write_text(IMPORT.sub(lambda m: rewrite(path, m), text))
    if name == "lemmas":
        (dest / "PACKAGE.bend").write_text(
            "# Gralha Tar lemmas for the archive entries law.\n"
            "import Base\nimport ./proof/wr1.bend as Entries\n")
        description = "Intermediate lemmas used by the twelve archive proofs."
    else:
        description = "Import `PROOF.bend` for all twelve laws and their proofs."
    (dest / "README.md").write_text(
        f"# Gralha Tar {name}\n\n{description}\n\n"
        f"These proofs use the core from `gralha-tar-tool@{version}`. "
        f"See [Gralha Tar](https://github.com/nicolas-abril/gralha-tar) "
        "for the complete source and instructions.\n")
    size = sum(p.stat().st_size for p in dest.rglob("*") if p.is_file())
    if size > 16 * 1024**2:
        sys.exit(f"{name} exceeds BendHub's package size limit ({size} bytes)")
    print(f"staged tar-{name} ({size} bytes)")
