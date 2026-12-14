#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""Check the axiom dependencies and source hygiene of StronglyPolyVI."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
FORBIDDEN_CHALLENGE = re.compile(
    r"\b(?:admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def fail_walk(error):
    raise error


def scan_sources():
    """Scan local Lean files, including comments, strings and hidden files."""
    violations = []
    for folder, dirs, files in os.walk(ROOT, onerror=fail_walk):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(folder) / filename
            rel = path.relative_to(ROOT).as_posix()
            pattern = FORBIDDEN_CHALLENGE if rel == "RegistryChallenge.lean" else FORBIDDEN
            source = path.read_text(encoding="utf-8")
            for match in pattern.finditer(source):
                line = source.count("\n", 0, match.start()) + 1
                violations.append(f"{rel}:{line}: {match.group()}")
    challenge = (ROOT / "RegistryChallenge.lean").read_text(encoding="utf-8")
    if len(re.findall(r"\bsorry\b", challenge)) != 1:
        violations.append("RegistryChallenge.lean must contain one comparison placeholder.")
    if violations:
        raise ValueError("Forbidden Lean source constructs:\n" + "\n".join(violations))


def read_claims():
    locations = {}
    mapped = unmapped = 0
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        header = next(rows, [])
        if header.count("lean_declaration") != 1:
            raise ValueError("CLAIM_MAP.tsv must have exactly one lean_declaration column")
        column = header.index("lean_declaration")
        for row in rows:
            if not row:
                continue
            if len(row) != len(header):
                raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: expected {len(header)} fields")
            cell = row[column].strip()
            if not cell:
                unmapped += 1
                continue
            for item in cell.split(";"):
                name = item.strip()
                if not NAME.fullmatch(name):
                    raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: invalid declaration {name!r}")
                locations.setdefault(name, set()).add(rows.line_num)
            mapped += 1
    if not locations:
        raise ValueError("CLAIM_MAP.tsv contains no mapped declarations")
    return locations, mapped, unmapped


def probe(names):
    config = json.loads((ROOT / "comparator.json").read_text())
    if config["theorem_names"] != ["OrthantReduction.local_min_dichotomy"]:
        raise ValueError("Expected the orthant reduction theorem.")
    if config["theorem_names"][0] not in names or len(names) != 14:
        raise ValueError("The claim map must cover the target and 13 supporting declarations.")
    run = subprocess.run(
        ["lake", "env", "lean", "PrintAxioms.lean"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    print(run.stdout, end="")
    reports = {}
    for match in REPORT.finditer(run.stdout):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        extra = axioms - PERMITTED
        if extra:
            raise ValueError(f"{name} has unapproved dependencies: {', '.join(sorted(extra))}")
        reports[name] = sorted(axioms)
    missing = [name for name in names if name not in reports]
    if missing:
        raise ValueError("Missing axiom reports for: " + ", ".join(missing))
    if set(reports) != set(names):
        raise ValueError("Unexpected declarations in PrintAxioms.lean")
    return reports


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    scan_sources()
    locations, mapped, unmapped = read_claims()
    if args.scan:
        print(f"PASS source scan and CLAIM_MAP syntax ({mapped} mapped, {unmapped} unmapped).")
        return
    reports = probe(sorted(locations))
    print(f"PASS axiom audit ({len(reports)} declarations, strictly within {sorted(PERMITTED)}).")


if __name__ == "__main__":
    main()
