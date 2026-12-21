"""Checks shared by the Lean build and statement index."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
DIAGNOSTIC = re.compile(r"warning:|error:|sorryAx|declaration uses")
AXIOMS = re.compile(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_axioms(output, count, label):
    entries = AXIOMS.findall(output)
    require(len(entries) == count, f"Expected {count} axiom reports for {label}, got {len(entries)}")
    for name, block in entries:
        extra = {a.strip() for a in block.split(",") if a.strip()} - ALLOWED
        require(not extra, f"{name} uses additional axioms {extra}")
    return {name for name, _ in entries}
