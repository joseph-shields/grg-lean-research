#!/usr/bin/env python3
"""Record finite Python object cases outside the PUB02 typed Lean decoder model."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/code/recovery.py"
CHECKER = Path(__file__).resolve()
OUTPUT = ROOT / "verification/pub02-decoder-object-boundary.json"


class AlteredRemainder(int):
    def __mod__(self, other: object) -> int:
        return 99


class RaisingComparison(int):
    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison intercepted")


class CollapsingTime(int):
    def __hash__(self) -> int:
        return 0

    def __eq__(self, other: object) -> bool:
        return True


class InflatedProduct(int):
    def __mul__(self, other: object) -> int:
        return 999


class ReportedLengthOne:
    """Sequence-like input whose reported length differs from iteration."""

    def __init__(self, values: tuple[object, ...]) -> None:
        self.values = values

    def __len__(self) -> int:
        return 1

    def __iter__(self):
        return iter(self.values)

    def __getitem__(self, index: int):
        return self.values[index]


def main() -> None:
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("pub02_decoder_object_source", SOURCE)
    if spec is None or spec.loader is None:
        raise RuntimeError("source decoder cannot be loaded")
    source = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(source)

    # Exact finite observations of the unchanged source, including cases the
    # typed finite-list model deliberately does not represent.
    cases = [
        ("ordinary tuple baseline", (0, 1), (0, 0), 2, 4,
         "return", "(0, 0)"),
        ("ordinary list inputs", [0, 1], [0, 0], 2, 4,
         "return", "(0, 0)"),
        ("times iterator materialized", iter((0, 1)), (0, 0), 2, 4,
         "return", "(0, 0)"),
        ("observed iterator has no len", (0, 1), iter((0, 0)), 2, 4,
         "TypeError", "object of type 'tuple_iterator' has no len()"),
        ("integer subclass alters residue", (0,), (AlteredRemainder(0),), 2, 4,
         "InconsistentRecord", "No state matches the declared budget"),
        ("integer subclass raises in bound check", (0,), (0,), RaisingComparison(2), 4,
         "RuntimeError", "comparison intercepted"),
        ("integer subclass collapses distinct times",
         (CollapsingTime(0), CollapsingTime(1)), (0, 0), 2, 4,
         "ValueError", "Acquisition times must be distinct"),
        ("integer subclass changes work product", (0,), (0,), InflatedProduct(2), 4,
         "WorkLimit", "999 states exceed limit 4"),
        ("reported length one but two valid readings", (0,),
         ReportedLengthOne((0, 1)), 2, 4,
         "AmbiguousRecord", "At least two states match the declared budget"),
        ("reported length one but extra invalid reading", (0,),
         ReportedLengthOne((0, "bad")), 2, 4,
         "ValueError", "A reading or state coordinate must be an integer"),
    ]
    results = []
    for name, times, observed, q, cap, expected_kind, expected_value in cases:
        try:
            value = source.decode(times, observed, q, max_states=cap)
            kind, detail = "return", repr(value)
        except Exception as error:
            kind, detail = type(error).__name__, str(error)
        if (kind, detail) != (expected_kind, expected_value):
            raise AssertionError((name, kind, detail, expected_kind, expected_value))
        results.append({"case": name, "outcome": kind, "detail": detail})

    receipt = {
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "source": str(SOURCE.relative_to(ROOT)),
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(CHECKER.read_bytes()).hexdigest(),
        "case_count": len(results),
        "cases": results,
        "success": True,
        "scope": "Ten deterministic calls to the unchanged decode function. The first three are ordinary/iterator controls; the others exhibit Python object behavior outside the tagged finite-list Lean model.",
        "limitation": "Finite source-bound observations, not a general theorem about CPython, arbitrary Sequence implementations or interpreter exceptions.",
    }
    OUTPUT.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"PASS: {len(results)} PUB02 decoder Python-object boundary controls")


if __name__ == "__main__":
    main()
