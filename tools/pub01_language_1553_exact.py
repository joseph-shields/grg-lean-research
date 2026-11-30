#!/usr/bin/env python3
"""Recompute PUB01's modulo-1553 figure data with exact integer arithmetic."""

import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB01/source/paper.tex"
DATA = ROOT / "sources/PUB01/data/language_1553.csv"
RECEIPT = ROOT / "verification/computations/PUB01-language-1553-exact.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    orbit = []
    seen = set()
    state = 1
    while state not in seen:
        seen.add(state)
        orbit.append(state)
        state = 10 * state % 1553
    if state != 1 or seen != set(range(1, 1553)):
        raise RuntimeError("Orbit is not the complete nonzero cycle")

    with DATA.open(newline="") as stream:
        printed = list(csv.DictReader(stream))
    if [int(row["width"]) for row in printed] != list(range(1, 9)):
        raise RuntimeError("Figure width domain changed")
    rows = []
    for row in printed:
        width = int(row["width"])
        count = len({10**width * r // 1553 for r in orbit})
        expected = min(10**width, len(orbit))
        if (count, int(row["actual"]), int(row["unrestricted"])) != (
            expected, expected, 10**width
        ):
            raise RuntimeError(f"Figure count differs at width {width}")
        rows.append({"width": width, "distinct_words": count})
    if (1000 // 1553, 10000 // 1553, 10 // 1553, 100 // 1553) != (
        0, 6, 0, 0
    ):
        raise RuntimeError("Zero-word example changed")

    receipt = {
        "success": True,
        "method": "Independent Python standard-library exact integer orbit and word-set recomputation",
        "source_tex_sha256": sha(SOURCE),
        "source_csv_sha256": sha(DATA),
        "base": 10,
        "modulus": 1553,
        "start_state": 1,
        "cycle_states": len(orbit),
        "cycle_returns_to": state,
        "rows": rows,
        "zero_word_examples": {"width_3_from_state_1": 0, "width_4_from_state_1": 6,
                               "one_digit_state_1": 0, "one_digit_state_10": 0},
        "scope": "Exact finite cross-check of supplied figure widths 1–8; all-width theorem is Lean proof.",
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS: complete 1,552-state orbit and eight supplied figure rows match exact recomputation.")


if __name__ == "__main__":
    main()
