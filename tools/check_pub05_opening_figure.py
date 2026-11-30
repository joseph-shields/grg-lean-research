#!/usr/bin/env python3
"""Check every saved PUB05 opening-pair figure row against its proved formula.

Lean proves the continuous-time physical-history identity. This finite check
binds the source figure CSV to that identity within declared float tolerance.
"""

import csv
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PUB = ROOT / "sources/PUB05"
RECEIPT = ROOT / "verification/computations/PUB05-opening-pair-figure.json"
TOLERANCE = 2e-15


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_check():
    registry = json.loads((PUB / "registry/figures.json").read_text())
    figure = next(item for item in registry if item["id"] == "PUB05/FIG-1")
    claims = json.loads((ROOT / "claim-registry.json").read_text())["supporting_results"]
    if not any(item["id"] == "PUB05/OPENING-MIXED-PAIR" and
               item["formal_status"] == "lean_checked" for item in claims):
        raise RuntimeError("PUB05 opening pair is absent from checked supporting claims")
    data = PUB / figure["data_file"]
    generator = PUB / figure["generator"]
    if sha(data) != figure["data_sha256"] or sha(generator) != figure["generator_sha256"]:
        raise RuntimeError("PUB05 opening figure data or generator differs from registry")
    source = (PUB / "source/paper.tex").read_text()
    if r"\epsilon=\frac15" not in source or r"a_{z,\pm}(\tau)=\pm\epsilon\sin\tau" not in source:
        raise RuntimeError("PUB05 opening example source formula changed")
    lean = (ROOT / "Continuance/SpinReadout/OpeningPair.lean").read_text()
    for name in ("opening_plus_posSemidef", "opening_minus_posSemidef",
                 "opening_pair_physical_histories"):
        if f"theorem {name}" not in lean:
            raise RuntimeError(f"PUB05 opening Lean declaration absent: {name}")

    with data.open(newline="") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != ["exchange_phase", "first_three_norm",
                                 "fourth_plus_z", "fourth_minus_z"]:
            raise RuntimeError("PUB05 opening figure CSV header changed")
        rows = list(reader)
    if len(rows) != 241:
        raise RuntimeError(f"PUB05 opening figure expected 241 rows, got {len(rows)}")

    maximum = 0.0
    for i, row in enumerate(rows):
        phase = float(row["exchange_phase"])
        if not all(math.isfinite(float(value)) for value in row.values()):
            raise RuntimeError(f"PUB05 opening figure has a nonfinite value at row {i}")
        expected_phase = 2 * math.pi * i / 240
        signal = math.sin(phase) / 5
        deviations = (abs(phase - expected_phase),
                      abs(float(row["first_three_norm"])),
                      abs(float(row["fourth_plus_z"]) - signal),
                      abs(float(row["fourth_minus_z"]) + signal))
        maximum = max(maximum, *deviations)
        if max(deviations) > TOLERANCE:
            raise RuntimeError(f"PUB05 opening figure row {i} exceeds {TOLERANCE}: {deviations}")

    result = {
        "status": "PASS", "figure_id": figure["id"], "rows": len(rows),
        "data_sha256": sha(data), "generator_sha256": sha(generator),
        "paper_sha256": sha(PUB / "source/paper.tex"),
        "lean_sha256": sha(ROOT / "Continuance/SpinReadout/OpeningPair.lean"),
        "formula": "first three vector norms = 0; z signals = +/- sin(phase)/5",
        "maximum_absolute_deviation": maximum, "absolute_tolerance": TOLERANCE,
        "scope": "Saved calculated floating-point samples checked against a Lean-proved analytic physical-history identity; no measurement claim.",
    }
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    print(json.dumps(run_check(), indent=2))
