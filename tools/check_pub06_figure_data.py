#!/usr/bin/env python3
"""Audit saved PUB06 calculated figures against printed analytic endpoints."""

import csv
import hashlib
import json
import math
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "sources/PUB06/data"
RECEIPT = ROOT / "verification/computations/PUB06-figure-data-audit.json"
TOL = 5e-12


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(name: str):
    with (DATA / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def close(actual: float, expected: float, label: str):
    if not math.isfinite(actual) or abs(actual - expected) > TOL:
        raise AssertionError(f"{label}: {actual} vs {expected}")


def run_check():
    angle = rows("two_full_angle.csv")
    if len(angle) != 180:
        raise AssertionError("two-plane angle grid must have 180 rows")
    for number, row in enumerate(angle, 1):
        theta = float(row["angle_degrees"])
        c = abs(math.cos(math.radians(theta)))
        predicted = sorted([
            1.0, (1 + c) / 2, (1 - c) / 2,
            (2 + math.sqrt(1 + 3 * c * c)) / 3,
            (2 - math.sqrt(1 + 3 * c * c)) / 3,
        ])
        for index, value in enumerate(predicted, 1):
            close(float(row[f"lambda{index}"]), value,
                  f"two-plane row {number} eigenvalue {index}")
        close(float(row["condition"]),
              math.sqrt(predicted[-1] / predicted[0]),
              f"two-plane row {number} condition")
    close(float(angle[-1]["angle_degrees"]), 90, "perpendicular angle")
    close(float(angle[-1]["lambda1"]), 1 / 3, "perpendicular minimum")

    information = rows("information_spectra.csv")
    by_design = defaultdict(list)
    for row in information:
        by_design[row["design"]].append(float(row["information_per_orbit"]))
    if set(by_design) != {"perpendicular", "oblique", "balanced"}:
        raise AssertionError("unexpected plane-information design labels")
    if any(len(values) != 5 for values in by_design.values()):
        raise AssertionError("each design must have five tensor directions")
    for actual, expected in zip(sorted(by_design["perpendicular"]),
                                [0, 0, 1 / 3, 1 / 3, 1 / 3]):
        close(actual, expected, "perpendicular per-orbit spectrum")
    for actual in by_design["balanced"]:
        close(actual, 1 / 5, "balanced per-orbit spectrum")

    erasures = rows("erasure_spectra.csv")
    expected_min = {1: 0, 2: 0, 3: 3 / 5 - 1 / math.sqrt(5),
                    4: 2 / 5, 5: 7 / 10, 6: 6 / 5}
    by_retained = defaultdict(list)
    seen = set()
    for row in erasures:
        k = int(row["retained"])
        indices = tuple(int(i) for i in row["indices"].split("-"))
        if len(indices) != k or len(set(indices)) != k or not all(0 <= i < 6 for i in indices):
            raise AssertionError("invalid retained-axis subset")
        if indices in seen:
            raise AssertionError("duplicate retained-axis subset")
        seen.add(indices)
        if int(row["rank"]) != (2 if k == 1 else 4 if k == 2 else 5):
            raise AssertionError("unexpected retained information rank")
        by_retained[k].append(float(row["lambda1"]))
    for k, target in expected_min.items():
        if len(by_retained[k]) != math.comb(6, k):
            raise AssertionError(f"incomplete {k}-axis subset inventory")
        close(min(by_retained[k]), target, f"{k}-axis worst minimum")

    reversal = rows("reversed_pair_control.csv")
    if len(reversal) != 81:
        raise AssertionError("reversal control must have 81 saved amplitudes")
    for number, row in enumerate(reversal):
        close(float(row["rotation_amplitude"]), number / 1000,
              f"reversal amplitude {number}")
    paired_max = max(abs(float(row["paired_tensor_error"])) for row in reversal)
    rotation_max = max(abs(float(row["rotation_recovery_error"])) for row in reversal)
    if paired_max > 1e-12 or rotation_max > 1e-12:
        raise AssertionError("matched-pair numerical control exceeds tolerance")
    unpaired = [float(row["unpaired_tensor_error"]) for row in reversal]
    if not all(later > earlier for earlier, later in zip(unpaired, unpaired[1:])):
        raise AssertionError("unpaired nuisance error is not increasing")

    receipt = {
        "success": True,
        "scope": "Saved calculated-model CSV audit; no figure regeneration, observation, or universal numerical proof",
        "tolerance_absolute": TOL,
        "source_paper_sha256": sha(ROOT / "sources/PUB06/source/paper.tex"),
        "figure_registry_sha256": sha(ROOT / "sources/PUB06/registry/figures.json"),
        "data_sha256": {name: sha(DATA / name) for name in (
            "two_full_angle.csv", "information_spectra.csv",
            "erasure_spectra.csv", "reversed_pair_control.csv")},
        "two_full_angle_rows": len(angle),
        "plane_information_rows": len(information),
        "erasure_subset_rows": len(erasures),
        "reversal_control_rows": len(reversal),
        "erasure_worst_minimum_by_retained": {
            str(k): min(by_retained[k]) for k in range(1, 7)},
        "paired_error_max": paired_max,
        "rotation_recovery_error_max": rotation_max,
    }
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


if __name__ == "__main__":
    result = run_check()
    print(f"PASS: {result['two_full_angle_rows']} angle rows, "
          f"{result['erasure_subset_rows']} retained subsets, "
          f"{result['reversal_control_rows']} reversal rows")
