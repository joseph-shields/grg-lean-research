#!/usr/bin/env python3
"""Audit PUB03's saved regular-grid model figure against the source formula."""

import csv
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "sources/PUB03"
FROZEN = Path(
    "/home/joe/Work/Continuance_Seven_Paper_Review_Set_v0.1/"
    "review/source_snapshots/PUB03/paper.tex"
)
RECEIPT = ROOT / "verification/computations/PUB03-finite-grid-figure.json"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check() -> dict:
    frozen = FROZEN.read_text()
    assert r"1+0.04\sin^2(\pi t)" in frozen
    assert r"-6(0.04)\pi^2\cos(2\pi t)/[1+0.04\sin^2(\pi t)]" in frozen
    ledger = json.loads((PACKAGE / "audit/FIGURE_LEDGER.json").read_text())
    figure = next(item for item in ledger["figures"]
                  if item["figure"] == "finite_samples")
    csv_path = PACKAGE / figure["input"]
    assert sha(csv_path) == figure["input_sha256"]
    assert sha(PACKAGE / figure["generator"]) == figure["generator_sha256"]
    for info in figure["files"].values():
        assert sha(PACKAGE / info["path"]) == info["sha256"]
    parameters = json.loads((PACKAGE / "data/parameters.json").read_text())
    assert parameters["finite_samples"] == {
        "epsilon": .04, "sample_times": [0, 1, 2, 3, 4],
        "dense_times": 401, "constant_W": 0,
    }
    with csv_path.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 401
    assert list(rows[0]) == ["time", "constant_length", "ripple_length",
                             "constant_tidal_trace", "ripple_tidal_trace"]
    max_abs_length_roundoff = 0.0
    max_abs_trace_roundoff = 0.0
    sample_rows = []
    for index, row in enumerate(rows):
        time = float(row["time"])
        constant = float(row["constant_length"])
        ripple = float(row["ripple_length"])
        constant_trace = float(row["constant_tidal_trace"])
        trace = float(row["ripple_tidal_trace"])
        assert all(map(math.isfinite, (time, constant, ripple,
                                       constant_trace, trace)))
        assert math.isclose(time, index / 100, abs_tol=1e-14)
        assert constant == 1 and constant_trace == 0
        sin_sq = math.sin(math.pi * time) ** 2
        expected_length = 1 + .04 * sin_sq
        expected_trace = (-6 * .04 * math.pi ** 2 *
                          math.cos(2 * math.pi * time) / expected_length)
        length_roundoff = abs(ripple - expected_length)
        trace_roundoff = abs(trace - expected_trace)
        max_abs_length_roundoff = max(max_abs_length_roundoff,
                                      length_roundoff)
        max_abs_trace_roundoff = max(max_abs_trace_roundoff,
                                     trace_roundoff)
        assert length_roundoff < 1e-13
        assert trace_roundoff < 1e-12
        assert 1 <= ripple <= 1.04 + 1e-14
        if index % 100 == 0:
            sample_rows.append(index)
            assert abs(ripple - 1) < 1e-14
            assert abs(trace + 6 * .04 * math.pi ** 2) < 1e-12
        if index % 100 == 50:
            assert abs(ripple - 1.04) < 1e-14
            assert abs(trace - 6 * .04 * math.pi ** 2 / 1.04) < 1e-12
    assert sample_rows == [0, 100, 200, 300, 400]
    return {
        "success": True,
        "evidence_type": "saved numerical model illustration checked against exact trigonometric formula",
        "frozen_source_sha256": sha(FROZEN),
        "csv_sha256": sha(csv_path),
        "data_generator_sha256": sha(PACKAGE / "code/generate_data.py"),
        "plot_generator_sha256": sha(PACKAGE / figure["generator"]),
        "parameters_sha256": sha(PACKAGE / "data/parameters.json"),
        "figure_sha256": {kind: sha(PACKAGE / info["path"])
                          for kind, info in figure["files"].items()},
        "rows": len(rows),
        "grid_interval": [0, 4],
        "grid_step": .01,
        "integer_sample_rows": sample_rows,
        "max_absolute_length_roundoff": max_abs_length_roundoff,
        "max_absolute_trace_roundoff": max_abs_trace_roundoff,
        "limitation": "Saved floating-point model data and figure, not empirical observations. Exact sample-time identities are Lean checked separately; native Obsidian visual QA remains open.",
    }


if __name__ == "__main__":
    result = check()
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['rows']} source-hashed finite-grid model rows; "
          f"five integer samples")
