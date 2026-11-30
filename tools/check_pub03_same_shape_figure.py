#!/usr/bin/env python3
"""Audit the saved PUB03 same-shape illustration against its printed formula."""

import csv
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "sources/PUB03"
SOURCE = PACKAGE / "source/paper.tex"
CSV = PACKAGE / "data/same_shape_tides.csv"
LEDGER = PACKAGE / "audit/FIGURE_LEDGER.json"
RECEIPT = ROOT / "verification/computations/PUB03-same-shape-figure.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check():
    source = SOURCE.read_text()
    assert r"G=s^2I_3" in source
    assert r"\TT=\frac{\diag(\omega^2,\omega^2,0)}{s^4}" in source
    assert r"\omega=0,0.2,0.5" in source
    assert r"2\omega^2/(1+0.2t)^4" in source
    figure = next(x for x in json.loads(LEDGER.read_text())["figures"]
                  if x["figure"] == "same_shape_tides")
    assert sha(CSV) == figure["input_sha256"]
    assert sha(PACKAGE / figure["generator"]) == figure["generator_sha256"]
    for info in figure["files"].values():
        assert sha(PACKAGE / info["path"]) == info["sha256"]
    with CSV.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 201
    assert list(rows[0]) == ["time", "relative_length", "trace_w0", "trace_w02", "trace_w05"]
    maximum_absolute_roundoff = 0.0
    for index, row in enumerate(rows):
        t = float(row["time"])
        scale = 1 + 0.2 * t
        assert math.isclose(t, index / 40, rel_tol=0, abs_tol=2e-15)
        assert math.isclose(float(row["relative_length"]), scale, rel_tol=2e-15)
        for omega, name in ((0.0, "trace_w0"), (0.2, "trace_w02"), (0.5, "trace_w05")):
            actual = float(row[name])
            expected = 2 * omega * omega / scale**4
            assert math.isfinite(actual)
            error = abs(actual - expected)
            maximum_absolute_roundoff = max(maximum_absolute_roundoff, error)
            assert math.isclose(actual, expected, rel_tol=2e-14, abs_tol=2e-16)
    assert float(rows[0]["trace_w0"]) == float(rows[-1]["trace_w0"]) == 0
    assert math.isclose(float(rows[0]["trace_w02"]), 0.08)
    assert math.isclose(float(rows[0]["trace_w05"]), 0.5)
    assert math.isclose(float(rows[-1]["trace_w02"]), 0.005)
    assert math.isclose(float(rows[-1]["trace_w05"]), 0.03125)
    return {
        "success": True,
        "evidence_type": "saved calculated model curves checked against the printed exact-formula trace",
        "source_sha256": sha(SOURCE),
        "csv_sha256": sha(CSV),
        "generator_sha256": sha(PACKAGE / figure["generator"]),
        "figure_sha256": {kind: sha(PACKAGE / info["path"])
                          for kind, info in figure["files"].items()},
        "rows": len(rows),
        "omega_values": [0, 0.2, 0.5],
        "time_interval": [0, 5],
        "maximum_absolute_roundoff": maximum_absolute_roundoff,
        "limitation": "Finite saved model calculations; no physical instrument observation or independent replication.",
    }


if __name__ == "__main__":
    result = check()
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['rows']} source-hashed same-shape rows; maximum absolute roundoff {result['maximum_absolute_roundoff']:.3g}")
