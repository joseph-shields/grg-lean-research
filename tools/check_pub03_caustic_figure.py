#!/usr/bin/env python3
"""Check the saved PUB03 caustic illustration against its exact formula."""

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
CSV = PACKAGE / "data/caustic_sensitivity.csv"
LEDGER = PACKAGE / "audit/FIGURE_LEDGER.json"
RECEIPT = ROOT / "verification/computations/PUB03-caustic-figure.json"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check() -> dict:
    frozen = FROZEN.read_text()
    assert r"X(t)=\diag(1-t,1,1)" in frozen
    assert r"\Delta\TT=\diag\left(-\frac{\epsilon}{2(1-t)^2},0,0\right)" in frozen
    assert "no instrument noise has been measured" in frozen
    ledger = json.loads(LEDGER.read_text())
    figure = next(item for item in ledger["figures"]
                  if item["figure"] == "caustic_sensitivity")
    assert sha(CSV) == figure["input_sha256"]
    assert sha(PACKAGE / figure["generator"]) == figure["generator_sha256"]
    for info in figure["files"].values():
        assert sha(PACKAGE / info["path"]) == info["sha256"]

    with CSV.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 303
    expected_errors = (1e-8, 1e-6, 1e-4)
    max_relative_spectral_roundoff = 0.0
    max_absolute_spectral_roundoff = 0.0
    max_relative_bound_roundoff = 0.0
    scales = []
    for index in range(101):
        group = rows[3 * index:3 * index + 3]
        s = float(group[0]["remaining_scale"])
        scales.append(s)
        assert 0 < s <= 1
        assert math.isclose(s, .002 * 500 ** (index / 100), rel_tol=2e-15)
        for row, expected_error in zip(group, expected_errors, strict=True):
            scale = float(row["remaining_scale"])
            mu = float(row["minimum_G_eigenvalue"])
            epsilon = float(row["Gdd_error"])
            saved_error = float(row["tidal_error"])
            saved_bound = float(row["bound"])
            assert all(map(math.isfinite, (scale, mu, epsilon, saved_error, saved_bound)))
            assert scale == s and epsilon == expected_error
            assert math.isclose(mu, s * s, rel_tol=3e-15)
            # Exact diagonal generalized eigenvalues are
            # (-epsilon/(2*s*s), 0, 0), versus (0, 0, 0) before perturbation.
            exact = epsilon / (2 * s * s)
            max_relative_spectral_roundoff = max(
                max_relative_spectral_roundoff, abs(saved_error - exact) / exact
            )
            max_absolute_spectral_roundoff = max(
                max_absolute_spectral_roundoff, abs(saved_error - exact)
            )
            max_relative_bound_roundoff = max(
                max_relative_bound_roundoff, abs(saved_bound - exact) / exact
            )
            assert abs(saved_error - exact) / exact < 2e-7
            assert abs(saved_bound - exact) / exact < 1e-14
    assert scales[0] == .002 and scales[-1] == 1
    assert all(a < b for a, b in zip(scales, scales[1:]))
    return {
        "success": True,
        "evidence_type": "saved numerical model illustration checked against exact diagonal formula",
        "frozen_source_sha256": sha(FROZEN),
        "csv_sha256": sha(CSV),
        "generator_sha256": sha(PACKAGE / figure["generator"]),
        "figure_sha256": {key: sha(PACKAGE / info["path"])
                          for key, info in figure["files"].items()},
        "rows": len(rows),
        "scales": len(scales),
        "error_budgets": list(expected_errors),
        "scale_interval": [scales[0], scales[-1]],
        "max_relative_spectral_roundoff": max_relative_spectral_roundoff,
        "max_absolute_spectral_roundoff": max_absolute_spectral_roundoff,
        "max_relative_bound_roundoff": max_relative_bound_roundoff,
        "limitation": "The CSV spectral errors are floating point; the bound and Lean theorem are exact. No instrument measurements or native Obsidian visual QA.",
    }


if __name__ == "__main__":
    result = check()
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['rows']} source-hashed caustic rows; maximum relative spectral roundoff {result['max_relative_spectral_roundoff']:.3g}")
