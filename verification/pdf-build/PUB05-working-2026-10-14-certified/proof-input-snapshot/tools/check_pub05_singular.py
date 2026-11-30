#!/usr/bin/env python3
"""Check PUB05's displayed singular-value decimal against the frozen CSVs.

The exact inverse identity is checked with rational arithmetic. NumPy SVD
only checks the decimal; the Lean minimum-gain theorem supplies the proof.
"""

import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "sources/PUB05/data"
OUT = ROOT / "verification/computations/PUB05-singular-value.json"


def read_matrix(path: Path) -> list[list[Fraction]]:
    with path.open(newline="") as handle:
        rows = list(csv.reader(handle))
    assert rows[0] == [f"c{i}" for i in range(1, 16)]
    values = [[Fraction(item) for item in row] for row in rows[1:]]
    assert len(values) == 15 and all(len(row) == 15 for row in values)
    return values


def exact_product(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(15))
             for j in range(15)] for i in range(15)]


def main():
    measurement_path = DATA / "measurement_matrix_exact.csv"
    inverse_path = DATA / "inverse_matrix_exact.csv"
    measurement = read_matrix(measurement_path)
    inverse = read_matrix(inverse_path)
    identity = [[Fraction(int(i == j)) for j in range(15)] for i in range(15)]
    assert exact_product(measurement, inverse) == identity
    assert exact_product(inverse, measurement) == identity
    m = np.array(measurement, dtype=float)
    k = np.array(inverse, dtype=float)
    least = float(np.linalg.svd(m, compute_uv=False)[-1])
    reciprocal = float(1 / np.linalg.norm(k, ord=2))
    printed = 0.1913898344
    assert abs(least - reciprocal) < 1e-12
    assert abs(least - printed) < 5e-11
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps({
        "measurement_csv": str(measurement_path),
        "measurement_sha256": hashlib.sha256(measurement_path.read_bytes()).hexdigest(),
        "inverse_csv": str(inverse_path),
        "inverse_sha256": hashlib.sha256(inverse_path.read_bytes()).hexdigest(),
        "exact_left_and_right_inverse": True,
        "numpy_version": np.__version__,
        "least_singular_svd": least,
        "reciprocal_inverse_norm": reciprocal,
        "printed_decimal": printed,
        "success": True,
        "limitation": "Floating-point decimal check, not the Lean proof of the singular-value identity.",
    }, indent=2) + "\n")
    print(f"PASS: exact rational inverse; s_min={least:.12f}; printed decimal agrees")


if __name__ == "__main__":
    main()
