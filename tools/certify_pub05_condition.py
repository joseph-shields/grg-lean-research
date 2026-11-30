#!/usr/bin/env python3
"""Exact rational bracket for PUB05's printed 2-norm condition number.

The script checks the source CSV against the Lean rational matrix, constructs
two exact LDLᵀ factorizations, and checks two rational Rayleigh witnesses.
It uses no floating-point arithmetic. The separate Lean theorem checks the
same final interval; this receipt remains an independent computational check.
"""

import csv
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "sources/PUB05/source/paper.tex"
CSV = ROOT / "sources/PUB05/data/measurement_matrix_exact.csv"
LEAN = ROOT / "Continuance/SpinReadout/FiniteSchedule.lean"
OUT = ROOT / "verification/computations/PUB05-condition-rational.json"
N = 15

# Exact outer brackets for eigenvalues of MᵀM, and inner Rayleigh witnesses.
LAMBDA_MIN_LOWER = Fraction("0.03663000")
LAMBDA_MIN_UPPER = Fraction("0.03663014")
LAMBDA_MAX_LOWER = Fraction("3.18116")
LAMBDA_MAX_UPPER = Fraction("3.18117")
CONDITION_LOWER = Fraction("9.31905")
CONDITION_UPPER = Fraction("9.31915")

MIN_VECTOR = (
    2652961, -578319, -5628298, -2217912, -53471,
    6111044, 348554, 32137788, 579075, 20398898,
    -901434, -58753810, -14382557, -69350048, 404439,
)
MAX_VECTOR = (
    -17267073, -19033204, -60405347, -33687515, 3416971,
    -46131992, -13803061, 32110173, 5367028, -19379354,
    -16817082, 17059627, 10025925, -5800957, -9062387,
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_csv() -> list[list[Fraction]]:
    with CSV.open(newline="") as handle:
        rows = list(csv.reader(handle))
    if rows[0] != [f"c{i}" for i in range(1, N + 1)]:
        raise ValueError("Unexpected measurement-matrix column order")
    values = [[Fraction(value) for value in row] for row in rows[1:]]
    if len(values) != N or any(len(row) != N for row in values):
        raise ValueError("Measurement matrix is not 15 by 15")
    return values


def read_lean_matrix() -> list[list[Fraction]]:
    source = LEAN.read_text()
    block = source.split("def sourceMeasurementQ", 1)[1].split("def sourceInverseQ", 1)[0]
    match = re.search(r"!!\[(.*)\]", block, re.DOTALL)
    if match is None:
        raise ValueError("Cannot locate sourceMeasurementQ literal")
    body = re.sub(r"\(\s*([+-]?\d+(?:/\d+)?)\s*:\s*ℚ\s*\)", r"\1", match[1])
    rows = [[Fraction(entry.strip()) for entry in row.split(",")]
            for row in body.split(";")]
    if len(rows) != N or any(len(row) != N for row in rows):
        raise ValueError("Unexpected Lean measurement matrix literal")
    return rows


def gram(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[sum(matrix[k][i] * matrix[k][j] for k in range(N))
             for j in range(N)] for i in range(N)]


def shifted(matrix: list[list[Fraction]], bound: Fraction, upper: bool) -> list[list[Fraction]]:
    if upper:
        return [[(bound if i == j else 0) - matrix[i][j]
                 for j in range(N)] for i in range(N)]
    return [[matrix[i][j] - (bound if i == j else 0)
             for j in range(N)] for i in range(N)]


def positive_ldlt(matrix: list[list[Fraction]]) -> list[Fraction]:
    """Check A = L diag(d) Lᵀ and each exact pivot d is positive."""
    if any(matrix[i][j] != matrix[j][i] for i in range(N) for j in range(N)):
        raise ValueError("Shifted Gram matrix is not symmetric")
    lower = [[Fraction(int(i == j)) for j in range(N)] for i in range(N)]
    pivots: list[Fraction] = []
    for i in range(N):
        pivot = matrix[i][i] - sum(lower[i][k] ** 2 * pivots[k] for k in range(i))
        if pivot <= 0:
            raise ValueError(f"Nonpositive LDL pivot {i}: {pivot}")
        pivots.append(pivot)
        for j in range(i + 1, N):
            lower[j][i] = (
                matrix[j][i]
                - sum(lower[j][k] * lower[i][k] * pivots[k] for k in range(i))
            ) / pivot
    for i in range(N):
        for j in range(N):
            reconstructed = sum(lower[i][k] * pivots[k] * lower[j][k]
                                for k in range(N))
            if reconstructed != matrix[i][j]:
                raise ValueError(f"LDL reconstruction mismatch at ({i}, {j})")
    return pivots


def rayleigh(matrix: list[list[Fraction]], vector: tuple[int, ...]) -> Fraction:
    if len(vector) != N or not any(vector):
        raise ValueError("Invalid Rayleigh vector")
    image = [sum(row[j] * vector[j] for j in range(N)) for row in matrix]
    return sum(value * value for value in image) / sum(value * value for value in vector)


def run_check() -> dict:
    if "approximately $9.3191$" not in PAPER.read_text():
        raise ValueError("PUB05 printed decimal changed")
    measurement = read_csv()
    if measurement != read_lean_matrix():
        raise ValueError("Lean measurement matrix differs from source CSV")
    gram_matrix = gram(measurement)
    lower_pivots = positive_ldlt(shifted(gram_matrix, LAMBDA_MIN_LOWER, False))
    upper_pivots = positive_ldlt(shifted(gram_matrix, LAMBDA_MAX_UPPER, True))
    min_rayleigh = rayleigh(measurement, MIN_VECTOR)
    max_rayleigh = rayleigh(measurement, MAX_VECTOR)
    if not min_rayleigh < LAMBDA_MIN_UPPER:
        raise ValueError("Minimum Rayleigh witness misses its upper bracket")
    if not LAMBDA_MAX_LOWER < max_rayleigh:
        raise ValueError("Maximum Rayleigh witness misses its lower bracket")
    if not (CONDITION_LOWER ** 2 < LAMBDA_MAX_LOWER / LAMBDA_MIN_UPPER
            and LAMBDA_MAX_UPPER / LAMBDA_MIN_LOWER < CONDITION_UPPER ** 2):
        raise ValueError("Eigenvalue brackets do not certify four-decimal rounding")
    report = {
        "success": True,
        "evidence_level": "independent exact rational computational cross-check; final interval Lean checked separately",
        "source_paper_sha256": digest(PAPER),
        "source_matrix_sha256": digest(CSV),
        "lean_matrix_source_sha256": digest(LEAN),
        "matrix_order": N,
        "lean_matrix_equals_source_csv": True,
        "gram_shift_ldlt_reconstruction": True,
        "all_shifted_pivots_strictly_positive": True,
        "lambda_min_lower": str(LAMBDA_MIN_LOWER),
        "lambda_min_upper": str(LAMBDA_MIN_UPPER),
        "lambda_max_lower": str(LAMBDA_MAX_LOWER),
        "lambda_max_upper": str(LAMBDA_MAX_UPPER),
        "minimum_rayleigh_exact": str(min_rayleigh),
        "maximum_rayleigh_exact": str(max_rayleigh),
        "minimum_witness": list(MIN_VECTOR),
        "maximum_witness": list(MAX_VECTOR),
        "lower_ldlt_pivots": [str(value) for value in lower_pivots],
        "upper_ldlt_pivots": [str(value) for value in upper_pivots],
        "condition_interval_open": [str(CONDITION_LOWER), str(CONDITION_UPPER)],
        "rounds_to_four_decimal_places": "9.3191",
        "arithmetic": "Python standard-library fractions.Fraction only; no floating-point arithmetic",
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    receipt = run_check()
    print(f"PASS: exact rational 15x15 condition bracket "
          f"({receipt['condition_interval_open'][0]}, {receipt['condition_interval_open'][1]})")
