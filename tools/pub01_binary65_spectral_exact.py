#!/usr/bin/env python3
"""Check PUB01's binary 1/65 spectrum against exact cycle arithmetic."""

import cmath
import csv
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB01/source/paper.tex"
DATA = ROOT / "sources/PUB01/data/spectrum_65.csv"
RECEIPT = ROOT / "verification/computations/PUB01-binary65-spectral-exact.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def remainder(left, right):
    left, right = trim(list(map(Fraction, left))), trim(list(map(Fraction, right)))
    if not right:
        raise ZeroDivisionError("zero polynomial")
    while len(left) >= len(right):
        shift = len(left) - len(right)
        factor = left[-1] / right[-1]
        for index, coefficient in enumerate(right):
            left[index + shift] -= factor * coefficient
        trim(left)
    return left


def monic_gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return [coefficient / left[-1] for coefficient in left]


def main():
    source = SOURCE.read_text()
    required = [
        r"\widehat r_j=\sum_{n=0}^{L-1}r_ne^{-2\pi ijn/L}",
        "A forward circular shift multiplies a DFT coefficient by a positive phase exponent",
        "Binary $1/65$: twelve states, with a mirror six steps apart.",
        "All even harmonic indices vanish; an exact polynomial-gcd check confirms the zero factor $x^6-1$.",
        r"Pairing terms in the DFT forces the factor $1-(-1)^j$",
    ]
    if any(fragment not in source for fragment in required):
        raise RuntimeError("Frozen spectral source wording changed")
    states = [1]
    while True:
        following = (2 * states[-1]) % 65
        if following == 1:
            break
        if following in states or len(states) >= 65:
            raise RuntimeError("Unexpected binary cycle")
        states.append(following)
    if len(states) != 12 or any(states[(n + 6) % 12] != 65 - states[n] for n in range(12)):
        raise RuntimeError("Source mirror or length failed")
    x12_minus_one = [-1] + [0] * 11 + [1]
    expected_gcd = [Fraction(-1)] + [Fraction(0)] * 5 + [Fraction(1)]
    vectors = {"state": states}
    vectors.update({f"word{width}": [(2**width * state) // 65 for state in states]
                    for width in range(1, 5)})
    for label, values in vectors.items():
        if label == "state":
            complement = 65
        else:
            complement = 2 ** int(label[4:]) - 1
        if any(values[(n + 6) % 12] != complement - values[n] for n in range(12)):
            raise RuntimeError(f"{label} mirror failed")
        centered = [12 * value - sum(values) for value in values]
        if monic_gcd(centered, x12_minus_one) != expected_gcd:
            raise RuntimeError(f"{label} has a different exact spectral zero factor")
    with DATA.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    if len(rows) != 12 or list(rows[0]) != ["harmonic", "state", "word1", "word3"]:
        raise RuntimeError("Spectral CSV shape changed")
    max_error = 0.0
    for label in ("state", "word1", "word3"):
        values = vectors[label]
        mean = sum(values) / 12
        magnitudes = [abs(sum((value - mean) * cmath.exp(-2j * math.pi * j * n / 12)
                              for n, value in enumerate(values))) for j in range(12)]
        scale = max(magnitudes)
        for j, row in enumerate(rows):
            if int(row["harmonic"]) != j:
                raise RuntimeError("Spectral CSV harmonic order changed")
            error = abs(float(row[label]) - magnitudes[j] / scale)
            max_error = max(max_error, error)
            if error > 2e-14:
                raise RuntimeError(f"Spectral CSV mismatch: {label}, harmonic {j}: {error}")
    receipt = {
        "success": True, "method": "Python standard-library rational polynomial gcd and independently computed DFT",
        "source_tex_sha256": sha(SOURCE), "source_csv_sha256": sha(DATA),
        "cycle_states": states, "exact_gcd_checks": list(vectors),
        "exact_monic_gcd_coefficients_low_to_high": [int(x) for x in expected_gcd],
        "csv_rows": len(rows), "maximum_normalized_csv_error": max_error,
        "scope": "Five exact finite polynomial gcds and twelve rounded figure rows; general DFT and mirror implications are Lean checked."
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS: 12-state mirror, five exact gcds x^6-1, 12 spectral CSV rows")


if __name__ == "__main__":
    main()
