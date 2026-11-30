#!/usr/bin/env python3
"""Independently check PUB02 sequence_pair against direct recurrence and matrix powers."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/source/paper.tex"
IMPLEMENTATION = ROOT / "sources/PUB02/code/recovery.py"
LEAN = ROOT / "Continuance/ScheduledRecovery/FastDoubling.lean"
RECEIPT = ROOT / "verification/computations/PUB02-fast-doubling-exact.json"
sys.path.insert(0, str(IMPLEMENTATION.parent))
import recovery  # noqa: E402


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def direct_pair(coefficient, index):
    a, b = 0, 1
    for _ in range(index):
        a, b = b, coefficient * b + a
    return a, b


def matrix_pair(coefficient, index, modulus):
    def product(left, right):
        return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(2)) % modulus
                           for j in range(2)) for i in range(2))

    power = ((1, 0), (0, 1))
    base = ((0, 1), (1, coefficient % modulus))
    while index:
        if index & 1:
            power = product(power, base)
        base = product(base, base)
        index //= 2
    return power[0][1], power[1][1]


def main():
    if "The scalar recurrence terms are evaluated by exact fast doubling." not in SOURCE.read_text():
        raise RuntimeError("Frozen PUB02 fast-doubling claim changed")
    if "for bit in bin(n)[2:]:" not in IMPLEMENTATION.read_text():
        raise RuntimeError("Supplied PUB02 binary loop changed")
    exact_cases = 0
    modular_cases = 0
    coefficients = (1, 2, 7)
    moduli = (2, 5, 30, 89, 97)
    indices = sorted(set(range(257)) |
                     {2**power + delta for power in (8, 16, 32, 64, 127)
                      for delta in (-1, 0, 1)} |
                     {10**6 + 7})
    for coefficient in coefficients:
        for index in range(257):
            assert recovery.sequence_pair(coefficient, index) == direct_pair(coefficient, index), (
                coefficient, index, "unreduced")
            exact_cases += 1
        for modulus in moduli:
            for index in indices:
                assert recovery.sequence_pair(coefficient, index, modulus) == matrix_pair(
                    coefficient, index, modulus), (coefficient, index, modulus)
                modular_cases += 1
    RECEIPT.write_text(json.dumps({
        "success": True,
        "source_tex_sha256": sha(SOURCE),
        "implementation_source_sha256": sha(IMPLEMENTATION),
        "lean_source_sha256": sha(LEAN),
        "method": "Direct integer recurrence for small exact indices; independent 2x2 matrix exponentiation for modular indices",
        "coefficients": list(coefficients),
        "moduli": list(moduli),
        "exact_cases": exact_cases,
        "modular_cases": modular_cases,
        "largest_index_bits": max(indices).bit_length(),
        "scope": "Bounded source-code cross-check; Lean separately proves the abstract binary loop for every natural index. Python runtime semantics and all-input recovery control flow remain separate.",
    }, indent=2) + "\n")
    print(f"PASS: {exact_cases} direct integer and {modular_cases} modular matrix comparisons")


if __name__ == "__main__":
    main()
