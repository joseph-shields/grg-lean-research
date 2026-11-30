#!/usr/bin/env python3
"""Exact bounded cross-check of the supplied PUB02 Bézout implementation."""

import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/source/paper.tex"
IMPLEMENTATION = ROOT / "sources/PUB02/code/recovery.py"
LEAN = ROOT / "Continuance/ScheduledRecovery/BezoutLoop.lean"
RECEIPT = ROOT / "verification/computations/PUB02-bezout-exact.json"
sys.path.insert(0, str(IMPLEMENTATION.parent))
import recovery  # noqa: E402


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(values):
    gcd_value, coefficients = recovery.bezout(values)
    expected = math.gcd(*values)
    assert gcd_value == expected, (values, "gcd")
    assert len(coefficients) == len(values), (values, "coefficient count")
    assert sum(c * v for c, v in zip(coefficients, values)) == gcd_value, (
        values, "Bézout combination")


def main():
    if "extended Euclidean arithmetic to combine the available lags" not in SOURCE.read_text():
        raise RuntimeError("Frozen PUB02 inverse algorithm statement changed")
    if "coefficients = [s0*c for c in coefficients]+[t0]" not in IMPLEMENTATION.read_text():
        raise RuntimeError("Supplied PUB02 coefficient update changed")
    exhaustive = 0
    for length in range(1, 5):
        for values in itertools.product(range(9), repeat=length):
            check(values)
            exhaustive += 1
    large = (
        (2**63 - 1, 2**31 - 1),
        (10**30 + 39, 10**20 + 7, 10**10 + 9),
        (89, 0, 34, 55, 0),
        (2**127 - 1, 2**61 - 1, 2**32 + 15, 97),
    )
    for values in large:
        check(values)
    RECEIPT.write_text(json.dumps({
        "success": True,
        "source_tex_sha256": sha(SOURCE),
        "implementation_source_sha256": sha(IMPLEMENTATION),
        "lean_source_sha256": sha(LEAN),
        "method": "Independent math.gcd plus exact dot product and coefficient-length checks of the supplied Python function",
        "exhaustive_nonnegative_lists": exhaustive,
        "small_value_range": [0, 8],
        "small_length_range": [1, 4],
        "large_cases": len(large),
        "scope": "Bounded source-code cross-check on nonnegative nonempty lists. Lean proves the source-aligned loop in that domain; negative standalone inputs and Python runtime semantics remain separate.",
    }, indent=2) + "\n")
    print(f"PASS: {exhaustive} exhaustive lists and {len(large)} large exact cases")


if __name__ == "__main__":
    main()
